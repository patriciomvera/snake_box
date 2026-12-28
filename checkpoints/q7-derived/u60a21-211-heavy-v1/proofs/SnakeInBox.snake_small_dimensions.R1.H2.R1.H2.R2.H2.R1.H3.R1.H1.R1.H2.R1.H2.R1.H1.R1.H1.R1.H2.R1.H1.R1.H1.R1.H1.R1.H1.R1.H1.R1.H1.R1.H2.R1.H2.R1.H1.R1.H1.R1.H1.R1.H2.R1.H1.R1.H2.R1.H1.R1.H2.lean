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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 70927023743041)) (leaf 668530540958600925356459376646)) (.fork (leaf 56548065) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4522395)) (leaf 131407143362735)) (.fork (leaf 4588027) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66528037642341)) (leaf 439079592649)) (.fork (leaf 4292907) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 53926305) (leaf 137997098901595)) (leaf 54680061)) (.fork (leaf 85214231748619) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 124807791796355)) (leaf 965653078595662189055595044870)) (.fork (leaf 4473321) (leaf 43085619283))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4366867)) (leaf 119309428007063)) (.fork (leaf 4211023) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 130306155323469)) (leaf 469282267927)) (.fork (leaf 136905775308983) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 40132468775) (leaf 136904835899561)) (leaf 54335955)) (.fork (leaf 4227449) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 51132727140421)) (leaf 129208120270947)) (.fork (leaf 453979579121) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 53598585) (leaf 4440501)) (leaf 4325755)) (.fork (leaf 138004481728715) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 46574649350)) (leaf 114912724066449)) (.fork (leaf 139103322218653) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4424185) (leaf 51129505521691)) (leaf 121510062301261)) (.fork (leaf 68727329169461) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 66526963769429)) (leaf 136905775440087)) (.fork (leaf 53795217) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 4456857) (leaf 4440525)) (leaf 31339772813337)) (.fork (leaf 130) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 105015105904783)) (leaf 127005875314855)) (.fork (leaf 57613155) (leaf 1267728283084220669928156954752))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 55531042086981)) (leaf 68725718491165)) (.fork (leaf 68726792233005) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 30239321546759)) (leaf 68725718556749)) (.fork (leaf 4276601) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 1049843277800703140339202981928)) (leaf 95111044505643)) (.fork (leaf 121509793800269) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 438945358537)) (leaf 906244044492244896076461097006)) (.fork (leaf 4522451) (leaf 133))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 110512261243017)) (leaf 4268551)) (.fork (leaf 4424149) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 109411541508227)) (leaf 70926620958785)) (.fork (leaf 444985893593) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 693292363247137775041065943048)) (leaf 140204444672231)) (.fork (leaf 4424129) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 461630923525)) (leaf 673482905652376172523805573128)) (.fork (leaf 53823291506) (leaf 4522489))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 585)) (leaf 15976151900248694787)) (.fork (leaf 139103053652125) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4473337)) (leaf 98)) (.fork (leaf 105014032031895) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4227393) (leaf 112707257475149)) (leaf 18144022437905)) (.fork (leaf 140204578824383) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4292989)) (leaf 454248047345)) (.fork (leaf 66526426865689) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4571585) (leaf 732911281978543932467369508872)) (leaf 35737416605713)) (.fork (leaf 56531679) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 140204444672215)) (leaf 62129454227497)) (.fork (leaf 4530727) (leaf 53401953))) (.fork (.fork (.fork (leaf 476933612333) (leaf 120406926254107)) (leaf 1129071441495734758279361364040)) (.fork (leaf 101716973494325) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 649)) (leaf 653)) (.fork (leaf 464449839883) (leaf 4505999))) (.fork (.fork (leaf 57465681) (leaf 57731139264581)) (.fork (leaf 99517413531813) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 101717107974297)) (leaf 29140078370853)) (.fork (leaf 792339658304644129070137147440) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4538837) (leaf 55040553)) (leaf 1109271653573455062324326301760)) (.fork (leaf 118208171548823) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 43431850270727)) (leaf 136904298930377)) (.fork (leaf 58384725) (leaf 4571545))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 1158785629363652716749034913876)) (leaf 58384669)) (.fork (leaf 665) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 55237185)) (leaf 4522397)) (.fork (leaf 106115691372719) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4260135)) (leaf 671)) (.fork (leaf 101716972740661) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4292891)) (leaf 4342043)) (.fork (leaf 4489725) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4407791) (leaf 33538661785629)) (leaf 476799378221)) (.fork (leaf 940910596906454227163330347068) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1109252612881106658073752371264)) (leaf 48934106603603)) (.fork (leaf 92918464454791) (leaf 4342113))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4505991)) (leaf 452368769771)) (.fork (leaf 1188499817268455153417153937504) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4325753)) (leaf 1158785629363639204299945443412)) (.fork (leaf 112707257344069) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4571561) (leaf 4260113)) (leaf 39033669476355)) (.fork (leaf 123709622493385) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 56154801)) (leaf 4587989)) (.fork (leaf 57662313) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 54352341) (leaf 99509896421429)) (leaf 67626341195803)) (.fork (leaf 4555201) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 15971647750865510403)) (leaf 85214231765019)) (.fork (leaf 4432411) (leaf 463107498759))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 841863304062557166928214392852)) (leaf 52228882915351)) (.fork (leaf 96217938911367) (leaf 138004750229731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 99517816152117)) (leaf 4587977)) (.fork (leaf 4292909) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 48934106112023)) (leaf 841863303177095435342177665044)) (.fork (leaf 4506031) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 107212249784323)) (leaf 46843117578)) (.fork (leaf 99516339658901) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 57432909)) (leaf 41877512257)) (.fork (leaf 635) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 112705378295821)) (leaf 69823350956063)) (.fork (leaf 141304358985951) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 643)) (leaf 4473301)) (.fork (leaf 935920755438411884356153589818) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 53331750395921)) (leaf 445254361817)) (.fork (leaf 122609976598687) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 44964896879) (leaf 56924943)) (leaf 43488321625)) (.fork (leaf 468879565591) (leaf 100615985504407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 841863304062557166928214507588)) (leaf 98416693764227)) (.fork (leaf 851768033450251791294590943256) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4358521) (leaf 86322064891931)) (leaf 4227333)) (.fork (leaf 136901614297269) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 625)) (leaf 53330676293649)) (.fork (leaf 56187573) (leaf 57826173))) (.fork (.fork (.fork (leaf 4506083) (leaf 105015105872015)) (leaf 56351433)) (.fork (leaf 4424161) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 1257824460501553204927940493436)) (leaf 639)) (.fork (leaf 64328477483107) (leaf 4555183))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4374849)) (leaf 125909315919971)) (.fork (leaf 121506572230797) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 99509359386645)) (leaf 579)) (.fork (leaf 123709085556881) (leaf 58384657))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4309291)) (.fork (leaf 141304358985975) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 16084238292916330507)) (leaf 4505993)) (.fork (leaf 1104319288916514748262704726078) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 475054334761) (leaf 1109271653573455062323789299776)) (leaf 56892171)) (.fork (leaf 70927023825015) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 127008828350631)) (leaf 53332555767885)) (.fork (leaf 1247920940039705221736103870584) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 38790127635) (leaf 58384705)) (leaf 4301323)) (.fork (leaf 101716973658265) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4588003)) (leaf 35736342749201)) (.fork (leaf 461496689413) (leaf 53746059))) (.fork (.fork (.fork (leaf 51809779796) (leaf 113810124972175)) (leaf 136901614280857)) (.fork (leaf 99517816021045) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 469148033815)) (leaf 141304224555201)) (.fork (leaf 4235779) (leaf 4456897))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 871577492225609516479219892256)) (leaf 62128917192781)) (.fork (leaf 138004481663099) (leaf 4456895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 466060649233)) (leaf 4210987)) (.fork (leaf 4571573) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 34638307581975)) (leaf 4555235)) (.fork (leaf 53331750035473) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4227369)) (leaf 58384685)) (.fork (leaf 53330676293663) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 58384741) (leaf 87421711769627)) (leaf 122606218076311)) (.fork (leaf 57449295) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 70926621089889)) (leaf 4555181)) (.fork (leaf 4587981) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 57629541)) (leaf 53582199)) (.fork (leaf 140204713140347) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 70927023808609)) (leaf 4399639)) (.fork (leaf 4522497) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 4456849)) (leaf 99513654550581)) (.fork (leaf 139100905971885) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 1238016210762704572061983604852)) (leaf 4497955)) (.fork (leaf 130303739125805) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 72018481422339)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4407711) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1267728283084220674327277469824)) (leaf 45631544647683)) (.fork (leaf 117111747322053) (leaf 54483429))) (.fork (.fork (.fork (leaf 48453926946) (leaf 66528305913909)) (leaf 55433817)) (.fork (leaf 100615985488007) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 35736342749209)) (leaf 4260193)) (.fork (leaf 100617059377319) (leaf 4391243))) (.fork (.fork (.fork (leaf 57285435) (leaf 4555239)) (leaf 74225826193411)) (.fork (leaf 48856629288) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4260159)) (leaf 1188499817268446144018875940960)) (.fork (leaf 641) (leaf 58384765))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 109410601984131)) (leaf 4522391)) (.fork (leaf 35736342732817) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 58384753)) (leaf 4440531)) (.fork (leaf 21441483431939) (leaf 4522493))) (.fork (.fork (.fork (leaf 54696447) (leaf 1064700371882249584611597336622)) (leaf 112707257376845)) (.fork (leaf 85214097530891) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 454113813233)) (leaf 110512261111943)) (.fork (leaf 4407767) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 49796268086) (leaf 127005338427527)) (leaf 4243739)) (.fork (leaf 80814775779332) (leaf 57596769))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 76424849481731)) (leaf 43432789811215)) (.fork (leaf 464852542219) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 29139004465157)) (leaf 87421577486363)) (.fork (leaf 70926084153425) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 827006209981051255601953849414)) (leaf 53942691)) (.fork (leaf 4325697) (leaf 4260217))) (.fork (.fork (leaf 123709622493337) (leaf 990414902064898750246649135120)) (.fork (leaf 4301323) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 95118293082253)) (leaf 57645927)) (.fork (leaf 54663675) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 137996964618331)) (leaf 990414901474535384244131266576)) (.fork (leaf 110511187435657) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 140202833862863)) (leaf 4325661)) (.fork (leaf 140204578660475) (leaf 4227345))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 135805726941411)) (leaf 4407803)) (.fork (leaf 473846227747) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 40266702889)) (leaf 4309253)) (.fork (leaf 70927023349823) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4268551)) (leaf 727958917284696619459446849542)) (.fork (leaf 56908557) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 53332287299657)) (leaf 4473241)) (.fork (leaf 127007083520135) (leaf 451160662759))) (.fork (.fork (.fork (leaf 57056031) (leaf 473711993635)) (leaf 70927023808625)) (.fork (leaf 24740152582149) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 990405230067978467210733617168)) (leaf 128104447402121)) (.fork (leaf 53330676293661) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 56679153) (leaf 35736342732825)) (leaf 123709890928845)) (.fork (leaf 100617059360903) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4440571)) (leaf 51944013910)) (.fork (leaf 57105189) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 1188490447982663666200514658400)) (leaf 851768033450220264447797690392)) (.fork (leaf 1129071441495703231432567619656) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1143928535577249675704961974350)) (leaf 693292364427837485998026178568)) (.fork (leaf 575) (leaf 42414448713))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 18144022454287)) (leaf 136903762026697)) (.fork (leaf 4473315) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4538775)) (leaf 4210959)) (.fork (leaf 4456905) (leaf 792339658304644129070137147424))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 4473257)) (leaf 56859399)) (.fork (leaf 4407759) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 762606125262424593148619816980)) (leaf 464718308107)) (.fork (leaf 4276503) (leaf 4456919))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 117110136348821)) (leaf 95115071070253)) (.fork (leaf 76425118900227) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 87421577420827)) (leaf 4588001)) (.fork (leaf 1079557465668652625655670014100) (leaf 4522487))) (.fork (.fork (.fork (leaf 4374827) (leaf 99517815234611)) (leaf 435857973953)) (.fork (leaf 123710025162959) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 57072417)) (leaf 443509318355)) (.fork (leaf 4473239) (leaf 4358465))) (.fork (.fork (.fork (leaf 4325659) (leaf 140202699514015)) (leaf 455590388467)) (.fork (leaf 4424105) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 127005338443943)) (leaf 931005867666333555936184696888)) (.fork (leaf 439213826761) (leaf 4571551))) (.fork (.fork (.fork (leaf 4424109) (leaf 4489665)) (leaf 440690401997)) (.fork (leaf 141304358772929) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 119311441764563)) (leaf 53332690001951)) (.fork (leaf 62125695672361) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 4489723) (leaf 1010224360840251973481320742936)) (leaf 70926889394241)) (.fork (leaf 112711552868493) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 53221707)) (leaf 822024830477183337389646970892)) (.fork (leaf 45636067449) (leaf 39192829977))) (.fork (.fork (.fork (leaf 55220799) (leaf 70926889590881)) (leaf 106115691372703)) (.fork (leaf 732911281978543928618877485064) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 69827243663455)) (leaf 140202833862815)) (.fork (leaf 127008828317795) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 43756789853) (leaf 54843921)) (leaf 792339655980340863884071403552)) (.fork (leaf 4432411) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 4563499)) (leaf 4596271)) (.fork (leaf 58384693) (leaf 4243757))) (.fork (.fork (leaf 130307497500845) (leaf 172)) (.fork (leaf 54494462076) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 85214097530899)) (leaf 645)) (.fork (leaf 4374801) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 56875785)) (leaf 4571547)) (.fork (leaf 1158785629363652716749034520660) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 53286355050)) (leaf 4530727)) (.fork (leaf 137997233119323) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 836910939368709853920291733522)) (leaf 732911280207620468745741565960)) (.fork (leaf 101715094462601) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 50064736314)) (leaf 52822711)) (.fork (leaf 1010214688548219814063071363096) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4325757) (leaf 46173003905)) (leaf 56138415)) (.fork (leaf 473577759523) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 67627817787491)) (leaf 4456879)) (.fork (leaf 58022805) (leaf 466194883345))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 106115288703129)) (leaf 4506063)) (.fork (leaf 72019286728707) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 140203773255855)) (leaf 54876693)) (.fork (leaf 42334217707533) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 470893077275) (leaf 5021876)) (leaf 4596271)) (.fork (leaf 4538777) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4538849)) (leaf 4391289)) (.fork (leaf 53008689) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1129071441495734758279226654792)) (leaf 4391281)) (.fork (leaf 4538783) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1163730740281207899548793618518)) (leaf 58006419)) (.fork (leaf 55528894341157) (leaf 4506023))) (.fork (.fork (.fork (leaf 56367819) (leaf 69827109511223)) (leaf 123710025162911)) (.fork (leaf 4555177) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 53332287348821)) (leaf 58383297)) (.fork (leaf 53332555767837) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 53017886822) (leaf 4407779)) (leaf 38655893521)) (.fork (leaf 1010224360840251973481320841240) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 62129856716879)) (leaf 99509627953173)) (.fork (leaf 58384665) (leaf 53002939))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 58384737)) (leaf 4456953)) (.fork (leaf 68727597867061) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 67626072694811)) (leaf 120407194820635)) (.fork (leaf 70926889607261) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 437468783299)) (leaf 4522389)) (.fork (leaf 69827243729007) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 52642485)) (leaf 56171187)) (.fork (leaf 4489679) (leaf 4473289))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 66528037642313)) (leaf 473980461859)) (.fork (leaf 4227429) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 673482905652448238364382052364)) (leaf 140200686117039)) (.fork (leaf 1005271995260933923337441165334) (leaf 4456873))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 138003542139035)) (leaf 136904835915977)) (.fork (leaf 434515632827) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1049828770395719859609753681960)) (leaf 95111849811981)) (.fork (leaf 469013799703) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4563499) (leaf 57219891)) (leaf 911196409186092209084383756336)) (.fork (leaf 70927023611969) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 114912724066501)) (leaf 629)) (.fork (leaf 141304358969569) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4391269) (leaf 931005867666333557036501762104)) (leaf 119311441764553)) (.fork (leaf 4309265) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 57990033)) (leaf 4407783)) (.fork (leaf 4440475) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 464584073995)) (leaf 139104127393965)) (.fork (leaf 138003407855771) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 85221748859011)) (leaf 111610833232003)) (.fork (leaf 29138736029701) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 67626206978075) (leaf 48185458718)) (.fork (leaf 58186665) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 43891023967)) (leaf 4506061)) (.fork (leaf 4489697) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4358443)) (leaf 42336097181701)) (.fork (leaf 95117218521101) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 66524279136309)) (leaf 955748349207967563039883952259)) (.fork (leaf 44) (leaf 56498907))) (.fork (.fork (.fork (leaf 4440523) (leaf 70927023824991)) (leaf 72018749874179)) (.fork (leaf 4555253) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 134702859460661)) (leaf 57088803)) (.fork (leaf 124802288099427) (leaf 4555265))) (.fork (.fork (.fork (leaf 42145980485) (leaf 58039191)) (leaf 69823350956087)) (.fork (leaf 83022322917507) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 16084304263614980227)) (leaf 138004616012003)) (.fork (leaf 693292364427837485998026178580) (leaf 4424081))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 53975463)) (leaf 141304358985919)) (.fork (leaf 55401045) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 881482221023039860632889884708)) (leaf 1247920940039705215139034103928)) (.fork (leaf 53205321) (leaf 681))) (.fork (.fork (.fork (leaf 4292893) (leaf 53025075)) (leaf 599)) (.fork (leaf 931005867408065628105368862776) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 72019286745091)) (leaf 4358525)) (.fork (leaf 4571549) (leaf 55990941))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 1105924)) (leaf 1064700371882249584611865968782)) (.fork (leaf 80823433846787) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 443375084243)) (leaf 69827243532351)) (.fork (leaf 4473267) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4587983) (leaf 4465183)) (leaf 1267728283084220674327277207680)) (.fork (leaf 55530505150469) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 136904835915945)) (leaf 55958169)) (.fork (leaf 4374813) (leaf 4342033))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 4555257)) (leaf 4489627)) (.fork (leaf 54303183) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 39058595863)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4243837) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 42817151055) (leaf 125908377215173)) (leaf 139105067163771)) (.fork (leaf 4227417) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4243741)) (leaf 4260161)) (.fork (leaf 14844279480323) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4276569)) (leaf 110510650499207)) (.fork (leaf 35737953558581) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4440477)) (leaf 87420906365063)) (.fork (leaf 4276505) (leaf 47245819920))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 66524279119897)) (leaf 69827243728959)) (.fork (leaf 4497955) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 1242968575382764907675556167798)) (leaf 114912858317001)) (.fork (leaf 128106594902153) (leaf 4391245))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 47832447000599)) (leaf 85221614641283)) (.fork (leaf 1064700371365736244199323451438) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 139105067032699)) (leaf 55253571)) (.fork (leaf 141304224751841) (leaf 4506087))) (.fork (.fork (.fork (leaf 58384681) (leaf 68726792429613)) (leaf 53332287332425)) (.fork (leaf 655) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 92919001325703)) (leaf 67627683438675)) (.fork (leaf 4325729) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 4538769) (leaf 53332287348761)) (leaf 673482905652448238364382052360)) (.fork (leaf 54532587) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4522453)) (leaf 35737953542169)) (.fork (leaf 48051224604) (leaf 4260185))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 125909316690019)) (leaf 46440415236)) (.fork (leaf 57039645) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 141302345490649) (leaf 141303956119769)) (leaf 99513654485013)) (.fork (leaf 137997098901619) (leaf 95119232573485))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1247920940039705221737177612408)) (.fork (leaf 4227353) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 55974555)) (leaf 53778831)) (.fork (leaf 7194383321030331514884) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4506029) (leaf 990414902064898750246649167888)) (leaf 30238650343447)) (.fork (leaf 52212482138) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 55630449)) (leaf 4456961)) (.fork (leaf 1049843277800734667185862017064) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 4571523) (leaf 141304224768237)) (leaf 141303956300009)) (.fork (leaf 871577492225609516479488393248) (leaf 4538781))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 85222151577731)) (leaf 911196408632676376074215096368)) (.fork (leaf 673482905652448238364382035976) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 55450203) (leaf 443777786579)) (leaf 871577492225609516479488393296)) (.fork (leaf 583) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 62126769446957)) (leaf 123709622509769)) (.fork (leaf 53332690018391) (leaf 4243813))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 657)) (leaf 96218610196615)) (.fork (leaf 4227373) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 47830836387863)) (leaf 137997233119347)) (.fork (leaf 623) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4424193) (leaf 121510330736797)) (leaf 4571537)) (.fork (leaf 105015642808479) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 123709085556937)) (leaf 4522491)) (.fork (leaf 911196409186092210184164016208) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 122) (leaf 56515293)) (leaf 57269049)) (.fork (leaf 4243763) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 136904835670185)) (leaf 4440573)) (.fork (leaf 136905641205941) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 53332555702301)) (leaf 470758843163)) (.fork (leaf 95111849844781) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4342041)) (leaf 70927023743073)) (.fork (leaf 136904298930329) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 55614063) (leaf 140204577906811)) (leaf 4538755)) (.fork (leaf 5014110) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 57809787)) (leaf 52229017165851)) (.fork (leaf 1252872095844639916863203786938) (leaf 4227441))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4587987)) (leaf 250)) (.fork (leaf 57416523) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 119311307448473)) (leaf 4407743)) (.fork (leaf 50601672770) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4292941)) (leaf 24740957888517)) (.fork (leaf 455456154355) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 911196409186092210183895384112)) (leaf 45501833335)) (.fork (leaf 58203051) (leaf 56711925))) (.fork (.fork (.fork (leaf 4407727) (leaf 119311441272983)) (leaf 4440493)) (.fork (leaf 55073325) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 445120127705)) (leaf 985462536780692576485103419406)) (.fork (leaf 31339638497305) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 112705378295877)) (leaf 55827081)) (.fork (leaf 4309361) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 26)) (leaf 124808194449539)) (.fork (leaf 1064685864255900868649226977326) (leaf 4235779))) (.fork (.fork (.fork (leaf 4260137) (leaf 4473303)) (leaf 4424093)) (.fork (leaf 16079734143533146123) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 42334217674757)) (leaf 436126442177)) (.fork (leaf 68727060930605) (leaf 442032743119))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 7129)) (leaf 4506089)) (.fork (leaf 792339658304644129070137081888) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4489645)) (leaf 1084509830362490931464203714614)) (.fork (leaf 99515801968661) (leaf 470356140827))) (.fork (.fork (.fork (leaf 4374809) (leaf 47380054034)) (leaf 463241732871)) (.fork (leaf 1223161534459014884902752075886) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 577)) (leaf 473443525411)) (.fork (leaf 4358441) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 107211712913411) (leaf 55024167)) (.fork (leaf 105015105904807) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 441898509007)) (leaf 4407731)) (.fork (leaf 732911281978543932467369525284) (leaf 5021748))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 1247920940039705221737177874552)) (leaf 55056939)) (.fork (leaf 437334549187) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 970595771292620742025836265480)) (leaf 136904835801289)) (.fork (leaf 95115071037453) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4538779) (leaf 633)) (leaf 4309293)) (.fork (leaf 1059748007188411278803332268172) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 139103322218709)) (leaf 123710025179351)) (.fork (leaf 113811198697607) (leaf 4440451))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4555261)) (leaf 1143928535577245169356555534414)) (.fork (leaf 30238247673863) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4424089)) (leaf 461765157637)) (.fork (leaf 66527500738601) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 103916265447477)) (leaf 4325657)) (.fork (leaf 615) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 451026428647)) (leaf 58384717)) (.fork (leaf 4358513) (leaf 4210983))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4260209)) (leaf 91819355463811)) (.fork (leaf 58399683) (leaf 96218744414351)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4358445)) (leaf 87421443301511)) (.fork (leaf 4374789) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 54499815)) (leaf 141304224751809)) (.fork (leaf 86322065793051) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 62127843434573)) (leaf 127008023060679)) (.fork (leaf 99509896388629) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4506057)) (leaf 4227357)) (.fork (leaf 4506001) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4571575)) (leaf 101717107974313)) (.fork (leaf 120406926319643) (leaf 4456929))) (.fork (.fork (leaf 53565813) (leaf 1109271653573446052925511303232)) (.fork (leaf 135805189939383) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 78624276406403)) (leaf 46732801122309)) (.fork (leaf 51407077454) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 23641312026627)) (leaf 1153833264669796396540917596242)) (.fork (leaf 18143888236565) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 14844950634499)) (leaf 4276521)) (.fork (leaf 53332689936415) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4342099) (leaf 119311441666201)) (leaf 35736342700049)) (.fork (leaf 437603017411) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4243717)) (leaf 1143928535060736335292688089166)) (.fork (leaf 647) (leaf 4374825))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 53762445)) (leaf 1084509830362490931463398277174)) (.fork (leaf 58384761) (leaf 4243755)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 58219437)) (leaf 4407799)) (.fork (leaf 123709890896077) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4440533) (leaf 4276581)) (leaf 136905641074869)) (.fork (leaf 35737416605737) (leaf 67627683438643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 688339999733990172990103502854)) (leaf 139103322218701)) (.fork (leaf 4210971) (leaf 55777923))) (.fork (.fork (.fork (leaf 4374829) (leaf 106115557138605)) (leaf 85218258313243)) (.fork (leaf 53959077) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 53328528744465)) (leaf 122608365592731)) (.fork (leaf 443643552467) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 85218258296859)) (leaf 113811198828687)) (.fork (leaf 114912858284177) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 127007486189767)) (leaf 114912455172233)) (.fork (leaf 990414902064898750246514917392) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 737863646672391243276268879882)) (leaf 4522465)) (.fork (leaf 70926889525345) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 34636696870927)) (leaf 52231030431771)) (.fork (leaf 130303739076653) (leaf 4440469))) (.fork (.fork (leaf 120407060602907) (leaf 4325717)) (.fork (leaf 4407703) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0c168825702e21a845be4b878f1e2e145378a6b170d2e9e19f8ac7158a2b045d3873d12ee15944fc8b990ce22ea424c4bb9973a2e5c27a880f12be02bc2b2899317012eee59a88830cae14145d98567081a2eec5b989b716ee2ccc12b8171175e1a841838b7d083a0b441a68553089609a40918bb897770b0c1c68a7905a12ee626081e2976721745998bb2976f097c39d8b21164a218a5dac85d176723140f14baf96e626dc54e8a9904ae05c43508b7a97632e5c5158a2914462ec45148a23174e09ec5788af5175e17ca5d8c97715e62be413d85f30d6e02ba5d7cb890d6e08ac5d6c95f175715944c94ba9917a0f4a5d3cb97067e02bc39e86b70aca17cc4c98afb04562e225d2c5a70ace103453c838d05a12e8e47b85e304fd2e264958b8913de27c4450849900ea110a5c4cb7110a6038c3bf8075114227d424c4ba1973a2e5c5d084f512be159440780af1702264c11580751712126450e8af504f52e2632284f512be1594057880f17112e865cb8b9d101e13d40578a21144e2e7e13d8af10be52e763228b9783de2e6e3ee822b12562e645cd89f113ea2e5a5cdcb9b05461c243ee830f045625dc03a8ac309312e6e071844310a62dc44f788a1157a2afc24c89770c260c3c3844b9993e627dc5cbc9ab16e222845cac77f10a52e4e161838d08192e46203833f01fa1c8c4d78581018a242406c8842971f101c57e8af7139600cc2ee8b8d8be6287413d4b8b87a612625c4c5f317022bec4c98499045601d25c3c22d00b92e0e4918b82970b183c5c1c72107cd2e065c08a1d144a09ec5798976970317cc5788af904f6287c4bb4b7f87fa2a5439a4b7d952e2a6c5bdc3fd169a1cd25bcc2d1152e220c5a783fc96ef252c5bac8df16e726dc1974b718d2215ea5b7c6a50a2d2db6198851696d71ffc28b4b6982e6145a5b3c5cb0a2d2d9612c851696c71cc428b4b6187f2145a5afc0370a2d2d764c3851696b7199428b4b59842e145a5abc517078a069a5aac517051a069a5a9c5170ed2069a5a8c5171076069a5a7c5170a36069a5a6c51706ca069a5a5c5730bf92d260fe85fc968f1d943438516968b1d94190851696871d943f4851696831d942658516967f22143b24b3d80761d9259dc98d0ec92ce63eb8764966f1b243b24b358eca065c2184b338eca09f42184b318eca10842184b2f8eca25ec2184b2d8a2e070c0664b2b8a2e0dcc0664b298a2e00640664b278a2e274c0664b258eca1dbc1b04b238eca10dc1b04b218eca03541b04b1f8eca21041b04b1d927e17f258dc38f0bf92c662fe82ff05152c5e2fe821505152c562fe86fb05152c4e2fe806905152c4625f80cc961f054c0664b0d8b4a0332585c23101992c2638780cc960f0de40664b05803a0332581c41b01992c060668971106d2bfe06682ef106d2bf60668493106d2bee066889d106d2be60668575106d2bde06681ff106d2bd606683af106d2bce0668053106d2bc606689a5106d2bbe066877306c12bb6066843906c12bae06680d706c12ba6066884706c12b9e35a85fc95cb0cf42fe4ae3901a17f2570c36109e6033256fc36102fe033256ec36111e6033256dc3610bb6033256cc0e106c12b5e428836095ab14bc1b04ad3838a0d82568c01b06c12b3e4ea8360959b1b041b04acb86960d82564c81f06c12b1e1b0889900012b161b081f700012b0e1b083ab00012b061b0804d00012afe1b0868300012af61b0831d00012aee23581a69573042c0d34ab790fa069a55ac55b034d2ace0f081a695630e4c0d34aaf9316069a556c669034d2aae18281a695530a4c0d34aa78eda069a552c1a713ce145a551c1a70d9e145a550c359034d2a7e0d3890d0a2d2a760d382830a2d2a6e0d384270a2d2a660d389810a2d2a5e0d382fb0a2d2a560d387cd0a2d2a4e0d387df08612a460d384bb08612a3e0d388c308612a361f0828a9517021c1454a8992760a2a543c62105152a1615b828a95071e4c1454a818be210c253fc279086129f63ac843094f710c42bc876494f310c4125876494ef069c092883694eb069c449883694e7069c2b4883694e3069c0f9883694df27241454a6d82b20a2a535c8c7051529a62d8828a94cf08f41454a658e2e0a2a531c3df05152986145806d0bf9297e300828a94bb0a2c14785fc94b70a2c21985fc94b30a2c28e85fc94af0a2c0d685fc94ab0a2c1b385fc94a70a2c28885fc94a30a2c06385fc949f10241454a4d89fe20da525c189106d292647f8836948f17a441b4a458ea220da521c417106d290605c8836947f25b441b4a3d8ca220da51dc9a1106d28e63428836946f0c7c41b4a35906e1c6c0664a33906e02140664a31906e24e40664a2f8c3e20da516c8370f220332515c83701ea0332514c8370a7e0332513c83707020332512c837004a0332511c837137e0332510c837066a033250fc8371006033250ec83709d2033250dc837092a000250cc837113e000250bc28b061617f250ac1490515284e45b828a9423165c1454a0f84460a2a506c7030515282e1e6828a9413000448f8836940f00043058836940b000414d8836940716a40004a01846a00024ffc713000127f6000887506c127ee000855506c127e600087cf06c127de00088ab06c127d6000858b06c127ce00083c306c127c6000806706c127be000891506c1) (ReplayFast.packedGroup 6 0x35761c68d389ab7323c2b54d5996a22d5c1fe82d11106172436f8463139a2592695c3b11a55355e39a8d558ff61cb2548ca8f152200126a9c0bb1aa304cc1b14d4f98f2343a66dccdb173935361ad86529a7b2a6c5a88b5516ae0ff439a8d3d11052df627183f30b921fec5be4b7b88c60fcc2e487fb16f5352e4cc823303c5352613886349a8f31cc3734d4586b624da64bcc9705a1350e15f86b69a2334441684d41899e114a66ec7a50ddd33965ce8ce5173633743ad4d3f84e225ba69ecc930ace172420684630d7134ee36f87109a7310342b34cd999b2242269bcc5310f133765c58cdd06a92e2e6128b8a9a6b0df415a4d33857e04d403085c09a6304d403088d69a5f25cc4d34d2d93b22dde156815516f32de45bb82689a4302a44038d2110d134ae2dc811708a634a635587369a4f101c19f82bf1a2f345c2e04d258d560ec4691c5b908a52ed65da882500712dd61c68b75014534864688145052a347268fc4fd0d1134764c48b850ccd346e3ae87c89a33257c27a845d11ae345e0308843026a1dd428784229a2b108c09a80609a270df40ab4d1196a22d5c1fe8b9391062dcc5c9856699b7336c1284d0f95de2c9459581ae9a1b2424685c723018a16044d74b7983e2048c5bc840c9a1317cc67e88429a0f077458d4d0596860dda681c5f71a0325f4106869507d62e7267fc9ab114133f6648845d0e4626bc2c080c51212036438081e70aba165421d877506ae143c3ae84230f9204d41dd806102d217044a382bf00661adc203895f024215945c088bd173225dc4c9822b199a0a5a67dc869100d33e627e81a899ef30940d14cf5849233ce42181b50eea20ba674cce913de22842218ba108ba1c8c4d78581018a242406c884299e32a8c1e44cef90ae29641534ced984e2cbc1a886c505d225ac3dd855718322b6c56f8b1a99d714545668286947f059451f824699d32dc442980e31742117439189af0b02031448480d91085339e64f897699cb257c27a845d19c71c8c42189af01b2160448480c499c32af424c4cdf8aca1cf413d4cdd84a2336e4d78581018a242466cc0d9108532ae65589ec99af31ec14a8897183e050266ac36319960662669c3690266228a5c5cc4b10652e664fc8b8b1731334660482a50f1e0eda5c0c33f0ce20e7c2b2895f0e7a1adc5c04cc398da330a667c5c7106533365608ac51711332e47e81ba99732b9417c8cc91972241a664cae5169610fc17c87b2998f0d6c4f64cc58f4a2582661c167105133060e5885b12d61bbc26a4cbf8d9632f61be83ec997723f41b44cb992c21e944f24cb789fa149a65ac69b048d32ce1768cb18f4a077a657c6ef114625ac47e885b06d2072c61985ee995b194c655c35b002532a61b784830015329e4f68ca586b627725d3cac7158a25dc4fc8a25173212645d383d3170222f435b8ca30ce12eb650e8a1f0be625dc35b8bac9947257c2b24ca1972e13d422e8194993f264c1154b9d832a21ac0c08b9c96f3220c5a78b5316f2324c39a8a95153632725bcc6b908c6095c2e482c3071a2de264ec3fd05a22dcc64dc2c3071932666498734992f095c161838d081a0e942b38965110627345a78c9588c617241fe4c93936e1a825b9cb7302e12dd65ba809a9923203c5ce4b97815e2e5a5cdc8911735323e0488942991b18ac15e4c8b8f32115a644c54903b1321e1c4802e990b271c3584c838676202a640c4f102f931fe47885d898fb097c39d4c7b880602b263cc9590c8131de16a87ae98eb11e408d4c7387320102638c98f0cd931be259814a98db22e42cc4c6b844e1c12634c3cf00e5319e06e884c98cb14ac0e04c6393a21af2630c3471035317e27c818498bb23dc2f14c5b84da1d2a5c1c183170531662ef8b8298af099c5c14c558e8a2e0a629cb8307ca17f2628cb83011a17f258ecb1d1705313e2a28b82989b07545c14c4b870a2e0a624c02b1705311e4e18b82988b1ab45c14c4386722e0a620c809170530fe2778b82987b05ec5c14c3b853a2e0a5c2cb830eee2e1261ccb8301b62e1261bcb8310962e1261acb83037e2e12619cb8306e22e12618cb83002a2e12617cb83139e2e12616cb830d762e12615cb83068a2e12614cb8310322e12613cb830e5617f2612cb8307e217f2611c69100dd308648e8b82983f181c5c14c1d85322e0a60dc691111d3066348848b06c1305e36c8b84982b0e845c24c13808e2e12608c9951709303e33a8b84981b0c4c5c24c0b970a00c41454a6f94de2e12604cb850d660a2a603c95b170930163218b8498070b5c5c24c018f622e125ffc47b17092ff608e8b8497f7222c5c24bf98ac22e125fbc1eb17092fd61cd8b8497e72e0c35f8b8497e32e0c1a48b8497df20745c24bed970a13ec5c14beb970a23e45c14be9970a17945c14be7970a09bc5c14be5970a1d345c14be39706104c5c24be1970a02d45c14bdf970a25a45c14bdd970a26745c14bdb970a098c1454bd9970a1cfc1454a4f949e2e125ebcb8504ee2e0a5eac41f17092f4e0608b8497a325d45c24bcf8cb22e125e6c2f317092f2e3e18b8497931a440e74bc797062e14315841309f60af43a08698978b18fc2758543048a225c0a24b91972204825e1c7ab052d2f061e483fc977f2e0c3ed8385105a18945dec01317530d6c2664b7796ee2dcc4db80350aa6)) (q (ReplayFast.packedGroup 6 0x1c7c4348807015209144818d9d08c60fcc5ac858d05d20e4429b8b25163e38c439a8c930ff6172436a83fd18162a347198bc09c6b0fcc5928b1f19261fec2e486d507fa302c6788e3397e630540a28c21095138c60f385951b3a118c6288af1146233341158ac7158a2a541fe88430b921dd4271850f1226108c2e28135032a01846938cfd0b8204842f982bf1c0218345d38e2f0a8e00b44c9865b013e120457181cb183a1d6a717c78111b200b2716cbab0e0200fc31f84eb0a86022c3458af71c560c1c1788b3511062dcc1618db7104a00e42828973134e1c7c43488070152079c2ca8245120636742318b590b1a0ba41c8853718a22bc45188ccd164a2c7c5638ac50c921f8424283fd028a172468e8c2109c6324c63f89130e6a210c0ca8d2719fa04842f98e010c1a27143c081cb15c6196a715caf115320ff45d58701007e18fc275854301161a2c54e88430e6a38ac64989030b92118c6ce4e2b95ee2bd457987c105e2269c183871f1452065443485f3100e02a467e4e2998ea153a713cc7b164a2c7c0948c590fa538965718af715ea2bcc6128c5d174a38941fb89b9105a1b2c4f282e912d61eec2c6855718322c6c59a8b5d16b138966338c251bb220cc6f286d311c225ac2ab88c116352e963cd85c71bc937362258dcd174a220a6f2cc67184a31746f2882c971b18241ab4dfb953e2a7454c8dfa972f2e5c13d4c9195ba2b7c2d54ce598c6090a70aca7b17b22f9470a4cdb95820a5c2ae870118c6065466d8ce511760d52650c19515fa2bdc22e8ca119222e32680c0d91a01343e63c883d1a1d388e51881f89c43302c55186a7181a2f0270fc71d186624f270eca850d4e22042994e1b8e4626bc2c080c5121203642ca88b50eea1dc42878bfd1a6138664c9859c9c2f0bb45674e1590562f8c0d98bc909ca0aba709c94d0dfa297a708c8a5093e0b141fa823f0f8e082402e8a41147228ba707c585093d38363e089a69c171c7c4344e09949e083a703c88116eb2dd41684df398a23074573877b039533ee054871f19f52ec632b83b10b72114c355873716aa27ec14b8117032a165467487010aba02a440388690e3e269c4b98307176237cc4214e0588da2f8c31c4de398ce378a701ca21144e2e7c07e8723135e1604062890901b2210a700c043096e053c5cc839f12ed2ece2d3844b069a02fc1008163057200a42eb88870f561cdc14b86ab1766114c28285b90cae0ec26ffc0e30886214c45089ef16e137f653c8dfb992e2df65c98c989adb2df46b64df98e1a0eca6fbc55d044137d653d8c6717b226c409b894d10be1b1c5e48bed105537ce3ba82bf1abb143c68acd150b812b3e63889a3159e15c25cfc33f12be1cf435b8b9e9b6f36dc6ae8bb29be32c74636882899372c8c58f8b4b0c221eca5d7ca9f175e326c1684def83ce16525d5cac119d206525d6cb1d18da24125c0cb0115fe2bf457b833f17022eb445e827b17321cf45d589769bdb018c5f287f496ff2d545a88b7384ae2dcc6498b7e9a1b03646864deb9a06210a65aca6d0f0232d26f4cd130d95379e241836e9bcb32ac4194de38fb62e2a6f0c42b186a243a6efcc670fb637626edcc6d1812376a6eec7a70c0604326edc85517fe15f26eccc25106632ac5d14dd79b9232b45d14ccb86d2332c5d14dd598f62c9458f8d1d135a337666e81de9ba722d43b84dd184ae18ca6e7c1790ff224426e6c44b16f22cc40f14dcb963a17bc09788289b932c7c59081fa9b8f229c6bd4dc598a610fc5a588789b870ba44f18b369b832c741ee87ef032536fe0b489469b7b31b458e88289a4b0d6c4184bc3860e34b41008163057200a42eb888717861cdc5dd8d2497272d345a983fd17260b426ddc37d062936e614a8da9134634fc3f54db794f20b426dac1671b1536ce22e8c910be536c65d489dc9b5f009c30289a29af731b458e84c5087e35ea6b9cd73152a325a6d6caf915f6059c6c5835113ba0ba420a87bb13da30642e38b8a9aeb05e46ba4d3d96ae220c2b38d3d081934c62118d3106a936ae1be80aa9a7b2d5469e4da9983e225c3124d3d9a7a2a5454b873505a2324c688c38d04ae0b0a69ecd3d1a21369e44b8d209b4b30544f44da189c636826d1c46307e636862e487fb16fd367659a8883166636740e64d9f8f7224f26ceca7905a227340f189651b371b7c1194d998e3e03da6cbc2c500122a826cac85d0a09364e52885aa9b23316466b4d8f98da20a26c5cb1d1b1536365a18b470b55362e63688289b132c7c59086e49ae735b420683a50ace25944418d7305a1361e63d89e89b0b13f40d84d8389621dc26c0cbb30a0934ae69582969aff322c3944d7d8b721e5410f4d399a72220a6bdc4d519a617ba6bcc8430eea143a6bbc0a307fa2dcc3194d75859a013a6b9c9cd16a635c623187351adf1fec1f94d6d89c6095c161838d05a1356664b85a708960d3432b841d0a0a0c1c42e8d590e212a4663d8a909a0714a46814d01833634025bbcb77003d2e761288b9c9a5b34b413a4b7996f213026b5c65306b6082a6abcd5710e534664b289cd05a1336e0f3859508760d5c3ae87c90776136466d8d19057e1c042b2855d052e333464f8ba69ad30a5c6b3c55d0e0135966298b4b170621e466b82c91ac70d6c2ac4d618fd6357e2418002955f32143578aaf03ad) (ReplayFast.packedGroup 6 0x311c7194cfd98ba2c8c58f8cfc9c63293c60189b0992731745918b1f0c5a32e267ec62d197135260a288d110d137165518b23163e33246e28d490815357624185c29a6731b402e824d0af9389e60f8e26973f2e642b28b9f057e06525c0cc690f592e3e6348476972b3434380884303ce15742ca8b95171e1dd411581210a1e2e042118d330329333e6128c670452333a652cca510612e3e4218b8f0eea35743ce4df393ba38061ad8738974308ec1598b7299c312b443486e90e3d33fe5798af51746375c36589f598320df43dd4dff8c260a8c2218dff13ea27c467f4dff99c237fa6dfc75d0f920eec6df4b7f82c637361008d2d9a5a02fc1a68dcd05862dfc2258ba10b4d340e681884297730d3420e4d0d908634346504e399c722cc418b8bb907b2078a71cce390cee220a71cc9331771349e3458ba781162f0e2a18deb89d618fc6b3cd67079637aa5d9c1471c5b38b45d98dfb17852e866fd83069c5b34f45d94bb986f617b4096868b0116150c275863f032a359c1e581bd121203142c089af0e4611745dc822b172a210c68183970795359e01f8701072e359a674cce90e021574563829699d3065455f8ce89acf2eac14b4d6d8d7235b42314b95999a0a5a64fcc9f1ace2e5264fcac5052d2e560ca8abd19d12dc65ca8b709c07368470185649b43368464f89fd13e236726d0c9f91c5625da6cec9ab171138ae7158d9d019a232c1b04d9d9b3a20dc40280cc9b3b000447483609c5738ac6ce80010ba20d826cec837066e0332715c0cd02be0d826dbcc8d05092e66666822b158e2b143388993117a2e644bb4b73966a220c5b982c31b6e14145d58701007e18fc275854301161a2c666822b15ee2d642c682e91c560c1c17889031b3a118c3198973134e1c7c1228869100e02a40f385951b4238b45d088430eea143c211813500c217040ca82bf174e264c69384810426210c5e0835118a238e4624867d1c6538e61a881e70b2a1dd439189af0b0203144178e390722028c7008537146237ca700c75b15e22b1c5628e0105622f3c3d3810d147a17cc67e81949c032c9458f814501be0ea468e4ba19c5a2eac380803f0c7e13ac2a1808b0d162bdc715830705e2240c6ce84631b421b544c28b3511062dcc1618db70a0a25cc4d3871f10d2201c05481e7116a1654122863316b2163417483910a6e233c5788ac11bfe2e84666822b158e2b143b88c091c022eac0f388b50ee236742318c930b920ff46048b25163e074c5428e311c6a10440a283a91a39380639a88430eea143c2118135032a018422e8d2719fa170409085f3057e380422c8ba7132612045838bab116a20043b84b07960e2fc470d8bff18021d6c0518c1d05ce189453587db076e111432d4b0788b2302451886ed10aa37cc3ad4bc1958237fc5d0845d0329363e60882b109b938e66288bf11c7219f40518bfb036a09246c74e3997e231447194e319902037c6788c15028938b65d58701007e18fc275854301161a2c57b8e2b060e0bc44818d9d08c6368436a8985166a220c5b982c31b6e14144b989a70e3e21a440380a903ce22d44128af1158e2b1401c8e2d190238c471c8b3515ee220c5d58701007e18fc275854301161a2c715830705e2240c6ce846316e60b0c6db850512e6269c38f8869100e02a40f38da10b2a33345638ac5178238040908d2703292f066288b3515ee2d642c682e906a2220c5d58701007e18fc275854301161a2c715830705e2240c6ce846316e618cc1618db70a0a25cc4d3871f10d2201c054882500722f047168e31160e2bc45638ac5130a244c36a8e2107fa17246498735032a34245608dff1742117464080a903ce1654666822b158e28944bb88431326349c2408e369c731dc46048e391756079c45a8771158e2b144218a6b032a33f42f9845919a138e639a8c930b920ff44218a8514d606546788cfd17ca17cc152805c9b4336841f94e219902314454a8735192617245428e21014631247194e2f854a29a41db8a4d1c5d38de3068e371c66311c624875b0146039404083869c6f18345d580a903ce22d43b88c09054a11641db8387005a1bb45348c7f119a31dc70d865b0cde375a719cc6d0bdd38b65d58701007e18fc275854301161a2c57b8e2b060e0bc459a888316e60b0c6db88250072240c6ce84631c5a38c62738735192617241bf83fc9c5b2eac380803f0c7e13ac2a1808b0d162bdc715830705e22cd44418b73058636dc41280390a0a25cc4d3871f10d2201c0548245120636742318b590b1a0ba41c885371c5a38d471887349c6b324c71a85c9150a0ff25e0cc8f178232047164bc1991e2eac380803f0c7e13ac2a1808b0d162bdc715830705e2240c6ce846307e62f047198b05166a2bdc5ac858d05d2049c64786e1112a31245d58701007e18fc275854301161a2c715830705e2220c5b982c31b6e209401c850512e6269c38f8869100e02a40f385951206367423188cf15e233341158ac7158a2a541fe88430b921dd4271850f1226108c09a819500c2349c67e85c1024217cc15f8e010c1a2e9c4c984810b8a38bc2a3802d0cb631fc04f875b061a18925e0c73519261fec2e486d507fa302c5428c1319e138ce6478bab0e0200fc31f84eb0a86022c3458af71c560c1c1788b3511062dcc1618db7104a00e42828973134e))) (q (q (ReplayFast.packedGroup 6 0x31e4595851e9f7331b458e85089f6f31b458e89049f6b31ac1024fb398da2c740c94d05991234127d8cc5b15ba135a7d7cc2518ce20ca67bcc6719ed3eb66128c67122133ae6338c2519d53eae6338c25050d3ea66338c250a2931ce5918c73165a1d4a50dcc791436260a7d3c05b093222843388eb698472f5c3d286ff18453e965eb859318452ece42181b5176618243664d01908634040da4b8d90862ecc5c64d1b86aa346c1dd84d8973b0d545ce80c50b01350e0ca8d430be536ce6d981949b7f36fc0ca4fa3832a0afc19f4fa1832a117427a4d0384f61d6c2ee8480973709ec3ad873d173538e613d85dd0241355616883fd01461cd46aa8e39020a13da71cc7b51c71344668882d09a830b441a182e0974f0c1c2568ba712e601525bbc30700722ddc20e4bb9860e112c5dc4d2f9a5e0c1a693cd2705e20c1a6f5c145043e37ac46880f697872f0c12281449b9b05146e68d4096ff2dfc313821e9b33087c6cc8dea9bef0a5c3b88df71a0534a614b8d29022d3e7e01985f29f3b0ff405185c90f45355e6ab83fc9adf028c39a8d6f0f4537466e880a29a5b34b42bb84ac9f371ba42564d9b9106366c0f14d3b9a76220a7ccc883009601f27cbc8c503c52de65bc81e29f2b00e422586c29b0700e442e88249c5b38b46c14a5f8e1a163c52f4bc98e1a11345e44f938e1a0f5a7c8c70d0f953e3e2c280ed17913e362c282109f1716144cd4f898b0a025a7c3c58504b53e162c2821c96b304cc3e88b589f0704cc4aa8112966f04cc2928b36963704cc2328b1a9f0304cc3254f7f826627aa7bec1330cf13dee241863b02253de624181b9166d3dde2418107163527ee241892913f53066241874f18313dd624180e89ee7120c2db4f7189060c627b7c4830cc53db624186f09ed7120c2024f698906102a7b3c35b06da2cda61dc35b00e230ea7b2c35b016e30627b1c35b04813d861ad876a9ebf0d6c12e4f5d818604fc52f4a2f81861f9c5174e2381860bac7114f5b81860abc5e44f59818625e27abc0c30cbd3d5606181769ea7030c1014f51928222bc52f4cf1928212ac6784f4f928208ba7a6c94102713d2e4a0865c9e93250417b4f478a46089461d4e998a461b7474c4b038a46140c5814f458a46061c60c4f438a4623ba7a0c37d0b1a2d6279fc37d08e6044a79ec37d062a3a6279dc37d0eae2c0a79cc37d0efa27ea79bc37d09bd3cd61be81c89e670df40684f3186fa125a797c37d07fd3cb631b823f145d3cae31b83409e5318dc2764f278c6e1d82792c6370c5d2fbe2c8801717dd3c8e2c885b5145d3c862c8821b19e13c7e2c8889b1c453c762c8885f17913c6e2c887669e331d6c13082dc9e2f1d6c20384809e2b1d6c4af8b9a9c3325dc32d839f029d37fe4bb865b1c3237fa789c7a5115a2d62788c7a500222cda787c7a5124230ea786c7a50aae2c6a785c7a504e62c0a784c7a50c9e3062783c7a508693c163d2818a9e071f546784f01916233c277fc14319e13bf636a8cf09543034c5504efb8a422a8277cc2fd17dd3bde10c8a5e9deb0f1c52f4ef3894a297a778c12b1c453bbe2468e229ddb1ef47114eeb8ade388a774c5891c453b9e4648a2e9dcb05745174ee3899228ba770c78917913b7e29c8bc89dbb01945e44edb827a2d6276cc30116b13b5e2538b589dab02940894ed3908a2cda768c87716353b3e1d18e989d9b012474c4ecb831e2c0a764c5eb16053b1e4808b029d8b179c60c4ec3902e2592760c9990e213afe0e689029d7b201c0544ebb9092143a75cc40702412e764d78b9c96e312dc5b84eb7917a2dc61e98b709baf31c46eb4df59c2a37d26e3cc851b8d35ee6428d7a9973317465c4e3198ce38c26eacc851ba936be6388dae9b3f318c6cf4ddd98c637726c7cc8d1b1d28fe62e8a3e9b4b32144d64da998c636a263dcc7b1b493ad663d80049d67321402f4eb1990a0ca263acc7508bd3abe63a879e9d5b31d44364eab98c62542754cc5d0a193a9e62e89069d4b31742fa4ea398ba20b2750cc870c453a7e63f85ac9d3b31fc11c4e9b98d2046274cca330fc53a5e62e87ec98fb31f40104e9598d2157a749cc630f4d3a4664684dc9d1f31ec2544e8d98a2072a745cc8d0ec53a2663d87d29d0f31ec0a04e8598f60c0a741cc850d253a0664287f09cff318c1f14e7d98c6022273dcc8509a939e664289ac9cef31f44314e7598fa03c2739cc71075939c663889a29cdf31c40fd4e6d98e2013a735cc630c4939a6638857093f727ec2204e67991a26ca732cc8d0bf5398e64680ca9cc332144e24e5f98c6043272ecc630595396e64285469cb332141c34e5798f606aa72acc8d0655394e64686989ca32fcc40a4e4f991e2252726cc850d5d392e642802c9c9331741234e4794f620aa722cc5d11a5390e62e84d09c8331742dd4e3f98ba059271ecc7511e938ee63a87429c6f31c43724dbb98ba0662699cc091a6536d651984af188e0fa40b38db50fc636ec1a84e33963a38ca711ca6f1c4538266338e089b17311c6c54d8998e236226e4cc711b91372e6368dca9717319c5c54b8798da2e1a68ecc7b1a3937866468de09a13318c70f4c2395d2308a5e4cbd9179133c66058cf09bdb32346f64e0598c63812710cc7b10722fb428c4cc3963a330a70dcc471b69356653c8d58960f38ac1da4e35963a) (ReplayFast.packedGroup 6 0x3af47058ccd171a36fc4e58f19158e2bc47cf8a251c3235b44898af717760ec463f80cf11c621847cd8b751fe23dac04186d121a231545b98c9d10e239d4641837f1c95434659a8d391ada244c8688871193218342738e4a9fe33af45078ff09ed734fc7b58b21163e2b046e48e6905b6306a7f8cb351a7235b437c84db1fe235f26f7caf717760ec46918af1173236048668a791bde432c6cd8d1915ee2eec1d88d2315e231fc5d58b25163e34747a3903f206a3af44dd80811c1640c47bf8f9a9e8f31fc58f8b251a3a28c457b8b991a5e382c75e81e70b2a35e468a8fa3173e3ae478b89bb01022e9c7bf8ccd144a2b1c70c90cb1b3634646e884e30df2283c65a4def963203bc81a8f171a5e3e8c7058d151d7a37bc6bc4b1997760ec45d58bc31a9241368268d2e9eff31647bf4ff188ea29b47224f7f872234d40848f7f1ac611a46288ac718924344160887116e616bc7f88b191e8d43466248e751b6e2d94867c5af16e543368658b331f2e360a865cbab1c1a349c705904ca1932c9458f90c797063a3a862c50b1db93d1e7a3900997ba4022861cffb13ca3a8a860cc2518a22b943ed8ffb1fca377c4f28f770e5e3a8a6cdcebf16662cd46cd50bf9d563e1c3e350bd84aa3ea273acb25164239d285dcafb15f23c2285cd02d139628ac5148a23202a3e7c57d8af915e236746818ce6a16f29e45c985a6a16b37ec2d350b394ce29ac8518d30a163192429e8efca15f31347d450ad8c5a3a8a855c4d31f7142a657a8af31831405678b90151735429e46e8fa8a14b288c5148d43172d428e7168d78a1432d8c5b58eb096cf2dbc5b38eb0a13f2bf47a0509d97ba0d6c13580b0a1372d4476350999822394a84bcfa11b663c54578892d172d425640081d316f9424e11488bb1e2e37fa50dca0b13ae28fa793cd871d6a3a74214831b1e4e286a74ecd871d6a10a474e509197523f9a847cd43172d42365d18cab1f55422e29688a7052a39bc68e87a91a9d2f167d08db315e22e5a6b3cbc51acd4226335816f1176312c8428327171630ac1ae90879b562e02842c5c7189622ec7d78d6119c941167d19044a107346469d5081821e366272cc60d1cb141fe5ff8e5ea0fb2ff47e3507ba00e01ec709507995ce3fea75dcca31d76345483b8af11a8541de7d18cdea0eb2a1c7795073888a0f54838cf9f19bd41ae7d1906aa0df3134675506d9b663e8450e8b96a0d72e6c8328f14a0d33ae44e58f9f143a38e2833c9f313ee26ac7d35065943a350a693ce0d1a4e382c831cebd172941864408ff4a0bf1784678505d982e3fd282dca1320b32f5476e5057812a3a9a82ac37f1df9368e2718da2a0a72de47ca50519d6a31ec2148a1aa09f3364685504d9d7a40fa825c98509c63d6464a8dd1004630347815023983a2bc46729023207539de3d48e769d83406454f8a9d15323b0469d8d41169e2d4c6ab5019a0322a7c68c50499f4628a45119044a08f3c5c6818af11f3d411678a8b9b15e2350a821ca7714e22a1c25e5041945236cc5118af11f422e5a81fc1e71ad2165481ecd17203940ee60e8e6aa0732e64788503794462e5c8168a291f3e337c5cc8d291a86165468b5035a05a28a47cf8f151e2e350c5cc902b9a2a34a4815503395d22bac6725031953a2a64817cdd11aee2d3464c4ac39c5a35e468a8a291446328c80dd01b1a8537fe6ff8ac30cb619c40a74ac3957e2b0c5c4502d971a36fa815c5951af140a622d84af1d462ef46724ddf983a2b9c5c58ddf0da616847fd5027988a3eba812caf11f3e3c5c60e8ce51cd6408e4ab8fe0a043311412a8249203f3ebc6538df0a03b28a45118b9ea0373e8c5788cdea0332a7454c84e316f5405e80b8a2b1452288c7d18d4315f62be45788d9d19be339a80bca2b1446328c5cb901595ea2bcc6738d9ca0272b9434b8ba29b7331c444b8db8998328c46288cc09c5f31b46428e2e995f31b458e8cae977f318c5df4dd998ce37626d6cc67188a36b275bc05b093222844bb839f1d6d2dc602d84991142196c0218b709bbf312c6ef4d75896a31c46ba4e4797b61c340068e46a023294438685f912fd403e5ed858513be391a69bcaa30266253c69b4e5182660e2c728500d94a2030c0ce897ea01729444a0890b12fd3a36518852305563a32804c37d081e02c2803ca510c6e10944bf500597b616443638e46a0072f742c883a70cfd400652885910ebe25fa7ffcaa30f4a119c69b4ffd8f4a1d1c0584ffb94621e9442d8e8c9ff32f6c0d98e469fef2f6c1a98e469feb2f6c0d28e469fe72944140897e9fe32a8c1648d369fdf2a8c04e8d369fdb2a8c31a8d369fd728c429b8e8c9fd328c43c38e8c9fcf28c40758e8c9fcb28c42248e8c9c3f318c38384af1c3d363e6038d8e99ab319c6268ae5184a317433784a110ce33541434dcf984a319c25a8dce9b8331b46e04d65954618446b24fe395d631841694fe195d6318408a4fdf95d6318431e4fdd991212427edca4f18ce0ef27ecca4f18ce1bca7ebca4f18ce26c2668ca6b18da33427eaca0718b610026a3ca771a8d3f4e63580929fa3318450c883e9f9f302463686ec9f9b3024636805c9f97302463683b69f93293c63389b09f8f293c63385829f8b302463682089f873024636857c9f83322c46d4fbf98ca1bda7decc6501fd3eee632854c98f3)) (q (ReplayFast.packedGroup 6 0x38d477e87db038e34c48599185814214ca8cfcb691d0130ee1868cfea13b427461d518f995e39ea8a4cd3d17760ec459a8d391ada452463f878b1a92435661080df1981460e3dc830d1bad46768689123139646748c190d5166a360469c8d6d130a29e4688918f22fe44a4851518f9b02435459a8d391ada1be48c78a0f14da05b472451839c72434c5078d81166a34e46b686f914da05b4724519da246272c8ce90d121aa2cd46c08d391ada261453c8d1123062e845ba917f2312428a8c1cb351b0234e486890d5230635b437c919f150e2b9c53c8b351b0234e469e8bbb076235e42ca81e71d7a46145788d6d130a344489189cb1d723c647cf8c1d1ff63a3436284691c6a428c535913b1f9a3f2c5ba8be508b2389c64c91871a91467e8698a0f14da05b4724519d9c72434c5078d81166a34e46b686f914da05b47245193a32634428cdc43f1db146666c08d3d158e2b146c28b0302ce3eda8cbc2e716e946566c28e8d186638ca8c9c3dd098a43fa8c8cc071cbd463e5788c631b0229e46bc859503ce3af47058d3d17760ec459a8d391ada084c89190d31d723e7c3bd88a7227e46367a3857f1cf544a65359128a27f31fc89f518b8b9a1a9c5be5127a24e39aa8c4ca6b2275461e5c984111df946166b68c810542037c64e8d49151a44428c1cd8121a2435459a8d391ada1be48c18a0f14da05b47245183991e360453c8b351a72344489189cb21a63c6460e909521462b9c3bd8ffb0d8a38d28c0cf691fc943566c08d151f463ae486a90d2a2ff0f742628b72a1ab34545cc90d520ed45f66228e32a1ab34545cc8ca315e2350c59a8d391ada1be4536816d21a945ee0f38dd2a2f3191c6f651779af216540f38ebd1c1634bc5a88b5521e945d663b86971cc21de46be51739af216540f38ebd1c1634bc5a88b55218945c60598a851df945be2508dbaa2db139c1bf8b7ca2532ffc8945063a09a35f4831516b930a43dc5f68be31f9a3f3c52c8abb22d342c45be50c589ce0dfc87a5143944e28948a88e05179a450a8a4ca27144a084c8a490c5040d44268849136a2cf289c5129149040e2f3483f51659f463c5a826c65707622eac6cc8d7d2099458e0988f4b0c523984726860d22c319246cb4cbf997e31d28afcbff1f99457604a8eaea27b3984726860d2279456e5e987491dd145662428d86a2a72bdc8a951458df2084c8a2510597562e647168dd31586079c75e8e0b1a5e2bdc8825157a24a44d46bc5155a246272c75c8e391f462bdc5788d151f3e454e5149136a2a3300c72f514f979643da8a6c3a91a91452e7dc8ca7217943868708d889be737cc74a50c5979a284c8625149832238128a3cb4b193945167208a451c09450e0c88206a283428c68a513f8752131c2448d491f362dd45e78827180e397289ecc990c922e4a89dcc011a663f3464c8023172544e657e91379a5e35e489ace0b0b2a3af40f35133990214b47748bd31785435e75c8d7921ad44c6640852d1dd22f4c6a4512f9002074c87a512d97c63b72895c88d16e544a684a8fcca24f2e1473151259bf634f469750dd94d24372891cb8d1b7d4486273837f10ca40ba88fcb21163e43847394e419c82295c721511d9cea3f8288dd0cb1b362cd46b690191a7235e46c0859503ce3af47058d2f16a22d546d15119941a392288bca87088d44562f0910ea2271044888cc151df9443e5e58a151dd144365468efca2173f345318d791a6144265aa8b51220f344487fd0ff193940f65cc9103194544168828afd207a34ba882cb99194635e468a91039a86287483b51019aee374487fca95193143f64e58d031e2e43ee50e8f9ea1f3299c29950f7942a259c77450f599323252526c78f19a2293472550ef950e14ca879cbab173240747d18b9f1e2e43cc80e8c7f01de020487790cb1b362eac5e08b25163e43d45d58b351a7235b44c290f7166a34e46b6813b17760ec45e08b21164a2c7c75e8e0b1a9234bc68e887b1a7e43e423f866f1cd2321c7188d3121ba428a87cc4a11b9143de0f38dd317fe1e3c7e650f59b0229e46978b191a32382c68e8ebd10f6079c69f85951ba635e45ff90eb21da321c7188d3110ce37443c784e3130a3f32879d0d11a5e382c75e81e71ba62ffc878cb35219a34e46b6898514d634cc7e681d31bf943be5dd83b117562cd45928b1f21de360469c8a7916ea43c487682ed196234746a48ebd03ce29ac6e950efa03a2eac5e08b21164a2c7c6978b191c16347475e887b03ce34fc2ca8dd31af2298c69884a121dd43c65e08867216543be3378e6ea1db2c8458f8e7308fe39a2875c13b1c1e437c3e38fcca1d332cc73750e7941e28fa717ca27141e29a46048e2f144e28945078a691812292452581e91f96081c09882f51e962f648038a5f0c524392717ce450d1a1bac4d48f531e96023c7e68e2f17c224c483d50e59262392a871ca7314e2392a870cd531f55437e271853d06662dea86ed0db1b02244c4c28fcb08b2293472586491bf9436e6c0853d066637f286ccaf7166a35b469c8d791b0233ee2ca8d2f19f6079a86bcd151f4543565078a3ea1a72b1c6668ac116e338644f989f713f22dc27bfc00f20b53d1e4538f6a98373e8c6bc8d14994b3124438861b1b6e329485550d19666414a7f8cb351a7234445cc8f171f4634546bc859503ce) (ReplayFast.packedGroup 6 0x467459a8d391a2245b46b68835130a29ac86d8fcd01ce2f9455c9168a3ab2b9c5788d8114f2467459a8d391a2245b46b689130df234f45dd83b11732328c7d18d431d7244f48698c7f141e29b48da8e451a92292c2428e4aa3a73fbc5c18d48a39f46746c08d3d17760ec459a8d391ada43dc8e78bd723a3184486451cf9226259c8ad8e4b0ef237aa8e6ce3921a5472e59a8d811a7229e46b6919d232e327475e8d3d17760ec45cc8fa320ee43dc8ad8bcb1a92359478b516b9226259c8b58e4aa1bb2bc48ce8b351b0234e46b68b9919462eac2ca8dd31af234547d18d431d72437486951c9904631d28e3cde71d4539d65718b9918fe02044308e751a923af40f384a10b2a375c6bc830d230d47162508dd698773af45718c7f236a35242508c3aa1db3af46b68b2518fe21846a48d211902184464e8a8521d9470e5d4903a9ceb2b9c5928b1f124e46542348d1c9fe32b9c63f91b5233a2cd46c08d391ada244c69e8bbb076229e47058d49019e238c0778ff11c963e6c60e8c831ff639d41e8887116e52df64de88e516f947063db8d48a37346e478c51bf955e393464c89bd1725326e5c18c9b0c223da47f651bd8ada39a28ddcc551ffd2e7e8ce8a79166a360469c8d111ada465c5c98c9911ca2bc44898d3d17760ec48918b99155e392c04088610c1a2e7c7cf8d151e2e35e460e8e350b2a1b140f38cb11d7a44a46a451b99c4e35228dbcc81090a3fec6108d48a36b308449391b1235146ce69b8fe8a3633a342344c3b95c62e64560853b01de30ec78b5129a33a360459a8d391ada29e45928b1f1c4e2dd48cb8c9d1706225c74451a58c923bf2898cebd2246272c5cc808110c2340c6b28d48a1b7467459a8d811a7235b44c290db1f95465e3248a8d137a43b28d4cb25163e308462c8e88a33b2cd46c08d391ada261437c8a791a222c8c58f90d1233a28c48d4919322762dd48c491af214638b464e8d1521ae40f47df862d197144ee89d8d10a1db303477e51a9a33a28c48688d811a7a2eec1d88b351a7235b453c8b992352456c8769197166a360469c8d6d14f21b8c5ba91af193a2e0c6e251979a923af40f385951af234547d1903d1926327488a91af232d43b66c08b35233a34e46b686f921da2cd46c08d391ada46748ad8a15235228c486889851a7a2eec1d88a791a2244c46a486e316ea46248d29199235e32745a59128a35f2a1c2f09149981a45228c3cd1522c946a68ce8a3121a2360469e8b3523522b9417c91871d7a079c2ca8d791a2a40f431691ad19263a9c6f38ed6a35b18b423e8ea71d0246ae65b849ca353360459a919d1a7235b437c918721db3af40f3859521ae3efe8698a6d02da44628c3cb351b0234e46b6919d22b6285451890d11a7a2eec1d88ac7164a2b1458f9187226235244608d1d08d204246588b030dde3a0c23e8b591edf2e0c69b519197323c5c5e59190a30f2cd469c8d6d22b6285469e8bbb07622c9458f9131230e352289dc2b3047643fa8cbd1971e2d44a65c18feea34b31fc8ce90d11b0234f45dd83b1166a34e46b6821314f22eac5cc90a31ba634540f38fa31d7a352437181f516ea3c5c6038bcb1cbd461e73d8cdd99ba34728d3cb2116662c7c5978f6b1cde39a471389911d41456e50a915aa33b434453c8d81166a34e45cc919d234e46748688b351b0234e46b6898514f234448c38ba122fe2dd48c490a322fe2eac6c08a79166a34e46888d6d130a2e845ba91891ba6079c75e877b05f234f45dd83b104262e645918b1f1a2a3e8c8d2826519922dcc64e9129227e0ea46a451299b0234f45dd83b1166a34e46b68a7917262d9489f8dd51a91461e8ce8ae315e243446c08d3d17760ec459a8d391ada29e45998b23163e2b048c38d790b2a079c75e82f90ef644a489d90a3195e46547588265000e113c66487b316e6327458b8b6721422da47db800b0d8a27746f38f6f1ee23fec7af8e01174630cc5c28c2b184230747f18d491d3644fc38a8b7521da3efa894d0d10ef60be45438d8114f235e42ca81e71d7a2b8c69e8bbb07622cd469c8d111ada33045c28c211b8a352464e8c1508223bf48c790952145469e83b8d15234e464c8518ae505f244a28d3c2f915ca360459a8b9920ee345469e8ac7158a2c8c58f9129214646641328cc91db2134c7db800b0d8a379c785862d1d4d44a65cc90771a2a2cd46c08d391ada261453c8b8d1a22448c4e59095225229ac7e68d0317e22fd45fe8bb31a361f6c12a8dd8a34b2b8c7468bd7184230746a48f1705624642876c42d1cc944ee6c08b351a7235b44c28a791a2229ac89d848916e944fe6088a87082245263538efca347330473d8b85041634946db5187a33a2b8c57890d1166a360469c8d6d130a084c53c8d111732328c5d58bc116462c7c68a8fa31a86461c78b912905f21dec8d1919d21a21dec17c8b991a2a3e8c8c38f171b022cd45788ca31a862b8c69e8bbb076234e46b6821314f23af47059149227e2b8c59a8d811a7235b409d8bc11582463c73d8cff0afe19bc69f8d312166468487651a383ce374c8ca8caf231e099463f8cc922862dcc6988b671f6e002c6f3866f174546866438e30a30f360459a8a8715c6434469c8d6d106a29e45e08b23163e307417c877b19823fec74682e713ca1b141328b75199232743538c0d1746)))) (q (q (q (ReplayFast.packedGroup 6 0x79c2ca8b9921b234547d18bc11a1634dc5fa8bfd17fe33cc6988f1704aa1f6c6ef50b18b8a1e3c5358a872196366c68c8d65130a244c41a8fcd1f96039c5f28ab92162293468a90e322ed29365438a6b0f1e26147e68be52162171441a80e71f962ae45f0891318122e64651901d1a862a845138a4d201a01ec7794e2f8b8a1e3c5438af12196366c5cc8ca3141e3f4c80c90d91a2a38bc6a14fd394d6302437c8985106a39147e68fcb01ce281c5f08bf514922ae47798fd32002235273acd6523422e6269bc4e314d63f3469981d316f5468686690f122ae2ffc8c3517b930a04ec1098ae714d6432c6cd8d19171a2bc46b2912317321dec17c917b1a2a454c7cf8f1717fe3f3469981d301e640bc2448dd71cf63304337820b18662e1468d8d252342398a8bdca6b15e22e64651901d1f46350c78b916717fe3f3469981d301e640ba898c66f1bad45ae17c877b15ce2c8c58f8ffb1fca1bbc7b4912b9d62332489551759bbe079c2ca91bf84aa33ca8e7cc1d15ce1dec17c87b91981472e0e988011b2d45c60b68a0f1c9137ae5908b1f114e47563dc8e6ea1bb35845c55129a2a6350a879cb991f463c5c5188af71aca43cc0778927163146d68da8b18a347318c5738af71aca2ebc6978d6d05122f945f18c011e4e2dd458c8d672369459e3bd82f915c62bdc6b28b99166a2eac78b8bff22ce46d46608e7b163230cc5c28bd71146468c72f8dc516b221c43fe8ba6a2cf31fc8b34bab983a0b9c660516994c62ff4699519d98663fea86dc2491be1359659a8d811a7229e46b290db21fe2dd4647919d1ada20d44898d11150e17148cb8b9319322204607906119de1e1455b8e4aa1ff344430d85af21fd433e30d90cea1b746742e290db22d23594647919d166a360469c8d6d122634f45dd83b117562e646e990a303ce345475e8fa320ee40f470590f712ce456c5eb8bcb1c9a392c6a48f1718fe320c16391291f360e441848d35176d45a68ce85c522d246742e290dd1a2a436c85150dd9aca323c8ce8b351b0234e46b6883514f23e8c75c90d311b243740f38ebd150e47545368b75110214ca6b2d19d0b8a467459a8d811a7235b44898d3d17760ec453c8d1116462c7c6b28ae51bd645c48e58b75232e2df45c98c9d19322d2c8e78d151af246642ca826508d2079c75e90ed237e45d464087b2a39f29e459a8d811a7234446b6919d23962dd48cb8b93193232745be8d6522e237ac5728b991f4641dc81e8967221e3c5c71a800b0d8a379c658862d239e1a5c75351cb9aca45c46f58d811a7a2b1c5628c491c66002c3628de71e162b9431684a11d4d45c66f5919d166a360469c8d6d1226261469e8bbb076229e4688917116ea465c5be8b93193a32648e58d151af2428c2ca8c0122d6079c7e79131157639828e5cd8114f22cd469c8d11233a45c45ba8b7d1bd635b45d58b9920ee472c8b5917aa2e337ac8ce8d811a7a2eec1d88a79166a34e46888d6d17562e648b690db1ba6428c0f38d151d7a3e8c83b90f712ce456c8878bed1a923c5c8b88c591c4e32740848b4b0c2234da6f5cd6515ca467459a8d811a7235b44898d3d17760ec453c8d1116462c7c51891691bd634546bc859503ce3af48b68e751b0229e48ce8b351a7234448b68deb1a2a35e42ca81e71d7a35948b48af115ca35b44898d3d17760ec48918b2116463124719800b0d8a35748db8e4d1c9630ec6418f9f23a61a5c8ae51d39afa46dc8e94e7596ea465c73a8b9f172632746408c99169646548ba82650f6537ae6b2916915e22b948ce8b351b0234e46b689131a7a2eec1d88a791a222e646518b23163e350c6f58d6522d2467459a8d811a7235b44898d3d17760ec453c8d1116fa39d489e4deb96ea3124719800b1bce3da48b68a87227a31fc8da84a11d4e02546f58c810c92451a6f5d16d1226392c306829f193237ac8dc8b92a28f451c3d951b9982a41528e9c29f1c9545a659a8d811a7235b44c28a791a2245a45ba91d31a2a462485151d3966a360469c8a791ada46748b48b75232e32741e88d1116fa2bc45188ae5190a244c69e8bbb07622e646518bab1a8644f487990db183a374c74681e708d243b28b4d1691a2a436c851516995e2467459a8d811a7235b44898d3d17760ec453c8d111732328c5d58fa31a8645b486d913d1ba630ec0f34d65a33a2cd46c08d391ada244c37c8d3d17760ec453c8d1122da436c6b291691f7e34546bc91990b2a11a40f38ebd23a6360459a8d391ada1be46b28fbf1a2a35e42ca81e71d7a436c8b4919908d2467469e8bbb0762448c4e591b91b022cd469c8d6d0df2283c5368e48a373434c71c896722b6443c8dc51d396ea465c8768c9d237e2d2c640848523a53efe5cc8fa320ee3ae47df5169966a360469c8d6d0df22e6471690a321ae34547df90769acb360459a8a8714f234e46b68a311aca45a46b28ae71b0229e48ce8b351a7234448b68d6d122634f45dd83b11892475c68a8d790b2a38cc0f386c513ba3af48db8d451fe239328ebcaf11b022cd469c8d6d0df22e646518fa31a863ae48698a6d21cd45a65ba8c0f20c21e145cf4d6595e2360459a90db14f2467469c8d1122da34f45dd83b11ada244c5cc8ca321ba428c0f38d151d7a3e8c6a191d5227a2dd40408861232e3c5c6a48d651939436e5438d8114f2) (ReplayFast.packedGroup 6 0x3922826caf71aca43ec8698b171aca1fcc8264b178ef62b9c51891d316462c7c5609195195e09943d98eb1162e2d2c5b984d3111a42847db800b1eda3dc47d8807ea09b413423a8e40a1f7448c75c90fb22a93a2669f800aa1e743cc6a44bb797c22f7c77950e389120acc8d651119ada444464e50b19aca32042968f1f17a62c6267ec7db1bc9468e5938b291d61474e53c91d31aca44148658d9b173234648d18cfd2346474c6b29105173226144898a6b0f1e17147e690b117c643dc83b8d1521c644e267ed11b1a2a41dc81e85c512ce285451090cb1b36346488d8d151f46437c80c84e3181233f457e8967142a35945cc8b25163e126c7a58f591e3e18a45f68bd717a62f2c7258e4d16323c5c64182c718fe2e9c18490f1176e325430e8b8319623a2267eca8714d634dc5f08be322eb3bb4526d00b1ea143c65468f02945728ac89c51a3a196366c68c91d31aca44145cc8b21166a2c8c8d18c7721e235b488d8d391a2a43347d19077207a3ae457e886f02da41348698945023e3abc0b58725196e331488d8d151f463ae40b690d316f62a1c50a84e318ee2e645918b1f038e2b946648ea9192a0c3482f8f171a6e2f2c899cf4b1dd943c68d18c772196366c68c8d65220a26145438a6b02da43c40e388591a2a455c866913314463ba48ba8a4ca26734544c2821323a6359489189cb1732337c71c90d315ca44cc89c8a99153a33f464a8e05193144ce6b2910514d626148e986570762348c89190371f3e45d47e68fcb17ca116477e9176949b2f8c7e650f1a34621640e391d31aca44145cc90771dd22f8c8788b9920ee456c6b2903d15fa2c647d181c7221e3c5c8b18eb9203a216463b8a4d226607d48698dd50202047c82651a3a196366c68c91d31aca44145cc8b3516462c7c54391a32196366c68c91d31aca441459a8b23163e084c4c2911922ae43347e98afd19f632e437c8a6b141e392265cd0d305f22b943168ea71972279465b8f13093a11f47028a23142a44cc75882b323953f4e41a89851aca44145358a8723a6195c1d88d232246272c5cc9037207a2e348ba8fcb1f9a039c2998be517e22ff45ff8ab9190e346c87e91771dfa178403d8e391fa630ec86951198df235948828a6b23a62e645e08d1520ee40f47df862d22b6446457e8a4d15ca2c648668e7521e2307c8c48bfd02522efc69851a389c635b488d8b7b1a7234548669077207a288450a91a314d6302434686eb200e3d2c8b551a39f7e18b465c8c950bc2417c69b849b1e422fb478f505f8bc228545f28be320be3bb28b5cf5117c234da702c47d0c5a3a9c36580591e7a31846b291d315fa4414535912313962e646bc859503ce3af47058d2f1c0a11f43168ea70d96016479e8a6b0fb22ecc5fa8fcd191e03cc8d682e7206138166818bff1f9a323c8d68c7f1c0945ee5ff8fc2a2c72bf48b1517583a620048bb51c58e922f4c78f5163a03a44da526c2f915ca35945cc8b3516462c7c68a901d20ee18b450a913319723a9c36589e5196e344c84f8cc5093a016486cc7b321422c5c03f51d596422c7c8ea4cab99563eba717cd1f08d145c6515913699f7448c4e58e3921ae288c67d5133964e34bc8994b7b89c6074c4008b7aa3a7359488291d3191e45c453c85c514d62a1c6b28a3122aa2bc48658d9b1732328c5e08d191c5e434c57190b1203243645268d1505ea350c7c991630a6631fc2388d310cde47128b8d1d31aca4414560917115c629e48ba8c770e4e45ec6b2910523a645c453c91750e4e2bdc437904d18ee2e845718b2116662c8c58f8ac1165e025475386cb002632f46a68f631d5e03ec67f8e690cde3a828bdd0cd1cea4624186864d19fd45d66b28bc11a1645d48658d9b1a3229ac5438c8f15ee2e8417c877b2396138c5268dd105ea3e4c4408532a2eb43348788e75224a455c5fa8bfd1c1634c475e87db22e9472e5358a87191e35944c288351f9a3f2c0738be518022ae48178dd119323bf45b28411163243ce1d48dd4a3132cd469c8d6d1a222dd44c29188a2e3359488291d314d62a1c6478a3122aa432c6cd8b3521a6283c0b68fd309c635b469c8a79219a34645d08dd122e230043758f4b1a6d474e53c8d651462455457891052196366c5cc8ca3178234645438a6b23a632143c785c51c5e434c85884e32032436468a8d43149a0bd48b18f9321e614cc643888108e237446988c4f1875474e6b29105150e432c6cd8d1915ee2e648e991cb10de1c9c0e389d7209a45ec59a8c1d22d6433487891a31a7145ee73a917b22d6138c80c90d9170a308468a8dc516323e8c64a8f17182a074c7908bff093634da8e5ca6b150e432c6cd8d1915e22e646518b35239635945cc91a11aca2f0468591cf219a43c4892915717ea2ff4705830d1a623af48ba51a1a2f646828e5c4e31ada406486c8d391a2a43347d18d4323962cd46b68d39219a0be43bd84e315ce29ac5438af71aca2c8c58f8c1d17563f946608dd11ed207d460080f319922c647e6904b082232528e5cf1717fe34dc09882f50f8e472c7c98f870a6622048b38dd0a3a735948828a6b150e28c48aa8af11812432c6cd8b991946434c50791710df21a3437589a9203243647a58d151a86289c8e58fcd200e2f847094c3b8fb646de25090e0949b2bdc6b290cb1b3640646978e0b1d7a)) (q (ReplayFast.packedGroup 6 0x374453380a11c623d24473914318fe0ac486a4fc1a2462e647e08bc71f6235948658d9b1a3233ec5cc91231f82195c1d88d23206e40f468a8ae522e646d448991d312ce43dc63e910f1c9a2f5c83190fd18fe0254623830d1cd62ef47534bc799be3e7c7d88d652196366c68c8cfb1f82195c1d88d23206e40f468a8ae522e62a1c8da8b8d106a244c5e38dd718fe393473086490c1a45da5e3c66f1a36299c2388532a36b12847d84c7da2e62a1c489896721ee392c5f6877920aa45da6d2cd491d7943e66058ef29f832e347d88ae3106a04ec6b291231732328c7e091531f3e350c87c84a11f6143e687c800b1bce2e8c3378d1b14ce36941868fb09b4b3c5c6018da4a1f32a1c5c68ae321f2474c58e8c451c6637c46e5866f1c4943e668d8a672366323c87c4fc19f622b8c57b8cfb042635945cc8ca3178234547d18d431f8231f40058de7174619bc698830d1e2e450c63f80ef236a28326d2c4711f9146065918b1f07a22d2c3d950f988e214ca8d9d1d31c663edc6198c3509a62dcc1e88b4b2365436e61e90da98fb34547d18ae315ee084c8e98d6517322f045928b1f18fa34c487c90cf23023c5c8a18c7f01de283458c887b124e347287ccaf723a635945cc8e351f6e3c5c269914316e603bc5a58c9b163146068e98b23163e30746238dcb16e62d745af91810f6531f68e98b1d188a38cc6f88dcb0cde38927e0c4a11f6133ee6b28cfb207a34548ab90cd171a20d48e98fb12196366c68c8b23163e2b9417c8a871f82002c3628d851bce3da424e8ba3199231f4647867d07ba440433790f898fb0be45638ac523463c2a7e0cd65207a432c6cd8fb105f22b9432b83b11a4640dc5c68b99224620d409d91d31a323f04647867d07ba13148808c7d061a2e8c0098d4d23a931f687e8c0718fa379c5d1866f239e346a63ecfdf1be2311487c4fc19a2a35945c691d31f62432c6cd8d191f6e38cc2698c35188a31246e28d1b2202299c05085330b9a1a9c8bb50f9a1f2346a7efc69d0afe020c2ea8b99224643f4603903d1a2a0d7c10991d31aca195c5908ac716662c945628ac104923b1c5d98fdf1f822c9c5948b9518fa369475e8c7f1c163e6c4ed8bc71cb9473e53380a11f9136263378d8899f73ec46b28cfb1a2a455c86691d322fe448c6b291531f3e2b8c518821317322c8c58f8ac105f21dec8e7918f232a32bc7588f1718fe09942278cc916e62d9c5b48fb70d8a27747fd8f5f1c0230cc5eb8c2b1fc6397c74dce9b17f22eca67dcb9919463e8c6a18fb1173233ec00586c51bce37bc5718c1d1ff616841868ba29bdf37bc78b4cfba3a63ec459a8cfb1aca454c41a813b17322f0474491d31f622f0460e8c471c6a372c64790cf16e62dd45ae8b5f21822a1c87c8d309d133c5c74491d31f622c746228df11c66372c3378e249d1341346984cfb9a7243348bf8fb71c66134c67d4def9bce35948a98fb115c604ec5e084a1174619bc8268d3099f730d46e28b72a09b299c2388e30a1f3028487c50d5a1aa2c628d4d1a916313ec66b28fb1209a43ec46c90d2a1f73ae48aa90fb1f46288c89c8d14a09b35948268afd15e233ec8698fb12196366c68c91d31732283c6f786f913523d4c271911b1a2a3e8c83b8967238a3c7c58c8bed17ae2f2c78b8e8908d2361470d4def9aca413457e8af119f6434c5078a6d1c913a2671391d11ba232544de90f0a1432f24777504d9aca43ec8698fb12196366c68c91d31732328c5908b35163e41346b290fb2142434a826c4e31ada406488d8d391a2a40f46a18af714da2a1c826868d0dd6015c7a98f4f1f0e023c8588533190e22046e88c491d12359463f856d1c9a121458c4e89a19e38cc7448a8715ce2bdc64291d31aca168446091951bde2e146108fef16323254242837f19e146467fd86d2a04b40848124e899d1239a2858c4e7216133c660a8cf0a1630dfc6cb504d94da439a6f7cd151f46474c5cc8bc11ff61b147198e35188a3c5c6f791431a61418e32b83b120c5428637c8a0f14da392288cc61911ca39828b8caf722e13ec66b28fb122322bf45788cfb02da434a88ccfb11aca43ec0b690d2941b2c845998b1f165e34fc7b98e691b920b6c7504fb19f62432c6cd8d1923a62cd450691191f6128366b68d39219a28347e9c3dd098a368a7d8cd6521f6434c7d88fd31aca43ec86990cb1b3634648e98b9919464284271911b1a2a40f46a18a3122fe2b9c3bd904d0dd629b45438f4f0a66229c4408dd10912463a7e9d0cd141e2cd469c8d6d0df229b47244fb19aca3ec457e8af119f6434c0b68fb1191e432c6cd8d19166a3f4c6b68d39141a43328e4cb21164616fc8e44fbf944644e2506cd6515fa2bc467d90d31732446c68a9077141a3e8c2718b25163e3efc4d48057216247147c38b19232234740848cb10dde39ec74188c108fa3dbc6d14fbf95e2446c68a8fbea32331fc37181f5232237427e9cfb12233359457e8af119f6434c50786f914da3922702ca2d2271390644482069f633ec46b290fb02da434a58bcffb05d93ec66b290fb21a62e646518b351f62323c8658d9b1a32428488d8d15207a229c58b4fb1a19a34e48ab8d6d1a2a1be46a18a6d21cd3db63bd8ae71462323c8e98b23163e46548c7826509121ecc6e88b4b0d4e3252850c6f91aca43ec8698a6d141e) (ReplayFast.packedGroup 6 0x1b147194d93a07a345453c8d19223629b40b686f9147d33067cf8d431e2e2a1c0b68cc119be0f5488287b9114e311c68a90cb1b3629e468c911b106a29b46e38d93191e0f7433e8533110244026c9cc47158e2b1471986c51b0a12748d18f0aa04b40945078d65166a1e048668d391ada1be4536816d147d40967cf8d431e2e34548ab90cd064a12e4385910519be2b9c60e8b8d150e29b45d08ffb07a22dcc5078d65064a12e48828a8714da34548658d9b14f2346488d86f91c7e316c6238dcb13ba2ea47af800b1ee22e3468a90cb1b3629e468c911b106a04ec26990251a3611c47e48fd9088e2edc6328c891b25416e007905aa04b311c8918b99158226448124ba18d8a1b4c6238d152196366c53c8d19223620d471a8c8f0a66321c2388d1b13223eaa660c77b15ce30747f288a70f7233045d08a0ca3a735948918b9919462cd46c08a791a7234446b68b8d106a474c5d591d3166a360469c8d3d14f235948918b9919462b1c5628a8702da43b48e98d81166a05b45368a0f1a7235b437c8a3ea1db3e7c6a18f171a2a43b46c08a791a2a29b459a8d391a222b9c3bd8c1d1ff61b141769177191e425471a90a2a2ef360459a8d391ada20d45908b1f0a66321c45387b91cd143b666f8ecb07aa32ec85191931c692eae868832509721e047cf8d431e2e34548518c47150e29b48b68533190e11c44408d1b16ea3f064c8864d223d330664287b9183a33028e9cd811a7a2eec1d88a79166a34e46888d652246272c8698eb91e323e8c7cf8d15143a290c6bc8e390b2a30740f38ebd23a6360453c90d31d723e8c68a8d790b2a079c75e912313963e7c50e8e3915ce307469e8bbb07622cd469c8d6d190a1dec7f38e8d1ac609947e08d49114e460464e913f16ea44ec5d551d3a1a20a948518c47150e45b48e98c8107a2249c8888d48a3a729e46c08b351a7234448b685c51d7a2b9c6b689131a7a2eec1d88ffb1fce1b146b18e331b96433c5b98b7523a643b472d512b9aca2e646518fa31a863ae429890d2a36730145ba5151932243828e9cc81090a43246a44fb195163fd27e0cb25163e037c0fa8d1c9c5f2c9458f81f51cd638bc68e4cff85c63ba25b3ccb11a39359653c8d6516ce33fc7e08b8d15e23ec48658d9b1a32474c89189cb1732454488d91631f7e04ec681904d2366346a8a8cfc11f6218b467f915115ca3a9a826c62d188a19bc6618ca91d4945467e08d1517322bc483b8b671f463c5c5e58a15144229bc5438cff23a62f045908b33163e2cbc00981bb1a9a3d8c65d8cc3188a31246988ea1149e299c7348c7f22a2239c8058f5096cf33fc7e091d31f622b943168e1b19523a9a67fc4a11f6131f66238e1b1b6236a28a1cf8d1d2143563ed8faaa0bb2a2c82e4fc19aca3f0486a903d1a2a455c8a185c521993f7e68f8da8a287432c6cd8d1921aa40f468a911b027635945c68fc118ee3ec48918b9910de418c6e490fd228635947e0886f20c631dc7d8866f1fbe002c6f38c7c9fbf35947e090d5207a34548658d9b23a63ec46228c770cde4384433886f20c6372468c911b1c6637c46e58c8f098a44047ef809519fd450e8d98d1a99ff379c75251b394ce11c47184dc9861a1ee46e48419196e31f604a8ea4a1ab3f042e28fb115c63f0463b91d32196366c68c8d651732328c59a8b23163e43547d88ae31f8231dc8e98d6518fa34548ab90cd22fe21bc83191b30016379c04a8ea698fb04ec1098fb115c63f0463b8d651732328c5e08b21163e3e8c6a191530e4e31f478b8cff0016379c69f8ba30cde34c48a18c7f1cd2321c5338e3099ff35948a982131f62474c5e08cff18fe450c6988c4516ce38ca67fcfb11aca454c09d8ae317822b0467f866f209a34c286ac4e31ada446c69c8d15219a3e8c6a1917f1eda3c5c43790d520c638cc0058d850ef63da424e912aa26f2bdc516913698fb2b8c8e98c1d188e0c347b68ba322fe433c4f281bb1ff632ec7c08c7c9edb38d41868cca9f833ec48658d9b1a3235945cc8ca317823f042719019223634547d1903d1a862b8c7b6917709423ec28bbd1771e2e2a1c7a6800b0d8a379c6588ba30cde34c453391a922860fec7aa91192162023c7308e4d156e45828d4cc7f2352283288cc3fb11ce42c47a780e69e9b3ec457191d32196366c68c8bc11e9a374404091b316ce34c453380a1228644647184b67963a311433791b59be2372c71251199f22173a8bbcc851f622b8c8e98ac1183a311c54391772196366c60e8fb115c62bdc68c911b09c635945e091190222002c3628de71ed23fec5d18c810fb634c45339181124e325458c837f182a46d42995177861a33fc5d1864d13ca06ec7fd8cbb1f0238d463ecdcb16be393a8dacf931dfd46a657b8c7f01de46a27a6d1d31892433c7195119a3a6311c27190cb1b36346471a8dcb191e433c6b88dd10c1a44644a986190c523d347a78cfb9bda2f1e5588cee9edb3ec48658d9b1a323f0488d8d15207a2b8c5188af71732328c6a18fa3166a35b469c84e323a635945e090cd22fe3db417c8fb09edb3db48e98b351a7243348bf8fb115c6307471a86c50ef63fea7b6cf1721aa38cc0058de7174619bc698877b1eda463c63f84890752450c6e88b1911ce02847a68d8ea33f28348cf8db6a1ab474c8bf8af71aca2f046228c491a62))) (q (q (ReplayFast.packedGroup 6 0x45147218c3f18fe11d47d78d99210233e426d84191cdd48de37c8ae71c163af464f8ce920ce36745e68a13171235a4701905b1dba2f0c4938c21246a37fc3cd859b218548d65328a1a9efb368c5518c9694ab344c1ae52339c163af464f8ce91f42328c8338b891ad232e46d98b9718a22b9c9198ae702761be47058ebd193e33a48338d9d179a284c5ec8b891ad2380c6018ef920b63b7452a8bc314363f1c4938c211bfe31947f4879b1efa0f6a919cf4d184a171c25a8f0d0da6130c3e28c791f5e1c5461f8fb4a4631ae469c522f988a33aa70bd1b91c2d48b63c0870b20e148ae1868cf522cd48a656b8e72a44f3d640475225845a0a948475223888a0f548475221801635747574f6f9942342c6798cf521b633c44ee8c2b1c023dba90fcbe71e3948763c0870b211d47866798cf51e5e36ac8f0521b81ca01dc83852199f3e24b466f521796963c3290acc072427397c48c8eaaa423311c6798cf521b627745d48e011cfe30ac7b7520f96aa2d446d1920d9c1a360c5ab8d3b14f234626b7ca9f1ade3502905c7eb1cf948266988c4b0b8e3ebc86e8d5f206e1fac81d52079a9e3a12902cae70ef6470a901c5c71f5d48062578e1b1b6234228e1cc1d23863f9a8ffc6570762348c8fe8d2f15fe2c046ce90671f3a34a42ca5067a0ce27e467351fda02e34546bc8d290b293e7665191f9144628746bc8d2f1a2a2bf46a14d4b9aae352a6b7c4e3153a2a646b78b4d1f3947e68fc8d2f145235e48fdcd15203547e657b8d1720ed47de57282f923e61b2c7534e41a3ea429457d8af91c8147d657a8af31c83419c5c44c798b8e3ea26d7c4b51b5e35d481c4d55a37235228f8cc4515f62be40b390671be22e2400585c71abe3ea274ccf5b00d539de75e8e0b1cee3af47058c7f1d323e6c8f881d10d8a3edc1ee84c51aa939de74989db1f36131c74cc1e50ac63a6280dd01b19453a6657c91f31d320ee448b87191cf239dc2968c78a3df0fa46f889dd1c02002c7b883510d8a41046858ebd1c1638347608d8323e63e6c8f88e9318c2276c67991ef1c822d2c262843f185a3ffa8f9c1e50ac63cf28f8cc7f19623c1c75e8e0b07623e6c6a787fd1a9214b469051ef87d20e541968f3d1b1a11f478951ed95ce37c44ee8e010d8a41046858a9f163a383475f8ec11b061dec4538ffb187230ac8bb8f991a8247b463f84c71d263e6c63089db1c8233ca8f6cae7153a2a643bd8dc7231e0f746ab51eba25634bc6718ca0a3d327746f84cab95ca12843378cab1b752fe65fc834f1d553ea66228fa8a29b26d48a651e795ca12842cd87a91d4e3b0e6568e6e992f35b427183a51a72325c7618b4f16a62a6c6ab4d7389c635ca7d4cfa9204d47967d78fa985b63ea28cecba31bb246744f251e3894231143378dd8a3c32e3c5c080a71fc5477e5e1908b8752422a8eec229188a2e928ecc5c7184a2b94250859b1b76279400981bb198e333c67b8c2f22ee47628edca7f1f9147660bc8027166d3fc67a488e71cbd35166018a7d1f91475e5fc85071d5546e65738c21124e3fea8a3c8550a0e42fe5ff90bf1f8544f673687a9174d2e7e6308eaaa097412c751515d95ca0be45d1516795ca4624825cde7188e46860058df0977f32540118dd0a31312845d151c7a38e002a73ac54115ae39b261dcd6922c3458478a51cb9a122b5c7374cb9943a35a48d449fb821e093c4fd4f6f8cd63902678cc47049219ac6f88db119c92f765738c1d188e2c7461285c71eaa1b4c6638d5f22ee3fec4ee83d11b963b5a7fecbdd1ff93a26087824f1e71413e82790249bdf328c8b0d04f1f41446645d85c717153d5645d8b8aa353338c6d94f4d99b22e728bbcb4716823c32876c991204d2eae4d58eb6a39b05d46b84e41865a2e02657cf57094536b645d8dac9a9735046a5517f82763b747e48c6f190e39c286ec8bb095e171c86e8d089d073a0416f8e82a2e335b41448a911b0e30445ba514d859a3ce24ffca8f15263be28cdc175193146b63168ae505f23a9c65b849d235a466c73d50259f422e5a67ecc4b19f928667e186d71f89448e3838c4b174945565f88bfd199e34c2833d06719cd387e3838e1f177a3a8a6c9cd691c0637fc6518cd91a163e826ffd0671bfd44ae6719040a08f35a466c502da05a272c5148a23208d38be60f8e2ea3a70f447fd50cb9aca432c6cd91d318c644ac68a8a791a32446c37c8d9315ee28c4573915523a644ac68a8a791b0235e42ca81e71d7a34f45dd83b1166a34e48658d9b1a32446c37c8c631aca448c50c8d151b02359442a8a3d01ca428c81290d094333e7c75c90d3117e167c50790d12146464c3bd9025143229b40b68e3f140e27fc4538207231a3dfc8a65155a2aa455c89b917121a622fc2cf8a0f219a44143bd917f14da05b471f8caf232a0994453918d1d6246041d48b73163222347bf8e4120c5364e6b291231732364c6b291231396287429891cc9b273e7c75c8cdf198318548695025966a345453c8d3923261dec6bc859503ce3af469e8bbb0762432c6cd8d192236084c63188a7231a31fc1d484891a922dd45e78c071d25474e6b291231732328c8e990fb21a640948e990fb21a635948918b99194633048e990fb21a6283c8658d9b1b2643ec8698d65088a44145cc915315ce1dec8bf8d151f463c5c6238c1d1ff6) (ReplayFast.packedGroup 6 0x11147965243993e33a485f9067171236746b48b9514aa37dc9218e9ca3632b9c60e89272362335a74eca691812284c5ec89f11d3a30245098bd913e21a344d49007150e384a74ece491d2e275c29a923b248e3f0c5f18a4d949a3b82923ca49235148ee09882f5200e297a52ad04f029a44ac6978a552476284c5ea8bc90bfe491433d89a9026e3b7c827814d18e230748958c6313e627c45ee8cf11e9a34045328bf71f92491c0e388d9182e0b3c74e5247947e3cb291dcae724754916509800f17aa3c72921c4451b66336468552418da6485c76d523f8f72481291ec4451f8548ee5e18d67238529566238ae7001e2f0c6b3814d238542fe6b48deea2c327c46b4916113fe37fc6b490bf19b2342a77cca1317b227c41548a1b0dd6402c7a850bf9ad23c9464f8ce913fe419c5c4912b172a36cc8128f4d0a62171c85f8c2515ce31446978bcd142626a402b8f1d1f0e31bc00791d71786340425a8927184230fc7d786d31e0e32c48bb8f131706353a85fca6d14893b6e3698cc722ee3b6a522c5c70a622f346b48a1317b2439c74b8a1b0a6a316c5248a451dc22f2485f85cf1bee475c7558c791a022f7c1ae82491ea2344c919ca51046d353e7438e8f0b66353a792d1a919b729946018bcd142614c466d853114ca300c5e689ef0d1a1bac02b8f251e923e1c9198fc699b73a5c91a8a451792173c7555233a3ae3eea4ffcd691bdd2a3e1548f1ca0a312bc02c83e91896448c2e38ccf162a0d746898f3d16d616aa860c6f9142a3ba44108e48a46337ec69e8d2f1c163af46748c9f246243046b48e0319b2342c7d08ca320ce36745c48bd91426325c8288af1095e40945378bd1151e37fc572870708b6448c02c8ea3173a412c3658df71a263cf45318bfd16d627fc03f8b9314a22a347794a8f9bf634f46978e0b1d7a342c5789025193e2e245478d9ca0a337ec69e8d2f1c163af464f8ce91ad233646858fa11946419c5c48e03246232e45cb8ae720a23d349198dfb1a7a34bc7058ebd218235a48288f4d19b2342c7d08cb9172e36cc64b89850df2327c6748ca320ce36745098b892462171c5ee8cdb1bee0d742228a691a2642046cc824f104624d4635868f1f862fd46805233a24637fa840c10108ea3912828cdfb1a7a34bc7058ebd218235a466c8d0b1f4232e45cb8ae72462307464b8289193e33a465190671b3a284c5ec8b891c06414466c8d0b1b66325c37c8dfb1a7a34bc7058ebd193e33a47d08ca320ce36745098a6502da28fa828cdff0e0e39746fb8c0914c61e6c8618c81124e2f0c0078bd515222e4c5468c1520a23bcc805819e9cbb30747be8d8a9ae731046b94d8b988e372a7becae700161b146f38ffb0b422e8a860cc97246237ec69e8d2f1c163af46748c9f1ad2380c66c8d0b1f42328c8338d9d171243045789025151e37fc5728f7d1bf634f46978e0b1d7a35a466c870715ca0fa475181bb1976386c6fb8e1f1a162bc48128bd114de2f6464b8d8b13fe298c72e9081183e416c5e1508198fe27943838ae517a229bc5098bd9192e0a248148c2f186230d4627908114260aa476e50819de629447868673008a2d2c6879101178630443a4800f1b0d3df68918b9ca18337ec69e8d2f1c163af46b48cd91a163e8465c8b9715ce48c460e8c511b66327c6748ca320ce36745098bd91712380c64b86f921822b9c60e8dfb1a7a34bc7058ebd193e33a48338b891b3a325c7be8ae7183a284c64b86f91bf634f46978a6520b628fc5e18c770202249c6b39081029a0a547378e8d08313df66ff87070f36430c493905b178543067a68c250b8e2f7466d8df70da6331c60491771e262d2c1e88ed1218229446ff8a691de614d451f4a8f97a2284c6fd8d3d1a5e382c75e905b1dba1e146b38ee9029a0f549008df69d9b3a5c5248fc29cbb34641d24d8b9ad22fdc5fe8d011bee16f46c5523795a233928e1c927238535ce3358ce4992f325c54b8d72a46337ec69e8d2f1c163af46748c9f24622d4c6b48e0319b2342c7d08ca31e2a419c6ce8b8914262f3469c8d6d246e2bc41f49025247237fc572859b094236ec36581bb1bce344c65d8e5d00b20fa44968df7175a2d945b191451d99397677487851db9451656a8934a46f084c7058ebd193e33a47d08ca320ce36745e68b891ad2380c65c8db3172e2b9c91b8f4d0b8e12d48a28dff0f3612846dd8cab13ca004c5f88c45187e35346fb8d011b5e21542838c7f1cb948c66fd8d3d1a5e382c75e8ce9193e35a47018cd91a163e846518f1520ce36745c49231151e2bc48128f7d2472443c6ff4a8f9bf634f46978e0b1d7a327c6748d6919b2342c7d08ca320ce2e246ce8e03197236cc5cb8f7d130a48dc7a685c7228a37fc3cd8cab188a30fc6fb8d0110aa076c535917aa46337ec69e8d2f1c163af464f8ce91ad233646858fa11946419c6ce8bcd17b22e241d29231168e2d0c5a08d19151e2a4c54b8c9724662bc41f4902514de3be45ff8c031bee2e7463c85c714aa0f6a887c3e90b3612845728dbb037632ec4f286cb1c163af46b48cd91a162bc48128bcd1426416c76e8bc318de1e14887892d1bee2c746618c31186630d48bb8d0f0c223d02687c9e519621b2c7998e8f1a1e3a1a91ccbcd1426185476e87851dd1451625a82130df22f3450985311dba475c63789d71a02)) (q (ReplayFast.packedGroup 6 0x4a1678a8707183a430a940d16124d23af470589f10cae0ec46918d290b2a3e7493d8d2f164e2ca494090e522c227c49348ebd1c16195c1d88d231a5216547ce927b1a5e328453c8d790f362b9494087071d4606ec65d8013198e2bdc5cb8d151a862d5c7068ebf1f3235045a891eb241e4a1468a922522a94a166e98e3525071e6c57287071d4606ec7c080131a9a2ea465b8b5716a2128472792578c9a29ec6848ed315ae174c7365281a2c227c49348ebd1c16195c1d88d231a5216547ce927b1a5e32846bc879b15ee2e5c68a8d4316a22ca45938ae520d64a047058d2f0cae0ec46918d2914f247ac072859516ae382c7068ebf1f3235045a892570b362b940728bcd1942342c8e38cf324ea475a92bcdd317fe29ac92b5281a41e0be475381bb196e3e0424e8e791d6231fc47d8d5b179a47746988c0324ea3772872c7070f72032473c91ab24b545568aa925714c634c46258ccea4af495c8728d56a4ff352c3cd8ae50b3636ec36589e524fb2ffc5e692751d5631848a68a7b207149ee32b83b11a4647d481b8d2f15fe2c0493cd067171149de6dd9249802632dc6638cf702f24922925cc7f1376492c3d48f9aa4eb2f3450985cf06d62f226a5ca9f153a2a6475f8b31169e352a530ca1314c20dac939c4711be949a68b08c9f19d242fc8338b8924d21c1c5728d69172a413c60e879b21863a8c1e886cb0026344c7988ba91ae649bc7da8f4124e32d1c5a1807ea4df344c6238ce515aa3d04932cb4716860f6a934cc3b22c2327c67490bf20ce2e246b48b9524d22b948ee8f4d14ce4992934cdf722c2327c67490bf20ce2e246b4879b209e31445728b9524d23d341149263174a3a8c61986cb21860f447a0526d8f362b9461282290b8e08dc2618d131e1a1b2c4608dbaa4d72ffc5318fc6a4d3298c9325267970a3fea932d04f22563364685913d1b65498e5a18b47184a171c8bb84c307b5495e6048a1317b227c492b50e59812284c5ec89f11a6618341998f4b247618a429a90e4a4af2a3429e9256a4c3284c5ec89f11b2e2a8477d8edf201a0aa452f5257a4763f32928d0831b053dbe199853d1aad424660e92530ef642427b3cc451ecd497e3cd8dbaa4bb2cc45da525b8f363a9292cc16f187e479289ec59b18062b8c5e68d2f094246244f28013237235345e19245026e1ccc7e48ddd190e31fc3fe913ca38f1e6c8e390daa2c3458492c91611442195c1d88d231a52165492d8ebd1c163e746ff925d14463af47058d2f16ae2c0457f8a1d0cae0ec46918d290b2a3e748338b891af234545958b29164e47ac6d98bd1142a28c40a6925f24461c2c6e9920f188e3dbc3dc88a724a2495c2bf849d026e34fc6e78d1f14da34c49298bf715ae3f246438e6ca4bf29b4850525d8b2a35e47ce8d15144237fc518906b0c2a29b4850525b9972458292cccb91d7a47fc7055257a48a495c6a48fdf9fbe11a292bd2451e3a352463788971a3949367c78056a3d3043c7145253829a1ee46844ddb95aa2b4411b50a197a228548508e4913523c743c28f1ea1432f4450a81c713ae42828b0d1611d7a382c8ff91611d7a382c8f586570762348c4f88d290b2a3e746ff8ddb206e3b048fa92531a4640dc57385951af241045148d151a863c5460e8c5114ee29c451a814d24aa34c461285c717161b4c76d83d11ff5376e8b08ebd1c16195c1d88d231a5216546978af7172e35e468a8d431bb63af47058d2f1602195c1d88d231a5216547ce8aff20ce2e244f88dff23d216546bc8ca116562c9c32b83b1135249349228d310b8e3d543698cb11b4d47a6509816d14da28fa6edcebd1c1634bc57b8b970b2a35e468a8d4316023e7457f90671712328468589f11bfe284c5ec91eb20d614c466d8d311bb62f3450989a906d63c726edcddb1ba62f345098c4518f2331c8f48cf523ae173c1b58bc8a3871bac5438f50a4ab05345738c1d1426382c7068a651a8a0dac92a814d15ce382c7068c47247e360c46c8e17238549566e9925518ee236408085351b0635f43dc877b021e3fec1768e6d190e37d292aca6506d6382c7068a131c92385c25c8d491b0646c461a923e9c2f284c5ea8f8f132e2a2c25e4d4594ca284c5ec89f10d1a1bac4d4900706d63c745f38a8b1ea13ca661a8e86a387352444b91c2a4a7195c1d88d231a5216546bc8ec1208229c45148a75146a2b9c5e689f11d7a382c32b83b11a4634a42ca8f9d23ea31448f58e0d24a63ca45e68a131c1638345328fd5117e360c1b588a714ca300c5e68bd913e23c747c78bc9026e3fcc6a285ff1f923bdc6438be91d6a352414a83a91c2d3ca66988f29184a2f3463c86d306ba45dc7a08a6d1faa22fc92a8d829e53374c2cf8a691fab284c4f78e971c9204044eb8fd51e523b7a92acc45169e13146e7800b1c65494e5e68a1313520dac78e5251914e1ee473c524f8f7239e26d3cebd1b4e35226edc531181229a451f8e970a6a292491d8ddaa2c3327c67490bf20ce36744f88dff24864582926ca6514262f644f886eb13520dac78e8be720162a2c7a8524b883239b46ba9249804e3b4a74ec8d91c89373e6af8dcf19d6009c7bc4f679be2002c4ee8d5f1b9e33ac0138f66a487327c67490bf20ce36746b4904f172a44ac6978a13248630d46238df723622f0c0078bd51dbe44ac4f989f11d3a) (q (ReplayFast.packedGroup 6 0x2e742e38cf724ca05e40138b36a2672ff45e88a1313de259c92b91331f0a3e1c7078eab242649ac4928fd0a507276c74951e797a2284c92b80771f0e3e3c72f921318de31fc8f38ba6a4a3383c7e45133a2663f0a92ed25d24a12ef60649253177a496a80fc167203d495e03b89671de12e2e92e8d3b1b0548a691a8d6915e2409466c8d0aa3bf003c8ef50e5981e3fe26c9d23513fe35a457d8af920ce2e246c9923121ca33649148da714ca29a45c58b9ca45348d46b490e519b2342c6c98af1245229b48504da79ad2428438583d51bee386c4ee8ba906a212bc1f4912b1a4e0534929914d1f2e360a928ca7924a12e2e6d68df6a1cb48d46b48af1204a33646854b2d99c63e826d7cd3f1b5d472e5e68edca49712bc08f87f3029a1ee4929810f0fd6347c69f849d1cde0c4473c52299f42409430a8f14a46b48d485fd1ff1c163af464f8ce91b3a42fc833527b95163bca792cc871c6d32a661e8ca9174548d691a89f11e4a195c1d88d231a5216547ce927b245237fc383924b23d635a48e58ca11af21e6c5728ea3037632ec0098d4d1752279465886cb197a32dc8918d311a2a342c5ab8b51165a2cac5948b2715ee3af441a84a121ca2e2c6d39257250635f471a8dd314c62ff48e99225241a4404543886f01e646128e9c98522b63f0c9408f351a2631ac0ed8cf30cd60cb48a68d051269472e57289f11f3a49ec3838ebd0512195c1d88d231a5e29d45389037183a1e6c75190c3002616841888927175235346a4800f1c4231fc8e55229a496195c1d88d231a52165479291eb1ad248d491489f11f3a49ec8e988bb16562c9c625905b1fbd2e2e087824f09b63aba8e9c8bb184a195c1d88d231a5e40dc6288c1d15ce171c8e98b8aa45327c47ce927b0276195c1d892291d7a0ec4691903720b646c46a452299a5e2c9c5958ca11af234c4532905b1d7a35240a68295112e369c7ef887b08d22fc469f8d1f1f9234246439228a36346e40b0814d236230d46d4523593e23c9432b83b11a4634a42ca8f9d24f647ac6b4924b246a2b94690822924c62d5c3cd85c724923a8a931c9f11f3a49ec690822915ca195c1d88d231a5e40dc628879b0b8e12848c49263233a1b2c1e88f409a432b944f88f9d24f6284c1098657076234845728ebd1a4640dc2cd918920b635544f24d219a5e2bdc5938b2b165a2d5c6508d791a2a34c4835879b18062f3482d8edd18de166c25091890d9627946628cb10f6634845a48c7f20723a4c630914ca4ef128493b523593e216547ce927b23d6284c10986f90cae0ec46ff920f1a5e2bdc6508d0b1af234548358bcd24723b749408a1b0a6248d48eb8a691a6233cc6e984b52041483e69190351a832f34509836b1db94a065cb8d171a853f7e75e8d491fbe369a8b0d0a1211d49be2348d1f1cf929565388a7518fe225c7108d48949b15b462c8e849e4b382c75e8cb91ad2327c67489ff20ce2e248278b951e4a30ec60e8a4d15c61c1c3cd8ea321861b2c0098de707a2344c7988ba91ae6295460e926e94ab3ed49388ed6949b382c75e8cb91ad2413c7928c3b183a314464f8ce913fe419c5c48b9513e2492c6ff8ae7149a382c75e8b95188e2952526cdf7149a3d3461285c71eaa474e36991d31db529365098a69130a1be452684451b6633646854a4d97fa3a5c9238fc29e4b382c75e8cb91ad2327c67489ff20ce2e2482789f124963c946ff8ae30b3612843cd8dbb13ca46e482d8bc2a4d32ffc5e6821314c641fc63f917e9e4b2f347058ebd193e33a465c89ff20ce2e246b4904f14261be47bf8bc31dba3c944eb91b91e9a1b4c63c8df70b3e29a4724524ba496195c1d88d2313e234a42ca9269149a29e48b08ae5250249a450e8db31a16288c6938ebf0cae0ec46918d290b2a2f445098cb91af2336475e8e0b224634bc6988b2716522d445ab8f991a82483c5118e0b1a5e2ca459390e50e0e2b943cd8ea3037632ec71a8a231c164a0c697520f9ba6483c6bc8d15143a36cc5188967244a3dbc899910aa41f43949074a4d99723af47058f9d24f5492e8ff8e0b1d7a327c67490bf14c3419c6ce510b98ce2ff48855281a4d2288c32b83b11a4634a42ca8a31143a36cc5e88a6f22c24a046978d79164e2ca45968b511a2a41ac572879b14c2195c1d88d231a5216546bc879b15ca288c6978b5717a229bc5098bd913e201dc4b38eef1e3e3bac80884550b3612846dd8cb7150e17148588a5f1c9a299c9258d3094c3483c17c8ea7037632dc7c0849d234639e447d8d5b0f360be45728ea713ca33145098bd913e247746988a8714ce29843d98c6f14994a069348e0b1d7a32e2654cca91be1407e11485c7188a407a934c6570762348c694859513e245849348ebd1c1638347ce8ebf23d649ec53c8ae5250228a454c8a9d206e352c6bc8f991a2a35046a1879b1aae0f449428a9d15323af47058e0d1a963afc7cc8d411aae0f445a5879b18a241045728a1317b22f3493f82f91d4e27940098cb723723fec6638d49186630e45c2800f199e3c347f78d3114a213146e98f8f1812298c5438ef6a4ff2a7454c8ebd1c1638346a58ebf1f3235046ab8ec11b0649fc3cd904115ca3af48ee8d3107a22b942cd9189218606ec6198c21197638cc6a48c8f0b5e49146b7892f150e299c2e29184a4ff374c0a884a124fd) (ReplayFast.packedGroup 6 0x2dac49a8c6520fa04dc9228d669c0736748338d691356380c75d8a1f17223ada89ece0b1d7a2f0c6fb8a69217e2bc489e9025208e342a5e1d2291c163af44ff8c9f19d2419c5c490bf07d227c45e192291c163af44ff8d69217e327c6749067171248c456c8da71d7a327c674906717120fa430a90a114ca48d47a64da7965a36b47a68a651b4d2b667058ebd217e2bc481290471a152f0e6ff8ae5228a166c751514580b20fa436581bb1a2632ec5d68b6516c6451479e513d87aa42827a6ccd917392cb65968f1498772b8c8914df3a1b630f46f951a983b646a26b9cba91ae529165718707218542fe85f92291c163af465c8d69209e27fc4f88a451bfe2d4c61d8f4d1c162b8c75e8c9f19d227fc8338b890f3608a42e39276a3bb2b8c8ee4acd89a61e6c5718c21124e46e486184c30d8a2b3449a8b631f6d30ee9148e0b1d7a42fc4ff89f1148a37fc6b48c9f19d2419c5c4879b1972413c5718b530b3612846dd89e5002632dc6a68c3b2452382c75e90bf13fe27c45228dff1ad2327c6749067171232e4827912b16aa300c89e859b0f362b8c2508dbb037632ec0098d4d0d96344c4f284d31b9646e47db8c3317862d8c7fd9245126a0c4409b8c6515b23c947ed513d9bee298c66c8d0b227a36ca61dcc3b183a39747fd91b11bee0c445e18a6317fa491409b8fc9190e38dc1668a7b1da536c66238da91b62362a522ce0b1d7a32e45229243187529167058ebd1ad2291466c8d0a948b36cc85f8bcd1c163af464f8ce9245227fc8338b891ad2284c66d8f4d148a171c29884d318f2311491a835d198e316c568824f1b5627746cc8fb916c2040474a8e431a02015c7c391d6948b37dc6048a691df2493452252358b8e134c63c8c4506ba331c68989dd126a2d8c7dc5229a45248d475e91ff1c1548d691a8af915f648a46ce90671ad237ba914d229246a195c1d88d231a5216546c98ebd1c163e744f88e991bfe2bf46978d7915f62be48338b89208247ac5338d31203e29ac6e95229a46a195c1d88d231a5216546c98ebd1c163e744f88e991bfe2b9457d8af920ce2e241f48afd1a5e35e468a8a71144629d45098a33245248d432b83b11a4634a42ca8d931d7a382c7ce89f11d3237fc57d8af920ce2e241f4859b15ca12846dd80131a9a1b2c4f28afd1a5e35e482091eb1c1a48c492e91d9179a06ec65d86cb1a260fa48208e0b1c1a3afc5098afd02ce407c66192711a6230cc61a8bf118923e6477081bb18de003c6a48d0f0c222d62770cedd1dc235bc7a482cf1f9147666e991d902a2284c9348d4b24f947668ec8d30a4bb2f341f4859b15ca12846dd80131a9a279465886cb1e66195c1d88d231a522bf475e8e0b1a5e47ac7068a1317b227c492e8bcd07d2166c57284a11b7606ec65d80131a9a279465886cb1e66195c1d88d231a52165457e8ebd1c1634bc7068cc317e249d45c5908b23e22a7a92ecdd318122e2c8458d49001e3e3c7708ff315163d42914d0451c3e31fc44b8d49001e48a28f8d05b1a913a6691a86570762348c694859515fa364c75e8e0b1a5e35e47ce904123d627c474c8a6514d234c48f88dd29d3348d457e8d931d7a382c6978e0d2462195c1d88d231a5216547ce90411af22bec57c9067171234548f58e991ba6497469885c707d228cc51191ef208a3d541ae8d5f0fd612bc45d8c4b1812284c5ec89f1229a367c5da8e170d1a401c8e151ef9812284c5ec89f1179a47bc34686eb1352401c5478f50a4bb2a7464c8a231d7a284c51983b11a8a47bc8228f0717aa352470b84af07d229dc5388e0b1c1a492c0a68a9924ba360c64a8b830c22335c7cb914d0721385e46c84b91c913c1e6a28a7714e23af47058e0d14663f5425c8b8b249712bc0a6925324961fac0b08d7d1a7e3c1c6588101211635240078e16a3df2f342cf8fd49d332bec57c90671712195c1d88d231a52165457e8ebd1c1634bc6bc8d1514e2288c53a8a331d322bec57c90671712195c1d88d231a52165457e8ebd1c1634bc6bc90411a8234c44f891f09d334114900ce1b13ba2ea462384af1426053463e920119ca352463f8bd7001e3a626a0cbcd15fa3af47058d2f1c1a28cc6a292751faa22fc5c58c03179a2bf475e8e0b1a5e195c1d88d231a5216546a08a9f914e059c1f490411a162a7c54e8a9915fa47bc6248c3d1cee33ca5c5ca13171640641b58edca4532f5474cce991c41364e91a8af915f635a44ff90671712364c9148f8519b2407c5338b9c9f0b29ac6fb52299b2648d44ff8d6915ca48a466c8d0b1f422bec57c90671712116c89591eb2462166c2508dbb0d96004c0dd8d13198e3e1457d8af920ce2e2422d859b15ca12846dd81bb1976004c6a689e519621b2c7998d1319b22f44537912b1a4e47ac50989f115fa059c8f891c71c36330c9388b9d1a023c545f891e7221e477c84591f717922f0c5d385cf0ffa4a0a887c45b0b362b942508dbb037632ec6618c4917e230c458e89e514262f6457e925d1e26443c5a584e31e1a37445288a870142494477b4f859bee3e1422d859b15ca12846dd80131a9a2ea44f28cb10d96349c5098a3317fa44cc2578e1f1ace494c8a68bb5045a471424d8b86a2673ccc5e88d2714263c5484b91331fa2477c8458f8f17861d247784fd197fa3f4493a8b9f22993f467cb8d829f0b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x419c7838d151af216546948dcd13c2418275fceb31f29430e64a85cd19312ce67538ac9174536de6db8b391cc534865948b2705f239e292dd2550276328457e8af71a2a34c48358c0321d1350653384711f9143a65338fc8a06b01dc847524ba49634f49148d951f2e032481a859b059a0a54874524b89422e346df92291a7a169c7ca8d9524aa084c5ab8b5516a22cac5938b0115fe2bf457b924b0b3648a469e8d9516ae350463790831f2e0b349008e6d083232dc92d524b9e122e2460c8ec50da6144c833887b1a3a31bc48d8b37210648047838d151af2492c2ca91011a5231645268d2318662f5c60f90a71d1643f468d84612436300c9098d2ca497418492a4f0799462bf457b9102a4ab34ec5aa8b511b4629e468c50619506303c830520196aa2d4464385d32202303c5418ff49a8348a46ca8d3d21d20b347cb503596562c9c5808aff183221ec14a8d1ca1d32cac59390e91a392dae624867d1c6537fe6d08dfea4fb328c79e8d0b1f41435e86b90d297172ee469c85a6997332e46b4904e98fb44947058ebd03ce16548ab8d151f46325c1af8d3d1bf643ec6b28bc11a162cd469c8b9916422c7c6228c7713f241dc81e8167209a37c4869800b0c2a357c69f8f171f52264463e825521c239bc58c8cf3190e219c63f899f16ea2e9c6088bfb0e8239524fccc45163a2bc4865866f15c62e8c0dd8cbb1b9638cc7128df09b3731147fd86c51b9534ee1d28d3b166238346cd92291f2e365269dce0d1b3648a469d8d94a2572bf46df8af720d1349e4e58dbf971a36fa706ce0d1c163af4693903fa07e44aa7d3c9f713e626ac4fc8fa6a413327c6748a60a4630b3476a508394f2420a8f5ca21144e40ae815901a9e7b33646948dd29ce739cc4598e6ca3df11f47415281a3761bbc73d524f96522c9c9275071854a08b48385113951a444a8e6c4e3177e37445a691cca1e330548784de99bd208da8fccae505f23a9a5d8cae523113a5e6269100a433215490c4f279a1231fc72d4a9195223c9a8b5cf4b18122a1c8b5512d97ee20447e350c194d2284c5e883d521813be64c286f914d230245098ef9225a3b3653484451d9935165348c0914262f644f88bfd1a8a28fc74b8535149248ec7e150c1a1823b72876cc4721da26446af87eb1b5148a632b83b11a4648a45aa8b53176234bc5118a2d1a5216548fc8d791a2a390494091ef1bfe116c57280591e7a195c1d88d2324522d545d88d2f23fa2f345118d290b2a47e451691ef1bfe2b946bc90411a2a3904940845b23d635a475e8a7114ea38345a992310b363aa485f86cb13ca004c8a28d311e6632c46a68dd314c648246a4908b1716054493e4f3da09212bc3838ea30d9606ec6898f3d16d624d44da8a7b166d3aa657284a11d5147be914928116aa2ec469786570762348c8fe8d290b2a35e48208059145a288c8fc8d151c820fa48f58d691452383491891ef24524a045aa8bb11a5e195c1d88d2323fa34a42ca8d79208228b451191f91a2a39048f58d691d7a29c453a90351a6235049009048a3df374c53491ef209212bc92a8a691d7a284c6a28f071c2e2f546a484af07d229dc538814d112e492c68488cf229a2ed292acd310b8e3d541ae8d131e7a2dac49a4d41a4522d545d88d2f0cae0ec469191fd1a5216546bc9281145a288c8fc8d151c8247ac6b4923114ca350281ad28124522d545d88d2f145a195c1d88d23144634a42ca91f91af234547208b530fde3d9a85fc79b0b8e492475152819762195c1d88d2324522d5469791fd1a5216545148a23250228b48fc8d791a2a39048f58d691d7a284c8208a7114ea42fc3cd9035217e48a45aa8bb11a5e195c1d88d2323fa34a42ca8d79208228b451191f91a2a39043cd8a2925022b8c8f58d6916a649546318b551a5e16546bc8a2d144647e468a8e410f3628a49408ae31d7a29c453a91eb0cae0ec46338d2121862f345098b531c1a3afc7cc8a7114ea0ec45668d49001e2f242ff8e211d6a31fc3fe82b117e63e6c6528d6ea187374c53192091a923084493859b2185495669882290b8e49da81ad0350e0e307472e8c3b148a374c698892714c62ff46a4800f17aa49145e481370bfe4952904cc03179a284c0079245179204dc2ff92559f9229fc75a50bf9762195c1d88d2324522d5469791fd1a5216545148a23250228b48fc8d791a2a39048f58d691d7a37fc85f90350b2a35e48208a1314ee29c4691814d236235240078bd520b62f2476085ff24aa295490450bf976248a432b83b11a462d5469791fd144634a42ca91f9145a37fc51491eb217e48a45aa8bb11a5e195c1d88d2323fa34a42ca8d792082288c8fc8a2d1bfe28a49408d151c8248c4701859509a62b9c5e68c631452288c70683b114ca351460192751faa22fc9078b8b07ba1dec7db86c51ff630cc8f64e039a62134c5a98f66a17f374c53491ee976348a45d88e0b1d7a327c67490bf1466380c9148e0b1d7a27fc6b489f1227a37fc5728bc31bee42fc02c8c9f19d2419c5c483e920a248a47058ebd13fe35a44f8913d1bfe2b945e18df7217e327c674906717120fa45528b5320fa2f346318c09225628cc5788a6319b2342c812909714262f644f88a7924c22a342f09174a0fb3d3411485c724ed414659684af0e0e414470f8ea31e9a1b2c5318d131e7a) (ReplayFast.packedGroup 6 0x34ec53c8d1916aa2d445948b271942430c8808489154e3aca861cb5516a2430a839cd3b1a7a48a453c8a6d191e3afc68c8d9516aa2d445808aff02da229c6508c87110244047cb8c4d0912429c3698cf91e1210646ba50679b7e34ec67d8d151d7e29e468c8b5516a22c0457f8afd15ee419c4538d2924aa2cac5948b2720b637341d4829519ba39e2833c9ab1b3a3c2483386c520e6428c5b5917d2202323c536888102da328692a8835150e14ca90ecafd15ee487267dccfb245234f42d38afd15ee32844538f0715ee2bf472f906b16023e9c57f8ce717123afc5ab87b9249e15fc6d786ee99f705b45368b011e0e3e9c57f8ce71b3a282c92a86f91c91328690e8f949cbf2bf457b85310c2a423a75fcb8d1d6a48a475f8d1b1e0e37fc5368e5f18ee2c047838fa715fe339c6ce8a0b24aa1be469e85a715fa2bdc7248a3f1a862e5c38588a71f29334e6698b6a9cbf2e3469d8b5516a248a453c8d191cbe44046508ebf1a6235e42ca8d291a363c1c75a8dff19f634ec5808f071f4e2bfc6738d9d1416496c5c48d3d14f234646ca8b2b164e3e5c2e9920118de06dc5678dcd16ce0bb2900cb011e0e3e9c57f8ce71b3a282c92a8edd240232cc7425149950a452272fcb8d16023afc68d8f071f4e2bfc6738d9d24aa0dac830520196023c1c7d38aff19ce2e241668d9d1416495457e8af72402472c736814d20d53afe75f836b1cbd3afe67d8d3b15fe2c0469e89ab1e121bbc75a8f9914ca48a453c8d1924aa20d42d38b5516a211c4543816d0a663afc86288a71f2949be6278b2b164e307c9378a4c9cbf495409d84711cbe2f9482c813b1dba2fb45f18ff514b23f2282cca571f91397e7d892549d0b2cac5938bd717aa3a146e6525ba4aa31646e68bd5036e3b72553cd3b1a7a48a453c8d1924aa20d42d38b5516a231dc5418533218a229c7ca50efa4aa20d434d90ee99f734ec53c8d1916aa2d4467d9101154e496c6df8be315fa2bdc6018e5f1a2a35e42ca90590c9a43f282ccd291d6a49545808aff1f4e339c6ff8d9d14163b740db856d1b99397e72f9228a4b734ec5c68b5516a229e468c8cfb220232846988d1b1af21654694925b16023c1c7d38aff19ce36747bf9254a4b715b46e64aa79a762d545a88a791a3233ec8808aa724b63ad482c8f99217e3c1c68a8d790b2a34a492a905b0ada373292dcd3b171a2d545a88a791a3233ec880925519422c0457f8d311a3635e478385951f4e339c6948d9d0ada496a82cd255027629947e450bfa4aa04ec6ff8a651f912a9e69d8b5516a234f49148a791a3233ec88085a7154e12247ca4aa79a7636fc5aa8b5114f2346467d91011d6a49541098afd15ee2a9c85f8d3b16aa2d4453c8d1919f6440492a8b0115fe34546bc85951a52348c540856d0c9a1a046e68d2d20b236fc92a821315fa2bdc91690fd179e484a82ccfa719ce36745059058954f37fc7838d151af216546948d231f3215b432686811b9a43f46968bd52436484a7ccd12b16022bfc4d5903596e2367285fcd3b16aa2d4453c8d1919f6440454090be99f72e3475a912b16022bfc67d8b8d18fe48a492a82891a7a169c57e8af7206a35e42ca8d291f3230146038d1b20d61ee47ca9159112e37327cccb8d18fe40d46bc85951f3234ec63f8a79154e34627cccd1b181e34ec75a8f071bfe282c69e8d291a4631fc9148a791a3249541af82890b4e2d545a88afd15ee3e647ca9159232e492c6e68c951d22394c64c8a810c8e472c696815b20d533ee4d58d9d20ce2dc47838d1b14ca301492a813b059e3f227cccd2924aa0ea492dcf7f1b9940d669d8a791a3232846988aa7980a49541af8b5516a2303c1678e911caa2aac64c8c95154e0dac7fa4e5f96023c1c7d38aff19ce367463f9255042634f42d38afd15ee12243268f9520d62f346018e5f1bba40d285fcb011e0e3e9c57f8ce71b3a284c92a8afd15ee2e94326906a974b2f3476e4eb59a763ad469e922914f2346492a88350b4e32845aa8b51174a42fc6988a671506496c8808f991f2a43142e28532a4b7299c09d8c051f913e6685f8ba51d6a3e64173925aa17f2c0475a8d151e0e3e9c57f8ce7171208a45ab8ae5217d2e9669d8b011d6a34547838fa715fe339c5c48a791a3232845aa8b5115ca220488084711a6208a46268ba4959b192482a4eb59a7634f46bc85951a523ad46e6922914f23e6463f8d191b2a495414485a716aa2d445418c171f2e27848308ff52402440423884891f2a2b3471089aa959b2e345808aff1e122e243699067159a3c1a75acd3d24523e642d38eb51a7629e47cc8c7f1a3249541af883516aa2d448628cfb0ada3e6267dd1010b8a465c64a888119f6326275ac3a91f29430e35390c29c430dac5ea8485182e361a5e4cc4b1f5545665ea800f22b1492e92a8b5516a223948cb90f4a2b3304443091589f332e3469e92291b2a3e5c5418f99249649545808aff0ba62f247cc8d3d245236547cb85d30b3612841668e6d083232dc572918897933c245c486d320ce3c1c68a8d790b2a34a46e68c1713c23fd42388acd9a3631343378faa9d7f34ec69e8a791a32169c5aa8b5116522c9c64790c51d7d44be5aa8b51225d3e6669d8b5516a229e468c9101249649545808aff1f3234ec5aa8b5114f2346488089ab24aa0dac8304f999712)) (q (ReplayFast.packedGroup 6 0x79c75e8ae5239e346c5d98fa322122e4c3538a85181a2d448338a850d4e303477e8c81186a30cc5dd83b1164a2c7c8ca84691d1e44fc6a45109a0ce34ec53c8d1922360d7c5dd83b11aca2ebc8848d1116ea35e464c85cd0b2a2a544b181e7193a3af45728dc51696434464d809f2132352280ecd151a62407469e8a67152e34e453c8d8116aa11c48668d191a5e04ec09b8e0f1f22138c03c88a91ba23e043538a85181a363c74885330f063c8458c8c7f03a2204c6408dd5174e0e746cc4f819a7634646e28c949c633c5c7d18d151a3629e454b8d191a72446c09d8b5499a72a1c3c14a978d7235b409d91cf16ea2a5c54d902e96a33bf451d8cde96ab36048b1847121d134f66b28b9900ee039480d51299aca2e644968855203547ee5cc8d6502a201dc07290a323f5458e5c68b9919462f046988d1b22c644a481e4af7a20a48666df8d6524322e6257ed0fd1f7e340a833cb8d20ce2bf457b903d1a7a432c5908b1f16aa2d446698c771c62321c2e28471219a346c3378e3721c202ec69f8c4d188a3e042bf8d5b234538c66df8afd15ee419c5cc8e3121fa432c6698c771a7a17148668ae5230538c669d8b8d1b7e2bf483390cb15ee40f47188d1b19a631dc69e8d810cae0ec453c8d191aca2e6492a835f172a3af45aa8b5116522c9c90d90cd249e4414622866f21c2219c88090c31b1e43ca927cdbf20ce35945cc8afd15ee4862718cdbf20ce2e6492a813b15fa2bdc7188cd318ee34f48338afd21961714866830d249e35ac6f54e31a1fa299c718505d93c24172669cd3b171a38348338b331a7a334c5da8afd15ee40f475a8d1b1a2a29e468c8d8124aa20d451a8a67150e11c48b9853299a734ec5c68afd15ee419c81e8eb51a3634f453c8d191b02432c92a883516aa2d445948b2719a634ec5c68afd15ee419c81e8eb51a36298c53c8d1924aa20d45438471225e14ca669d10514ce2a1c23882f90a66323c8618eb119a6440275acd3b1a7a419c53c8d191b022bf48659255106a2d545a88eb5150e3a5c6df8d3d20ce3ad457e90cb184a2bdc6b28d811732486c83890fd220a378c62587db163a2b943698d5f19fa376400588c11e5e37c274bd0cd05f23a5c57e906721962b948f14e97a20a44bc5358533190e19bc87088811d2d3cbe4708f0c9d6b3ad469e90671b022d545a88c4d188a4414797908d1b7e2bf483390cb1a7a2e646b28af720e2433417c8ae51bce19bc5d1508d85ca356a797cdbf15fa419c8658d3d1732359457b9071219a0be457291a30afe379c3378ba29d6b3ad48338d3d1e5e433457e8af7207a345412a8bb3211a34ec57e906721962b9469e8d810cae0ec453c8d1924aa0d7c5ca8ebd16aa2d44643842d1746379c2bf8d21234631fc47d8c8f22022fec74883a918223522846d0cb15ca19bc57e9067211a432a797cdbf1a7a419c75a8afd21962bdc6b28d8117322b045aa8b511652321490d907121fa441462587db15ca09545d186cb002606ec7978d351752331c65d8f811f5638d472786610b0e44746844eb595fa419c25090caa0cf2bdc83385951af2345457e92551d6a3c1c6ff8b011f4e2bfc6738d9d1a1a3e646e9922314d2282c37c8e4922c22f8c4eb8edca2c33ad483385951af234547838dff1a1a3e646e98a6915fa2bdc9118b011f4e2bfc6738d9d141649544c286f91d9a458275fca6914161be48e589d71c913e667cc8c771d7e311458090670b2a35e468a8f071f4e2bfc6738b891d6a37fc69e92290b4e2bf457b8ca11cbe48748358f95117633ec0058d5f0b8e3eba650cf991602419c2ca8d791a2a3c1c7d38aff19ce367475a8dff18ee282c92a86f914da39227ccceb520ce16546bc8d151e0e37fc5808fa715fe339c6ce8a0b24aa2bf457b8f9920d60dac8e54f999d7e2c0483385951af234547838fa715fe339c5c488bb1d6a37fc69e92290b4e3e6483385951af234547838eb502da37fa7cccf99243a3e545368cfb001632ec6af88a31792468c6438c8f19413e6683385951af22c0468a8f071f4e2bfc6738d9d1d6a37fc50592550df229b47244cfb9a763ad483385951af234547838dff14da3afc53c8d1916aa2d445b5917d2202323c4408ca0a0cf34ec6df8b5516a234f49148a791a32419c8808d2924aa3ad467d8f9920b637346ff8d230426169c57e8af722560ea444b85b31f2a43f4696921b179a4852895cdbf1d7e2c048958aff1d6a33ec7cc89f31c322e24694925520b637345098dff16562c9c57e8af724de3ad467d836b1f3149be76e8bcd21fa312c9378ebf16ae373a937c87b052a3472833cdbf1a52495475a8cfb1f32416c6e68a13160244ac57f89f31c322e246ff8ebf15fa2bdc83388670ada12d46268b2b164e307c9378a4d15aa3eb443d5067a1fa2f341b58edc9f5b357c7d64cfb9a5233ec8338a6d1a2a34ec69e922914f2169c7ca8b5116aa34648628ebf20e634ec6df8a7916a22d5468c90c521de49545408a0f1102440434d8ebf1d6a1be451a8b5716022bfc57e8af7196a392471f8f9f245a22fc3858a0717363e9c673864d1dce2e246ce8f8f1b9e496c43d8e84a0e749544c28bf1188a428c25c8fcca0cf29b483392550df22c0457f90731eca26ac505816d1c9141ce69d820b14f241cc68c8b5516a22ca4593816d114e3acc24491011102) (ReplayFast.packedGroup 6 0x434c5328fc8a30f44248658bc11a162cd46fd8c971a7204ec8c39125230e2cd469c910914f234448cc90d115fa43e468d5125a1f6458c892913921a6382c68a8a651d7a35ec66081e7220a16547e48c0517ee33cc53c85bd188e2dd487f864d1cff39fc4ee8fb2952f432c5788d65158e33345608a96a1f3325c41a90f8a33329e48c38c97106a2cd469c91091782466464791931ec6435c54390b31e8d46668848bc12332461c64b8bbb07623dcc6bc859503ce3af459783a920ba3522597cb2f221246328cccd311a3635ec8cc90a29e8f05b4299518da1962cd4453918d1e8e10fc2bf91ef1dad2cbe53c8f730f722cd469c8d11230e325c09d910921962cbc3dc88a71992361461e90a3188e3702597cc99152a2cbc64e4e7f988239fa7b9cb351a7229e46888c970df23dd45cc9109219637bc5dd83b11a2a3e8c6bd8cc11d721ee48698a65114e441c6e981e71d7a2cbc64e8a95193211f4741857f0dde34fc6ae8f73196247248d38d7d02da352482d8e3f11122e2a597c8a716422ccc58f8b2f169610fc73d857f0dde34fc7b991bb1d4239a2664cb35093a3a0473d847d087e3b62883caf1220d3d8e53c8b351a7244248c98e2d1af63d8c68d4a9780ee22fc54b4f5fa1962bc46b28ac7199a2b0425c822d152d461e59a8d3922122f042388d311a36458c53c8d7915fa35ec8688e2d232646668848d1b15fa458c8688cc121962bc4883d199220d3dd688490cb15e235945638ccd1582283c51c8a979c722dc2660d0cb15e235945cc8fa320ee3ae46608f169af7432c5788d6517323e8c83b8eb907aa434a883c49d188e2cd445387b91af6441a73fce01175239fa57ed0cb15e235945cc8fa320ee3ae457e4e7f8fb239fa5a8d0cb15e235945cc8d031a4e2bf638590d2a20f47bc76c4e7f9cfe30ac8838b80a2131284884512997323e8c8948f169e333e7c66f4f639b0229e459a8d391a2242545358c97106a2ff42388cd317262a1429981c718263bf2669ca6b192e261484a8fc5106a326455c8cd2941328245028ef29baf2b1c56281bb17463a94571862d1d952e865d18ea515c62e82884d10916422ccc58f8b2f15ca46246eb80131a9a3d8c71b848f1d412e86316903ca2130c348844bb59aca38c45cc50f994ce1714543916d0a652e2e69e91b3040d441e6328fd89773419c53c8bb916f22cc48838b8aa16f419c5dc8b8b216e43e46b65071a0ce2e2a6dfcdbf20e1486e6df921aa483419c9204edba0ce3b6a834cdbf20d138365da8e0ca35b419c8d64b8d971a2e825bbd06714520a945bb4b19a0ce2c6287ecdbf21f94066833865716ee42d47ca4d3ba03234ea693cd271e312c0e8338b029d8f419c7634f3ba0ce3cea7cfcdbf1f3d346e5c68d1a9d93419c7644b59a0ce2d6276bd0671dad3b668338ed89e83419c7a04f13a0ce3c4a765d0671d9538e66938e389e17419c78550cfa0ce2ee2681cd271a05346668c8d3a9a5f419c6974bbba0ce2eea8d9cb99143e289480d4d3d97322884513901a987b2ff45318fc89c6308b4152901aa39f30148e751099a7636fc6938b99221238c461e91631a7a345453c8d1922ae446c09d91b316aa433c6018afc9a7b34ec61e916322122e6459a8fa31e2e300c69e8b51152e29e487f4b519a7229e45aa90cd1a3204ec7e94e319a76419c5cc8e311c662d4453c813b1976228c0058f751a7e3dc47b48de70d8a461c7af8a671992419c5cc8c03205a40748338dbf1732300c78b8fa31a2a2f945338bbb07622cd46c08d391af216540f38ebd238204ec5908b33163e12247348e811cf6321c7ec8c65233e2c4423e8b0f023e3a9c6828b150b55467e6df8b990ef643f28e0d0d115ca3a9c31690fd2302327454290552372470280ecd2f1c163af40f38595203933262388fc89ebf2e341098cbb114627746928f5f1c02002c5e08b99158234c468d91631f463c5c6bc8d3d0b2a43440f384891d7a3a04664919f08fa2dbc5b481ed147a30b47f18e9a947b419c7058d6509123a045dd83b11732328c8cf847d03da31646a18f9b1a9228f43fe8bcf1d253326833800b1ed21b1459a8b23163e33247895187a0ce2e3409d82131bce2eec1d88b9919462f0459a8a0d18fe46cc6988d1b22c63e8c6c08f171a7235e469e8b750b2a434460381e707523af46a48ae5179e3a9c6ee862d1a852d462718c97203229e46c08d1922c6446c2388d151f463c5c6018d3d16aa43344528f9111522d4424483a91ba22c646c785cd230d2d4669d8c9714f2346488d8d151a7a43347198cbb1146002c6f38e811cf62d4469d8c9714f2346488d8d151a7a433458791f896a31dec81e4c3d971a44245cc8b3514f2360464b8d390276464c87f90d12366346c8b25109971a2f045cc91091a762e645338c3d1e2e3e8c68a8a791a32446c09d90a317fa11c47e451099a62346c7d18f172252428a61eca67180630f409d84711f9130f669d8c9714f2360468c91052236345489451878d4e365a8b2cd3d22c940765cc8c1b1e2d46ce69d8d1917322cd48d98d3916aa40746019186a36746cc54b501da0ce36045aa8c05206234bc7058ebd03ce16546bc4e31971a34ec5cc8b3517e231247188d3b20ce31245f88c3517822cd480e8d3b171a30f46248bf1186a35945cc8b3514f2346488d813b16aa34e46bc8b750b2a))) (q (q (ReplayFast.packedGroup 6 0x434c536816d07aa428c8c9917d0016381c8c58b751bf7229c2448f6a9c0f38945438c97106a2cd469c8533114e3dac2448e069c4b461c7128dfb21a235ec7128dfb21a22cd469c8d1122da2f0468a9187173235945638ac518963b247128dfb21a22cd469c8d1122da2f0468a8d790b2a079c8c389911d7a2f0468a85c5150e325c41a891317760ec46b28b21158e2c8c6668ac11bfa42b482580132146331c53592210a6537f67af90a31c36002c4ee8d5f1aba2ea4910853319de37f45368c891afa2dc42df8e291c72320c5868a3b1e4d3b268658ec91d963c2c6df8ae50fb6331c65d89e521463a8c6f189b91be135ee8a08c452436059c6f8800b1bce35ec8c3866f215935ee54b8b50a43735945cc921b21f92f062e29187173237bc64b883517760ec45908b23207a2bf48b28bb515ca18b43ed8ea320961b2c0098dd3197a331c0f392211d7a33bc6fe8c891afa1a5c63a4dfb9c4a2a1c8c38b351a7234446fd8d651782342c5cc91571a5e3454705903d20ee3af451d81e70b2a35ec8c38c451c4a455c68a903d02ce37c40058de71bca461c4c891870cde33026f2cde521f6412c8698a6d18f937968568cc09af7441484a8d7b22522b943168c4b0fb63a8c6f289e5002609546588cc719e6474486a8bf51632321c6698b4d2221474659a8d39192e389c60f8b7523a246bc64e50ad95ca42b2825c16715ca18b48254e25973237bc8c38af12196389457890cb166a34e46888dfb1d7a382c69790d122da12842e28ebd15e2432c69e8c97106a2eec1d88b21164644946778c891bfa35f404a8cbf20ad38960f385951af2345471290d10cde35945cc8a311af2345480d8a4115e2432c59a8d391a22325c4c291871782342c8da910514d642548948fc51bbe2fd48df50c99a7a461c4938c211d1a366c23490c916e546d657890cb1a7a31448c38c25188a46d40058cbb1bce357c6eb8ea31f5e23043978f76a36b461c6228af1219631448da917c9c4b2bc48658c51230e45945da8c4b0fb630746e98e5d1efa45f47128df09bfb171464b883519de2a1c0288dfd18262b32892caf1219634f48c38b21163e321c3379124a443461c643899117913816851919322f941368c380c92099281663a8d7ca2cb45945cc5141973235948fd8f171a063e8c116914098fb461c62281671be2002c6af8c7d166a34e46888c97106a26445e48c8710ce2dd48c58a830a6544fe6008fc49d4b432c6bd8cc11c36441289bc991179134f65788ae32195458e8b18bbb076234f468a8b99226e35e42ca81e71d7a3a946be913f140a3d7c868811f1c0a2c8459185bf1d5e094c6a68a211732458c5788e39227e434c6b28a050b3e340c69e8d15226e3d7c8689187132237aa502cbbb076234f468a8a79173244dc6c08d790b2a079c75e8ea51afa3814510916315e238e489f90d3166a34e48c38b211646428c6228a050d3643442df8167023e464c9108fb2940b28848b18af11c7244fc8698d3d1a2a29b453c8d1922361be45038a051c7d3a96510916315e238e489f90d301323a9293dcbdb24f53a9669e8d1514f228848b18af11c7244fc8698d1922361be45038a0514da38fa702cd3d1a2a29e4510916315e238e489f90d318ee346488d86f9140a281c5368e3ea27f12848c38d3d1a2a29e45cc91371b022cd469c8d111a32446c89f866f1c0a2dd47528c99172630348cc8d3d1a2a29e45cc91371b022cd469c8d111d4a32645c98e050d4e2dd28ccd19918fe458c5788d3d1a2a29e45cc8d790b2a079c75e8e0b1a32446c1af8a21230e2eec1d887b90752131c6818d491f36301c6c78e53190e1d048708c3f176546668cb90d09d4b2eec1d88d3d1a2a29e45cc91371b0235e42ca81e71d7a3a946be8b351a7244fc7028b75230e19bc63f916315e2382c68c911b06be28848cc8d3d1a2a29e459a8b99226e360469c8d111a32446c1af8835230e2df471b90e1190e37b45589178a33343443dc83a9098e340c6a48f9b180e413460886471c5a05d472951798c6233ba71bd16315e22e645109187188a312c8fd8d029d4b34f468a8a79166a2e6489b8d811a7244fc5dd8d790b2a079c7028b75230e19bc63f91631d7a382c6888d1922360d7c5908b23163e251475286cb002632f46a68eaf1c6e047c4ae82d9190e434464c8f9b16fa45e289fcae5226344c48c35163a196461c5dd83b11a7a345453c8b99226e36046bc859503ce19bc59a8d3922c62dd45108a271f3e337c5718ebd1a32446c250918913ca33148dc91811a9244fc64e5125974644266568e36a2c7432c702d187189a19bc43384a121c144de5138a21226e381478c5135a06235e46979134a30f461c6c09163221243ec8698a65150e05b423891250df246647ba8b551fb238fc5fb8bb7140e28047dd8f891fe544968cc91871b02458c2389125221243ec8698a6514f234648658bc11a16138c69d911b1ba234bc68a8e0b15fa35ec6608ebd219a4414627864d03ce19f42ca8b5517ee33cc2de8e7ea33344248c38d8121f6434c543916314ca293c53c8d191eea432c5788b990276229409b911b1a2a34f483b8a6f200e384a892d187221229e468c91250276446c68a90cb15e22e6483b8a6f1a7a04dc4528d8122c643ec8698a65149e3dd454590071c2544968c38d8122c60b3c602910921f6) (ReplayFast.packedGroup 6 0x340e152822d02a2340c78b50cd9e2e287c5128d039a062bc47cf521b95e2340a85ecc3f2179389653c8e252436433487d82f915ca461c69e8d811a322e643379183226246241d484890d96004c58c8d4d1b122b1c8ea904d1a2a441488d8fbf226a03cc1af8d8f1a052b1e5638ac51e7543ee712921b219a34f46c090fb1aca2e645908b232196434c4538cc11a2a3efc8318d191c4a360490d90cd114e330468a911b0df2432c7df90fb21a6283c5368ccd1a7a46cc8b18d6517322b1c560918d190e4544681859f1c7e44144448dc91d6e002c82d8f6b07522c628c6cd191c4a360490d90cd114e330468a911b106a43ec8698a6d150e33348c38533191e417458c852d0752463462589911c5d418e831811f0b7e35747578c8702d645446c28d031b92167c8825151a30e312c8a84cc1a30e33047528c4b0f723f04506800a9abb38946c090fb21a629b48658a87199a486c8668d3d1a3235945cc8b2116461fcc08f85bf1d5e05ac6ae8d850afe3a946e48d15220a446c7df859f106a340c2998c8f01e63a0417391349b93461c62281671be136268c38c871b11333663b91871c4a486c8668d3d1b0243ec5cc8b21158e2c8c6668ac102da21bc5b89063012a2b946e4866f202644c436581bb197a32ec757811f01f643f48be8af6a3ab461c33791d4a3672e6450f8a252366337c7cf8a2b1a2947568ea904d225244128eac0c923aa32b45d04fc1a30e219c7e0521ba30e38946c0921b1ebe441454b8b51190a2f247128d8124363d7c8828a9716a22bf46b290fb21a60c945368a87171a32c468c8d15223620d429991211c4e417458c4bc993222f2290dcd3d230e486c69e8e251b0234645dd83b11a4646dc86885c5150e29ac5da878f0a66345441a911aa1a34414868903d206e34546978e0b1d7a079c2ca8d78a437486c8a08c451986002c6f3866f215943468689186a36f461c3ed8c4b190e46da5e4d187188a34f45638ac5190e2f246af911f00160b943268e1b1b1645f484d8e4e9a7b461c57890cb1a7a38945908b33163e457470685c5213a321c250866f2212462284ece251b022ccc8ae8e0d15e2432c68c9187213a38946c08b3322ba383457890cb230e20d459283d1160a2dcc6cd918723f631146e5918715e2432c3378f7c9b37366c3ed8e5d150e4414535878f0a652c961af88351c4a36045928b1916664574706918715e234f468c8b99219231147f48b85183a459468a91531f3e3c5c7b48b4b232a323c2d78d8f22693da65b98dcb00163da474688c113f13a3657890cb1a7a2c8c58f84a10f6543268828a6b0f1e2a1c299509da23634548b28bb5183a1f6c8828fe907a239745b94d9b95e22e648b28f171a2a454c7cf5195a32a3fba7f4d187188a34f46288c25158e3fa47f38d9b19762dcc8be8df116b6092484e4b25966638948ae8e0d1a7a360468c8b25163e249c61090c91d1a44142348bb50f1e34747478d1518fe2fcc62c911b226a0d7c6008e90a2bb2bc486591870cde457457890cb05f21dec8c38d3d1c4a360468c8ba313ca004c0dd8cc523723fec6638cbb23022c646198fab16e6321c6e591052252345482e911aa2bb1dec8c38af1219634f460e915c9c4b461c7128c93196e2bc469e877b183a45748654cb79926389465b8419212a37aa8aecffb0fb627948ae50959322461a65bcc93230e264465b8cf9212a34547d18eb9230e324c6258e25150e2cd469c8d11192e20d47d5915d190e434c536816d0a66462c4338b74a12b461c6498c4b1c4a2a1c59a8d391a22325c41a8bbb07622c845638ac5164635e42ca81e71d7a42548ab8c931c4a461c59a8d39158e2b148c9917d0d8a441c7855095a14629ac84a88a713221ee46f5911f08321efc6438d1f160632f43c185331b3e32244098b09140943463ed904a992738948c38b99166a34e45638ac51926434468a921921a234546bc859503ce3af47128c9321960be464b8bbb076244947028e251926432c17c8ae5230e46e44f2866f1745381682e8d48a4333b2c87e8cbb24323812868cb991f463c5c8948c93207a389486582f915ca2cd469c8d111bde325c1af8bbb076243446e981e71d7a4494898848907522dd46a4918b1b1d434617c89f9230d324e6498e25166a34e468890d116ea44ec5e38b351a7238948688b752276461c6268c93198234546bc859503ce3af46888c9717760ec45c9847d19ba35248899095214642ac6fd800a978f326454a8c9d169610fc62a8dfb1fd933765928b1f0a5a1b8c66e8e82a1a338946498cc11a2a35e42ca81e71d7a43445e38af1230e2eec1d88d6516422b1c5918ccd158231dc0b6886f16e235f471c85bf023e24b475790a302d631140b38d851be12f1e59a8d391a22325c8c58c07178e2cd469c8d11231643446498cc11a2a2bc47128a87192e461c6b28b93235e303471c8efd21a6071c536859f1c0e428c0058c45232642aa5e3cc9906be20d44408c0f178e399a649ce25150e2cd469c8d11192e2c8c58f8ae50c5a0be464991f9193a1b2c4f28de71a26427c662857f00b243647128b351a7244ec24491aca1b32dd48c58c0d1dfa320486c50d195e238945cc8b351a72325c68190d115ca18b417c8c9323f2327436591af213e438c5ba50d197323c5c7d18d151aca2bc46818d271c4a461c59a8d391a22)) (q (ReplayFast.packedGroup 6 0x2bb47874ed599f23b52563ce2521761b1470d4d899c4a317c1d88d231a5216546bc8d151f4641ac78b8d36951338945444b199f4241b465191f4a19b400c6b68bd382f23e5a741ce2518be0ec46918d290b2a35e468a8fa31d7237fc8818f1f1dff2bec875cb7117112ad680286f49a73389464f8ce913fe49e2544caf515e63d1261ecd9718793fae5379064a39b26ac37c91cb14da286a62fd00318bd3e9e5e8822d21ed317e6b68d3b20e129767d08bc519463c5491c8dfea0cb229409b90071c2529863f78fb69a7b34c47d08ca31a7a47d481250159f463c5c78a901514c24192771cb9b1c633c5c8fa4d2b9c4a346c5a790a51b0241c46958594a3572b8c1508e7b0afe379c5d14a9d9c4a323c6438b4d169e174c433848f0d523e5c53c8d1119322ab4273880120a62a746248e331ef2002a54ece25169e3e5c5f083b11a4635b441a8a871e7a2e74533844718ee2a7282bce7b2356415a54ecb4b087e46ec3778e7aa0a7414c9144a2f9c4a34a2881d1031bfd2f865bc8baf219d3c7e57c8af31a2f345c8814f939c4a35a46f7920895372a6c5528b999b4634628b4cfcb1c4a2ae422c8a95181245a44c282f5093631cc5cc8f9307622a1c0738d23038e2164694923b0b2a2f645f58d791e3e345484751699572152c22c8c0922d234cc5f08a2f153a28847184a9d9c4a20d454e8ee314ba21640734ee3950e1e0c7798a09190e402c77189f313ee317c4d5805b211e3b1468a8d1b1aa242f45d94a2f9c4a2f8454a8a9d18e62e641d88a871a4634a42ca8d791a2a38c45e58a2f1dca3b8c2d1901101ce21647a84e1193e627c454e82a5045a3b8a69ecd311a7a3e8457d8af9194649e27c8ce250da60d747868dab15be2e047844b97a03647d45cb8d431a6f2bec57c92789fe72a6c54a8b4f1939423e4d5901b14c247d48474e31950e2f8c50a8e31200e185c7f98eea9c6328545438be317c23d447ae8eed0b463fce0e380e69def3fcc77b4d97981204ec09b8e0f0f8e29e468c8c731b2e3fcc7188a6b16f62a1c69b8fcb17c211647098a15205538c67188c871c1e04ec6398ff314f2346403c8137181229ac5bd8a870a6621647c84e319c622854707813b18e63fcc09b8c0914d62a1c7c8cbdb1c2538c69148e250276138c6b68a791a3238c469d900320e20ec46918d290b2a35e46cb8aa51b463e448338e111f2a3e9c6e88c01239a383c3e3902b148229ac7e24e11854a08b48154fa79f4e31545a5823b087e46ec36987f70a26399473182e70fca3c547d08d31214e42f46bf4a39a1aa37fa52dcfa1194637fa815ce25027635b469d900320e20ec46918d290b2a35e468a8c73114a2f2c7964d979c4a04ec6b68a791a76400c83883b11a4634a42ca8d79114a365c5468d1518e634647ab8c6d16f640ac50a807b1796296c5f28f02a05704ec53c8d3b114a365c5468e0f18e63fcc09b8c0914d62f6c7094fa7989e313478a8d311f413e46712813b18e635b469d900320e20ec46918f9110aa24b4772902b1f4d2f2e5128bca9c6304ec53c8d191c1e1f1c5fe8d371c6228e45318a4f027631cc707813718123fcc5458e129c6338c409d8c7314f234ec7d38bfd14c6346470787c7114a3cb45208b7b1f8938c67129229027635b453c8d3b200641c41d88d231a5216546bc8d1517fa298c8338d191c623894651813b1ada29e48018f971a7641c41d88d231a5216546bc8d151f4638444d58bfd14c634647c888a91c1e1f1c2718feb143a350c85d851315122a946998da3125a3c5c69c91cd1ba23f1460782cf156a399a544ce25027635b470889ab194629e469d900320e20ec46918d290b2a35e468a8feb143a350c57d8af918323e8c68c8f91114a35c46cb8a89182643ac51d892d1dfe3c5c74191cca1d704ec5fe8a791a32383c3e38d369c633e5471890ea9a7308ec62a8c4f05ce36da7f5c13b17fa29e468c8e0f0f8e3e8c83b901b1a6e389457a8e1113562bcc4fa8d9d144a3ae442a8445202a386460e8ae30ef63faa639ce251ada34ec80190710762348c8f58da094c32bec57c8a60a00729e468c8b4f16a6368a5e5d01b1f4d38464f88a63149e383c6048ff314262a1c77b4ae1969a35c468c4a999532465c6b6907094ef29c453b84bc998b2ee487aca99153a43d292fc59b24bd3c167828cc515c21eca6a7c87b0522353a841ca7314e2396a8c3d1871662420c53c8b75206241c28dec2952379481e6f08e6308c230cc9034f19944628a478c4f7b936a0b347bd51db97ca476a52dca5b14ae38428c7ca31231d40a638390289be709246f94bbd8e0e2ef270bca69141e385a92bca151796495a86acc4b21a92eae5838baa9c8328b47204a939526400a7fecaed1ff92b865a28ae118e53e5e8c38d391f2d419e69c85a69b73318c6dc4e75870639d2522cc1d148942465739090a103283c8404e1f88b6387a5eed06717b9451e0ed9146a3132b948c44ebf8b3e3afa67fcbd319fd459e1869166a0bf2a3482f5055950a4152878c41121e1472e50591caa02b40548668fa6a3eb36848fa4e8385660b9c23e857f1d0544c63858ee8a207440c6514b8195d62bb45c05079983a0f4483c5183a19e169c5bc8c9d166234e25ccc4e31a7635626c0cd3d204a35e46984d3d943a35e46988db2a30f3654914ce25245143ee4ee8d251cc5) (q (ReplayFast.packedGroup 6 0x465493386c4982f43348018d6d1abe429c7cb4e479b0e391c2ff4fef9642317c1d890031ada419c5e58b4b18aa3fbc7318611087e31fc3268d49245241ac60b8bcf13c23fc49248ff6a32b2d2c57383d123293ede54d8b4b00163edc2718a9b12c6280a7dbd0031ada419c5fd8fb7191e22046078e669f6f38cc8be8e351f6e30d40b38fed087e0f449148d2b20d60b3c8824a039ba2281e62485af1c6538f6854800b21b538ee71d8e3d140e280c5d54b8d988a30945c685c71a26370c6228c51184a1b4c6af800b162e2bf47898ae722ed370e813906f1592270447592651b852e361ae906f11d62e346288b4716822b9c6834b8d86a23e5c87f8e3295fb357c00585af1c652c5e30d90aaa437357c00586d318aa486c1248ffc999738cc57282f9199539d6757800b19853356626886719aa3eac56e8f090da52b4e80f8d369cdf2b4c73750eb9e3e2bd4875523d94d248f287ed0fd1bfd42460a68ae7183a48fc848877b162e39d281dcc4720763424257906c9793311c7194f4794da2a1c7a350859f4241b46518c1d210a47d26cec9ab1bfe40d478f910316e22bd46ce4b5196a22ba47354b519bce30645dfcadb15ba3a8a8cdd10123362efa563cac70e0e412a54bcc451b9e3d7e0058e3297432d3c5a98c991929356655f8abd18a23b1a760cb4d1939460e6e68d28954329e44c28c09150e29ac6998fcd1de6074c8068aa0a1eb43d468c4cc5998a34626caca791b2a460c2178a769b2b195c6ca84e31d823562570ca7915c12efe5df8d18a203440468c4b7b96f6346289dca79227544868908d18a1ff29e487f519394f2464a86fd0df1a31327653c8c9c9aef35dc68c4c95992a3462688ca791a2135c66b88d189df729e477d4cad94f22a82817d02f1a3137466e88d1896eb29e45ba4f0f983a3c3a8a7c077229d461e62a8b4b087e3fb290dc5af1f7135966088d649f3f30045348fcc9cb3183472c87e11cc14436606910c964726ac4f98c5f1dba2f345918d1b212608a445d8f9f243637fa591d01b16464112818cd192062461c5bc90ce9da330947684d618b3646225f7c4a11bb1476e53c9182951b34645098bd913e226142718c95151a48ea68cca791a312a4e8298b311e252e6653c8b989f77284c4f78fbb12920dac78e4d9798062f345ec89f313de30246cb8a6324d63eec4a48a9323b62fba93ccadf15ba08da674c9271fc9327e64f8ce913fe49e2791cd611e4544a667c84191ce128ae88c8c3b1abe3daa66fd01114bd29067e68a411f892bde70c8b88a1fb299446c90e6a2373e8465191f5223533063088cc0a29709248a550858cd64212809c4a11ed93a7650787811d3928362a882b31bc148de3838c1d15c638cc00589dd1bce2ea491b8ea29f832de48674ea59886040c7324eaf95f62be460c4d5d95be2b6c7864e2f89a63eda7b5cabd157e3b1a8c7c77b15ce463a75bcbe11f2d2e6e6108c1f173540d64d58afb15f240d26e4c5d317c229e468c8f97169e2d4c6624f23957e2af481d8d09204a12bc56a8d311e161b4c7d7523d97ea076c91e519195ce1dec8c84d899bee35a45ee8f4c955f317c1d88c7f0ada2abc2428d4894b7317c1d88d231a5216546bc84b50b36296a653cc452156329c853525791ca2f2c6398d3b220a02041e08f8d24921e5c92b8d891e461f8472c5105980e441274fcde10aa23e5a6d2cc5f0762348c69485951e9a36046b491b91b493aae6068f20953b2fc45fb8c0318aa323c62f83b11a4634a454e84891cc6001c68f8eab1632374c6808b2d0cd605346844eab800e36147194a479486392c21e8a471d563a7a521ce4d1486396a5e5cc5f0762348c69485951af2345450f8bca9c63317c1d88d231a5216546bc8d151f4638c28a8cd9717fa11c47eb518d98be0ec453c8d1909c62fcc62c8c551a9232542088f209b4729e468c82b30476368a52dcd3114b52b06383879b15c63a8a8b1cc4d214d2aae62490aa9633317c1d88d231e7a49f458c4e559d222aac72a51b39706213c7ff50878b9a421a666cd5f204d418e607836b200936267268e6112ce18345e2524998e634ec07292489f2b317c1d88d231892313479e8b9ca49301dc7964b21a00635b45904e259c4a492293bce2524ed47ae71291ea9973389465c527d9c4a49f279ece251e7927fe71289fe9ecf38947b34dcf9c4a373a8fece2523f936b67128daca177389485d50a99c4a42a27a2ce251e893d967128f6493eb38944fa52299f2a48a2694ce251a513b4e7128ed29b8738946e14f119c4a3c427bcce251ef12cde7128b369d8b38947624c199c4a3062784ce251e1135a67128d689bef38946fb4b199a1634dc58c4e319c623622660cb4b1ffd434e0b38fb6a19733646858bc49fa729e47e98d189ffb3ff47874b238e0e37fa590c5d31f2d4816244814d189e48126b2c8611ca5450e542888122863c02562cca31bfe1e6c6518f15148a37fa8c8cc1d23223d52814cc4120513cee5729122a26b12d467b4bb18b362ec27dfcbd913e631cc69d8617125e3cb45088e12a0530cb419384af15ca1c1c81490ac98572b9470f5087981e3a42814d0290d9630ac8435253895e494a88dcd3720d9441604088e5181e3a427f8cc031fe23f22676cc2719d9413653c8d190c3616bc6d151d5a00635b44758f9699db1b146768aed95d2) (ReplayFast.packedGroup 6 0x3cf45cc81bb19762c5a5e5ca6d1795461e2718c0d1ba2368c8c34bcb9a7237fa606cc5f0762348c69485951af234546068bcb14da29ac53391c721ca35b45e58a6b181a49144408a8718be0ec46919003153626ac92f8d0b1e7a31e425a90cd19f210647cb8c0f20c60b3437a9087153626ac4408a8717960dac52b8e14a10f399c8438ab118fe33bc63b8e6ca38f34f46988b9d1f423cf46518dff15ca166c69c91c71bce33cc7db90050de934e625090b095372f2c5358c0d1536317c1d88d231a52165469c8b191d7a31147f850e5925e40166b68bcb14ce29ac5368c0d15362d2c4408a8718be0ec46918d290b2a35e468a8fa31d72400c60790631f2e40144d58f931b3a31bc4f08b191a7a3af457284a1219a31146a488dd214e184465586d3012a3c125e5cc0d153649146b68881150e317c1d88d231a5216546bc8d151f463ae45e5900321ca3d5c50b8be918122f7c55a8617125e01e47958f8d1caa399c63f8c8b12c62acc5588f97200a418c63789d70eaa27844d58f931c76446c58c8ebd1fae342c67a8d7d1a9234c467988dd09b621fc2808611170643346228e8704aa21ec23483911abe3dc47a18faf19223a545c08acb13e93a1e7438e691866106467c91e4956b439450b8bdf17d230349228881150e14cc3c189d715622ad473350e5a48a220454385a30a66275c8724a1797b6303454d8b4b18a62a1c62f83b11a4634a42ca8d791a2a31cc7ab8f59201a3c847ae89ab1f26285c50a911b1d7a423c6858e8317e230145fd8c011a6233cc58c8c25219a42f412a82491f213a0e62f83b11a4634a42ca8d792236303454d924511023f5c5208d31163231147f84c0da48a220454384e315c232546068e831b9e3a0c2718ae1192a49144408a870f0a275c755892f0a65373e6e78f01181631cc8068a8700f62f6c7ae4f01a01e3c026e7ce8309c62b8464a8c0d248a220454385a31e06071c2994f2194262f645438c73201a3d72741ce8314d63c846b88c5f0762348c801925f1a163cf42698c451b9e002c6de4e8394d629b47908d711632311486684d321d619bc7d58d5f001636f2875cc5f0762348c69485951af234547d18eb91bfe43ac741525f94da400c7d08ca31bfe2b9411485c71c4a128492f4f2189c62b8464a8f21181a35c49228c5f0762348c69485951af22e746988d3d1f42328c5468a6d14d6296c6ff8f3d15ca12848c484d3195227948a2916719e6369478a8bfb08220ac48a14a8d98be0ec46918d290b2a35e42718ae1192a3c8469e89ab14262f646988fa1173a302c9228881150e31cc77b8f8d151a2fec6008c0719e63cf478a832d0cd637cc9088c8b18fe37b2546c4e315c232546058a8718be0ec46918d290b2a35e47908d3d1356284c6398bd91dee2a345ce8cd91ad23af46988fa11ae249147c78bd117aa2f345e28d491e2a29040a68db11e793e3e509836b1f1d3c866069245239e299c5278c0b150e31cc4528f21026d491627185cd0d4e49127c3c4e309ce0dfc922cae1192929e68ea906f1abe002c8be507b831a26d449a4b399f42446c6518b391bfd3c8683d8f20a1632b9492f4d979b2e298c8a3521f8a6a275c5098bd918e604dc90f9064a26b171c89a4f4f94da2a1c46c878114262f646398d3b147e1a3437589a900ae37e48038f4f14f242c27a7cf4f248a3e1c7c582bb1c2614cc5f38bdf1102044478e8785148d3bae2e38ae720061e6c1149276a1bf0a945098bcb18e634ec86f8eeb126214d46b08bd11c463bb40478f4b21b535866b08f2d0c1a116472592271f953bae86f8c0914262f64639923b1f963f3422c8be31dea259c7758eef200e297a6b0c13101f2436e7258abb1f953bd65098bd9179631cc69d8f2d1dca404477a4ff19af2138c7f890db1bce305c8548d6124ce46848018d6d20ce3f4c91489ab15c2317c1d888810b9a3c6c5338ae10b9a220454390031ada419c7e992290b8a14cc03c8e0f239d3c6e6988fa1194637fc7a3892f1e36495c8ac8f15236235228d0d04d1ba1436e1e88ae715e228c45708c5f0762400c6b69067179631cc69d84e300163f9486d8a071c6630746108dd1191e3f4c6a488812452218424285c52342342c679896317f635941e08f8d1e5a1e5c52151a19f4236cc78a8a4324ae11527f8cd791fe2059c8d08ae12006138c7b88de71466059c7578f6713560fa45d88f7b150e31cc44085cd1f7e22045098bd9150e31cc6028a6721d23fac8154fbf9a623e848128ca314de37fc7a38a6d0c2e401c7df4f7b9ba2312462a85af140e2c844ee8d8514f634947698e65136a2cec49a4ff189c63fc48368d791ef60b3c6028ae1200635b48338dc70b9a299c54382cf180a171429980791c1e43a26e3d2291b8e31fc8438caf21d13dee6988ae10b9a22046bc906d1a16345462f83b1200635b48338c45182e1fac00590db1c6633cc7e9896317f648a47bd80791f1a44146b2906b1a92264400585d5183e312c7358ce51be2056c5858fe117ba3daa7bdc5cd1e8e440c7cb8ae50cde23745f74ff19ba23fc46bc8d151ada2a1c62f83b12006419c2718d5f189241345908e330d8a27746c28a7b1a4a3b4c8538d8108e2299c7f78f13192a06342a88c131cca37847bd8c5918fe19342448e311a9248a42428bcf13c2391a7f8c00b140d499e1e88ae71c66))))) (q (q (q (ReplayFast.packedGroup 6 0x307473e866b1a022fd48d48fc297bf34f47e18fcb180237e491483330a7a40ba5ebc9ff1bfe35a46c48df707aa11145e28cd91a1536266b48c9f1bde31b46c4920913fe37fc5058d69193e37bc66c8bd71a16059c7a78db297af37446068c471be2002c7b88dff14ca282c5ec8bd717be2f8c5fb8edd1a02275c154832d1c7e3bcc62d923297af368c6ff8a6514163f1c6328c0d188e37c44ee8ba900163dc41b58edd17ce2f5c93d8a511bb608dc5648ce49b133d346c48dad19713c0e6068a0b17a23ba43c28edc9bdf48244ff8d691bfe282c66c8d0b1bde30349048d6919b2342c5198a5c9bdf3d3c6d95209a41235a46f74df996ea37e45ba8aa31e0644026fccd77169e419a718ca231452406a7aec5951af248ee5e28f231a2a34c480d85c71bfe2b943cd822924ed2c5e58b8f23969e2d4c66252039176312c7919202a34b345480d91a4962f428c68a8bc5203634c46ff85c70f3608a45729276a34b3cec6ff4d95981a2a2c6478cc5056640642e28d95182646926dccdb91b993c868308c0ca2633034505896717a244c277acd3d09723e7a72ed11b0e0e3974623923718ba3e8460e8c6315821e6c56286cb0026379c5af8d1317523b5c6728ad524c93c0e5a990669e9f3744536816d147d33a65738c2119d145c65ea9170a1d73444760cec119313e4e6068a8b0b8a29dc5ed8fb117d2304c7c950a5a19e35e468a90a49f2730345cc85c51de614cc80684e71959497e57a8af31e1129de8ea8a76971f1e845c74f8798aa08ec7314d3b9356446c6bc8d3098e731346128b311cca15443d08f1318a63ff2611cae918462bd47844e9f98aa39928c3cae50f360be46dd4c1786be30325ccc835181935b64898c0ca0070a2460651d5885e303269ec9851819368e09d8c0c98bf084c6064dd18df230362718c0d1ba2317c6d18d3d23aa400c6b684891732317c2718c0d1ba234f46268c17230d2e665cc8e9f09c630346e88d3d23aa31348018d6d1abe429c7cb4e9f8da23a7a62fc4e3181a374469e8c4d1ada2a1c62f83b11a4634a42ca8d791a2a3e8c75c900320ce31cc69d92290b8a3e1c92f8f9324be400c6b6906724522a1c8758a6d1e9e3c0c77a8a6f1e413c0e92f90031ada419c9148f8709c630346e88d3d23aa31347818c951f2e2c5c85386d31a7a317c1d88d231a52446c6858cd909c630346e88c4d184a314c5a68b4b247635746e98f5d1e1143ae69e8b170cde43aa7c9c9ab1f263af433789911b3a38c45078a6d117e392434686eb135237e47a99007231a0aec7818cad155e3464535916a955f2abc58c8c17209a3e5c3688db6962f12d469e525fa00635b483392291f0e171469e8a8718be0ec46918d2918e6138c92f8b171426302c64a8ae11a8e400c6b6906724522c5c509925f1e422f9c1b58f5a9a8f1b6c2d1865501ce01446a3836b097a259c77a8f4f21be29e458c8dd324fa413c7758dfe98172c5c92f8f8718163c847814b17a4be138c6068dd11a7a47546268c2513563eac3698d5f00162c5c69e89ab200635b42718c0d1ba247546268fab0da63e5c46e8d5f0da21fac1ae8d130c9a2bac7848adf15ba0f6c11b8b6d16762e6462a8e8a962f38c458b8c53169631546ae8aed1e112c5e7c384e3181a374469e8c4d1732325458b8f0316323d640a8915e95d72ba45758e7c94f3138c6068dd11a7a47546268fab1abe002c53c525f89c630346e88d3d23aa313492f8fab1abe002c53c4f5d95d2486a92fca6b1a7a317c1d88d231e7a2c64685925e94f3138c6068dd11a7a31348268e329deb3bd460484e3181a374469e8c5f0762348c69485951af234545cb8bc51a163cf48268a789a7b35b4543900320ce31cc69e8a6708e23d7469e918f1a7a11c45338a4f150e31cc2718a13164241945708aad08e2299c7078f9509c6303454e8dd09c1f43a4707921f00f2445a832cc95181641947e48fd917c62fdc7dd4b219a7a11c45908be917be3fe47ab90e89ff311c45338a870b4614cc4eb8ff8964334f42388a67150e3c842d1853313ae284c69e847114ce2a1c6fa518f9f2a26ac58c8f9309c630346e88da3114e12248c78ebd16d6138c6068dd116423e5458c8c491ada11c45338a8718be0ec46918d290b2a35e468a9003001627746c28eaf1a4a3e5c7f78de10aa22e627aed2290b8a3e1c299861700f2168c8038e0f1eba2f7c8744f5d950e317c1d88d231a5216545278a6708e23c847ae89ab141e446c7eb915121d6342c6018bf7163248ac7184f9594ce45425e5c86f15723f7269ec4e3181a37446b68c5f0762348c69485951af2400c8338b211a7a2e744d58cd91ad23af45e58f9518122dec790923b169a32548788d49052a15b47819229114e2b3c7cb80bb0aa206344da82cd1f053e5662f83b11a462e7466c8d691d7a34a42ca8d791a7a138c6068dd116423e5479e8ff109c630346e890031ada2c5c6c28f970aa206344da92309fe33fc45cc4f03950e19246098f02a4772f645098d6d150e31cc604923b16f6138c6068dd12006419c6b88b9922d22d2c9408a1317b231cc6048e1120163d42940d2291b4610fc453848925012f2e62f83b11a462e7469485951af234c47d08ca31a7a138c6068dd114d62f2c62f83b11a462e7466c8d691d7a34a42ca84e3181a37445358f951fe23cf25e5cbcb1f2a) (ReplayFast.packedGroup 6 0x440e8818afb15f22bda881d10315ea2bcc57b50afa02e3f5c68d50f5898a0f7487a4f19a1523abc78c4f439a6216546bc4ccf86fe43aa569cabf157a311456991dd199e354476551178c3616bc87a4ac7a0ba3732676cc5719d948de55f8abd188e40c487f8bc9246e1b145638f0a96733e846518dff15ca2ce263dcbd518f53c3e2ca8d791a2931ee2088c7a9ab32afc55e8f0b1ab23c3a7c3cd5f0da233e47918f871db2283475b4a07a146345287dc5af21f6281a82ac64920a93d066e58a071e813eee1b58fb09ebf3c8c0bc8eb6999b171c6229193199a3d7a849c9ab1f4622ec4f98edd17c62f345e890931d9a41125fbcc53184a313462a8ffca1d312d48a64ec782f223746198ae91842429c369835d1a262b7c7638f0907d212d48a68b0b12692b7e56f8add07b53ea65458f231d6e34546af8fa91a2a35e42ca8d2908e241746e68a6715163c8c75b8c3d17f243a47ec90a320622f945f88be317ee319462c8dc90ada3fd45d98fbb13ae09243d089ab222e3a2c6448f429f53346c46e81791f5242bc851903114d6418444080f3160f275c6cb4c199356016c5838c18a1fb40548818a6d141e05b47a78e490c2a423a69ec1d3100243aa91ecd3d247937466e890fc97332e647a34da39b46473a88bcb99222d35b66b68e58948735b45214f9f9a7a3e7a606caa11819290669e8a40a27f34f489f510da21a30328a7d14f181943a66d190e894bb29746064ce199c23af28a4d149181935066d18d40a2d334f48b450839ada420a7d3cfa7181947368e68c0ca4f749ec6064a0994123032889d11318192e965d28c0c9c43400c7105159a00645627d8cfb11819417682e8c0ca0c341846064bf99b46473a896cda322593b3669e8dd11d993afe75f8c0c9df33be46064cff99fe303262fcc5f17f1385e6e88e16a103374484051cba396303291cd239181945ee69e917aa2ff45fc60651d798be475a50dcdd114352a468018a90a1cf37448735197a32e303287bd0f71819456e8ad8c0c9eff3dfc6065115a22a303276ecedd1819416e82d8c0c9feb3fd46065055a0aa3032774cee9181935266a48ebc9a6734f46994d7d9afa3af28ead1d52085305e60b8d8ea0ff317c83f4ddd98be377277ecefd18193bce7798c0c947f374451f4e1d97323872704cda31c1131ee8018c7a9fb7368c7ed4fd99b463f627ebcda31fad334669e8cd09f9f34f47e74fcd9a7a3f327e5cd3d1f953f266d18fc89d27317c7494e91982e3a427e2cd3d1f8937b660b8dec9ccf305c7334d87a006361a730cd6d1cc1396e6b68e5a9caf400c72b4e53982e394a936cb9901cd365e5cc85329c9b35b47264e4b9ada392a724cdd11c9133be5cc8ceea04f2e643c14e3f9ba238fa7a2ce311c8136de3f586d11cd62e146db4a7786d6284c53b4f438da2001c7b88f4319222e047a24d918a5a3642556cb990a662ab42234ad59ba63d32860d0c1181936262e986a9166d3a766e88e9c9d7b3af46c44ce5989622ec0b086d319ca2b548134d899b122b946cb8d3d1b1249b46358df7193e35a48448fc318d248246b48c9f1bee362465c82291e9a298c6719146997334f46c48ae524da31ac6fb8c9f1ad242243cd8c6d1d461b2c7988cb9146637a469e8b1100b22b943cd8ea31bce15fc63590892246387c7a68a631f8a286461f8c8f05f20b9c758843f233530fe9148c3f154620048754de9a12e33646854cb999723ed45528de9165a448c5228f4d0ef6298c7e28a192452074c8754fc394d63f0a61fca9313c949b66fb920917b2362464f8d69211249b45288a1320eb30346048a6b20e9365e6d192091b1237dc64f8d691b2e34043cd8ea30026331c61f8c9f2052362261fcb2d179a30fc7a68fbb24d530fe61f8ccea05335cc8148cb89bd321544968bc519b2342a844cbf521123402936d26d1b12327c3cd8d691bd248a47e382f913fd3f1e6d18df7193e35a463285c71e9a298c7e349ff98ba08dc5728d130d96338c59c4de99bd236249048c9f1ad237dc81f89fea1d72e8487549ff93fe26d45bc49ff981a29ac3cd8bd913e208dc5098ae51a261b2c66c8aa11a16451c75150eba1d6419a8a3c707165a425c5e691469bd336249048c9f0f3635a46fb8d01065a08dc5728d130d963a8c6cbcda304521c1c7a68b2d24d62f347dd4d738e0e2b0460e8d73002549b66b48c9f1bee36249368bff17fa2cb479d8f4ca4db30346c48df724123e9c6b48c9f24da31448128cd91a1549b66068fa70f3649b47a68a63143233646858bc5204a365c0ed8b2d1a022b041968de8a1132ffc5fe8b2d1e9a42245154a199a7a28626cbcbcd24da365c7a64df793fe37da79acf35229a3a2468249ff9b12482464f8d6913fe42b46068a13037632ec70d8b2d06d62e92856d0ad0e0e2cb46068a1306d62e924ffcc0d1b1248245098d69197227fc596836b174946560058e331c5e30d48ca8ed693ff397466c8d0a9b13362490489ff1bfe2f5c7818d69219637449048d6913fe37fc5058bd71e0629a462d8def248e05b47224defa412327c6f78d6913fe37fc5eb8f0314d246a462d8cb90b8e46443268bdea1973d346a290ca9b1336246fb4c5b95e2409466c8d0aa353482464f8def2232357c3f588bb189627fc6ff8a6917ae3c0c6b491a915e2409466c8d0aa35334f46b48c9f1972)) (q (ReplayFast.packedGroup 6 0x32ec1508b5907ba38ba72eccdb1cba446c3838cdb209641b28acd11b13560dac7d08ca322b237fc88d89ab14262ef47a78bc4a2b33e848ac8f1520823c8c8388cdb223626ac91b88811855456688d89ab179a284c1b58edc999f139c6674f9388e2299c7c94ea38f363a8a5decbd11db9336e66d8fa119462ef46ff911b1a460ec47918eb7059a410486789ab1f420dac8e58f15029a45646fc85d30c9a43747d0911b1356348c1d8836b23963c5482090cf1e463adc8ac8df920e244ec6db50dda1ba409473984191a3e3cea6dbc64d189e174c88d814d059a39cc69f8db6a2b3446c4d5836b20c12b065458c130c923bf254ccf231532020487588e51ad92ef688d89ab19b6348c1d88f231d6e0dac7d08bbd1e2a284c5d24e219a460ec463f84890ada38825decbbd2236166c8208d230762433c4d5836b1582004c5d48f3b20c237e25ded11b20da12bc22d859b229a2ef446791589e773074627864d1cd545c66fc82b122e1456688d8fa11946348c1d8902521ba37fc2cd901920da410486789ab229e3c542578d09112e19346e691591bf1437680c9131135530ae6078fba99b73e8466d8c2b21ba3cec78a8ca32236425c52e8dff146247345e24f3ba452410486783b11a5216546bc911b13563e846518f3b1bfe44c488c86d3178a28cc84250dd99b6446c2e38fa11946425c6ff90dd146246445e291cd1e29437666d8fa1223641b452e8f150f72437252ed06d1466446c66d90971356318c52e4c2b99b63e8488d8c2b15e2446c4d58c631f42328c5098db319b6446c25a8c2b114e317459c8bef0ff22de25f7cae517de30bc7124db39bfe3d3c52e4af19e2a312c45d87b9247e437483650978f36425a615cc2b19b6446c578879b212d2bc666d911b15e236cc4d58a131f42328c7a78dfe966f45dc59b4af1a23626ac7d08ca315e24094898914f1bfe3cec78a50978b8e2b946558c2f1a7308a42e38e251a7130ae66d8d291856374c7d08ca3212e456c6ff8db3223626ac2e38f55212e41b480c83b1223626ac3698f7f237235227aacf5524b23c546808bcd0a62475a842d06d183a312c5738c511b6628746338c25223626ac84291b124063fec7fe8d4918fe32045f98bd51b0d456e836911b0b8e2b8c1148c511a72389661289e522ee389284bd11b13562bc48128bd114223b7488d836b135530ae66d8c2b212e30ac5198fa11946446c4d5915b18fe41fc79d911aa2b737fc52e915b18f5425e860909698573e84651911b185631fc5158c7f20fe456c63d4a2b9bfe28ac83f4c2ba12e446c69485951af2319c6d98a1d2405430657890251f42328c88d89ab218230ac6ff50979f42446c4d58bd913e2410478a909717fe284c606515b87aa11145e24c7b98fe446c4d590190762225c6a4800f18f63e84651915b178a409461d8dff14d243ac326845917bd425e7d08f1510aa425a83fcfa11e2a2ffc88d89ab179a377484b907e99b7446c4d58cdb15e240945e88a1106d63b72562c5c522422a1c6cb4cdb99b6446c6d98fa119462b146ff8d73029a42dc8368d290b2a37447868fa119462b146ff8d731b6634a46028f0d08e2336c6d98fa119462b146ff911b1ae61934627814d216e41b460e8d290b2a2e7479e8445247a4204679866b065a27ea602cdf9180a3e7c6e982cf1e9937466e88b9d1e7a111491e908119e63104335832d247e482a6e8d11b13563e846518dff1416374451f922918ee4242786ccdb223636cc7d08ca3158a37fc4d58d73029a286c85b906d183a34a42ca8f0d173a3cf4222923d210233cc620866b065a48fc9028fa119462b146ff8d731b6634a46468b1b149248a2902d20b1bf219344fdce7d0fd60c8c69f89fb14f639cc6be82cd07623c8c59b520b99b6446c0a6906d183a41048679229076229246be864d13f6482a85bccdb1f42328c6d98ac51bfe35cc643911b1356286c7868b9d1a52165479e923d19e63104836814d216e3e846518ac51bfe336c8368db32236174c90290531ba21e045ce8f3d14d21e3c5898e9ca16f48fc5249229163637e2786d11b13563e846518dff14162a2c6fa4d7394d229946b94b1b980a3e846518dff16363e7e2228f9f1a66008c8754a499f42328c5628dff1b6637443c08b9d1e7a29a45ef8a491d392c4e5248fcaa4e319ac3268e7c9637374c7e48f4c984f309c5a48b1a9e6340c48a491daa0133c8c8384e6f89421c1c73587eb1bce34fc7378ea8958b336c6948ac49ae73cf45ce4ac5a0da446c3838c5d18c63e845608ac51ae6004c1888c7f1752342456b8ec29ae7446c83691b10e0e2b8c62e8c6318a22afc7d0879b15822b146b986cb13ca06ec6f38c8107a2011418890091a263cc49388f1316263c4c88d89ab14262f648208c271e1a294454390751ba63d3453390b71de60ec45f48be71b0e3522589cf11136a0b348a6818d1d860f6c3268541162639446ac4fb58f1e34f49144d87801e361a66dcdb31f42446c4d58bd913e2410478a8cdb173a3cf45ff885514263032938cb531f6a49c266dcd2919b6446c4d58fa11e2a2f346d98c031bba446c2cd84a11356284c63f8c03179a42c40098d4d14ce45fa66dcfa11e2a36cc651911b135637fc66d8ef915a93b0e2cd84a11d8634e2749cbcd18063a4a602cc0518022b52710d0191c423732666cccd1a35) (ReplayFast.packedGroup 6 0x1a7c6f9803d1e2943b67d08d151a623c5446e90eca1eb43d47d08f23216649dc46e8eb6a4ef3e848598c8f1102433c89f90a31a2a38b48308fa31d723c8c4408c8f1732433c3c289d7229233bc61590eb00a236745bf8ae5012a19bc93b50f59b2e275c830513f950e29ac89f8a1d204e071c55c914921d529d68188a7521ea40628d2c9d720c143d64408c8f173243d45148a23234a319c8248a6b21462b0c58b8d151c8141264408c8f150e365c4eb9060a34b3e844408c8f150e42cc6cb89d720c13b0e7618dfe94eb29c45118a73206222046478a751b9a2e642e28c11143a396c52b8a6718fe02048ea91a518de428c8248a71191e29cc2e28e5b0102220469186a31a5a31fc7af8baf1e463e5c615846f1aa642e2824cd1b1f463d147189049173637fc6238e6e98232a1c2e28d96a34b3e845148a231a2a34c47a291a5209129d65388a751822218472b8be31d212a6654c914f172d3bd6685903119b216546e98d7918023bd491d8fcf08b22aec72589671eba2e5a91dc2a5045a48ec5cb4a1d950e29ac0798d969e2b3e8c7718f171e2a287469b8d4294432884513908e98871a7c7528c430d1e30b45c74a0d8912283287bceb921ee0ec46918e7ca1ef43dc56b8a3120d23ae45118f2320e23e8c68a90a31af216546948d231b8240c48698bb90fde11f4530800b06a232ec75789ab07d236d48f98ecf1a4e34b46308acb03a23a4c6664a619446434c5dc8f2320e228c48348ad721ee3ae47d18d152146464c53050d39d723e8c87b8d152146288c518906915ae3c8c8388b4b2326434c61a8eb91f4643dc68a90a314462b5c7919071232638cc4ee8ba90d8a2d2c5118a3120d22b5c87b8eb91f4634548518d790b2a37046948f2320e2464c86790bb236626ac6e68749001e494c8b88d26986b30d421f8ffea1a71b148694dc19e4641c48c98c491b9212246e08bb918aa43ea6e0cc491b8227746c28d251cc6283462b8ed2a1ef43dc69183b11e46288c8388ad7146241a488d8c9d1772178423e91151a4e229c3dc8a5324a6347c24e8e8122763cc2529d0f71a460ec47918a2320e2446c64e91151a4e2b5c3dc88a7146241a45dc847d0bc23abc2bf8e81229244ec8185115925a445288dd11b21ee348c1d88f23144641c46888b4d19322b5c21f8eb91f4628c48348a5317d6349c73c90f71a460ec47918a2320e234445a68c9914a62fac6938ad7146241a466b8a3120d22b5c87b8d2307623c8c51190711a222d3464c8a5317d6349c75c8fa324a63ea43f54cd79d5e21ec2bf843f114e1ee473d8b5b19ae328a73cc9ab1d5e1fac2bf88a70f7239e473d8b0d22763424818899117f2346a88dcbdb142a41d2651d05b1b992fae5ff892d1a6543de75c8e7d9a5216546bc8d151f452b5e56b8e7d07624064511822d1442285487b8beb17c6303273eceb91f4634546bc85951a4634a270dcc4511ba479256bca3120d23ae456b90a31af216546948fa31a460ec480c914f1a4e386c7d4800a95af3ae468a8fa2a2df345c6ff4adb95ba2b6c8b74ecb95d63b147658ad7183a39f26a9c991226e354c7395129a2523eaa76dd1771ef1486e58e921b1db5342e6858fa09533039454c4fa19f42328c88d89ab1d4637fc536902514622f146d48cdb22b20ec488d9025029a33c46728a93152a2a146478aa91c6a27745d4903b1e761ee45de4a85950a307457391b11ff635246408c151df92a4e6728cf1204a2a4c88d9025029a336c623923e952748a48758aa520f22a4a6d4cf151436472a672d02514622f147d08ca31d4637fc536911b1356282c34d8a3e99e3336c88d915907623e846518ea31bfe40945188bc5029a30746788c4702c21b142438ce5207636a479d8e331b1631fc4cf87b91a92323c7278ce1154648e48ac83b11a4634a42ca8da318222e747298cf2a473397434d8781087a3982729cbfb0e82394a812d0251f42328c7518dff223626ac91c8f1520da336c70d89dd17520d447d08ca31d4637fc88d89ab204a44c425783e9029a494c8a68b79245139766fc8d77098a48a2508d22920c237e2751d11b0b3626ac75190251422336c83681671f42397478a879b22b20ec458e8ae51d521b2c4f280130376379c7998d4d19762eb46618c31186630d46249177246e32c44d58a11179a422c14a8d4f19022d7c7748f1300ee3f9291bcd49197a48dc03b8cfea46f06dc91b4cbd898a0f747894fe5954a2ef2751d11b0b3628c45e28ae31f42397478a8cdb22b20ec458e911b13563a8c36589e50376379c65d8fe522362b8c75181bb19761b2c65e89e514622f147d08e5d1e2a1e6c66d915907622c74640904122362b8c75181bb1bce1e6c66d904b22362b8c75186cb197a1e6c8ac83b1166246545a28b4318ee18c46be810f18e946563bd9052a097412c8ca8c7719021b2c65e81bb22b20ec466d911b16be2d645528b6516c6186c5de86311afa043c7565041a0822d0c5a28b4f16a645dc6188e33191e290c0728e4b19060a7c8f48d7c94871dec54950419902379c0dd8a31178a3e8472e8f1522b20ec466d904b2082323c5af8b59154a186c5de8a4301de33a46a44fe59fca30cc61c8c211c66372c8bb8d49191e3c4c7a084c5001e48dc072848501de17147265237a45241846fc50419bce465466d4bbda45237e48a490eaa097))) (q (q (ReplayFast.packedGroup 6 0x331469e90cf215e11c41ba8d1b150247f2857cd3d219e33148578be517fa346c7dd9016a15f3e8450e85950f1e40642448d3d219e42bc6d08d23076228b486750af9a522a1c6368cc52166302479190af17b2284c77b8f891c12331485789ef187a3ef2704ce091a363d147188eb7059a41741b58dcd23aa0a540b68ec2943b3e846628d791a6211c461e4bcb950e409c6cb8bcb1f8939267248e2b87aa2e5a662ccc51c5640c44408a1d13ae4182662cd0b198a3cf44fb8e2b2062399c4538f5f1e463adc46e8cf719f21064440906120ba31bc6e683a91ce127de7159031198a12d44c8866f13ee1b4c92f90bb1102418461589d721fa287450349f79e463adc4fb887b1a1638ac8188f5f1cce3314440906120ba31bc4eb8a1d1e7a373485383a90a5a30cc79449f78cde264425a89f721523ea487b8f15220629b451f4e2b9f0e38aa633c531172d38ae7af8f2322c63ada7c3cf5f1cce31347c34e679ebe29cc80c8cc51cce357c3688e2b1a52319c8518d151d8e44846678c4d1e42433c71090169d8f331463390a31a2a38ac6948f2314e6399c80c85c51abe1b441ae8d130da632c45608eb711ba3b1c7918eb71a5229cc4408a81206247f46268f2123b61934710856d18aa26ac6118c729d8f33bc82e8c891b9a2b7c14a8ec715de31342b68f2095df40c461589ab202e3c248ed8aef0c22431a841d0eb01ca35b2633ce2b1a523c8c5398e67203217146af86d10da6319c5358c111582220475b9031189a3c8463f864d1c4215b484189ab1846476c62a8c729c57342c73390190b8a1b4c7158cc519b216546e98d7918ce29ac68a8d9d18222f6c5608a0f09722a0483a916923fa404477d4c678f1e40626cecd0b1b3a342c2ca8d791a2a331466c8dd3203217146338c5d24761e3c5358c13182245a454090eb23fa433a6cec5951af234547d18eb9198a33646e990191cce17143698a7318ce37fc6ce8e311f4e40248678ac120ee327487583d1169646ec77a4e679cce42f480c8cc51b2a34548518bb3226e385c79191631d6d385e8188e171bfe340c5fa845114d63f326cad019226a36547a29009219e2a64818916317c1399e791866f19ee237475b51fda3aa284c80b5055a1761b147194c139826415251fca251f463ae451f4bfba4be2fea662ccc523fa31147918e67227e3c8c3698d5f00162aac57e8f129ccf458c75b4bfb9aba2bb478551fd9e4623ac75b4cc5a06222046628c2b135533168188881185633145a58aa31e463adc8188c0f188a44fc58e8c2520c23d7c70d914b0da635747848aed170647f44f08dcca3fb342c4408d2923fa16548678cf321d62fec4b185cd1ccd33166628f231d6e44fc7af8ca69e7f140443f8f3e9f0f12247c34a3fa20605b45078e49147e35d25f9c3bf1b753c867918eb71bc2398c2a88c551989365689b91351e2928664968b96a227074c8894d758c2a2e5a539cfa1227e29cc80c8d751e463adc53a88eb189a429c6478a870b8a28646cb8a6b158229d43698d5f1b2a342c7918c8f150e171450c8d9714d633bc644905d15823adc53a8f211f7640248ed8bf321fe2d7c79e8dcd052a3b1c6a74d95935642ec92f8d9523b642d488b8e2d214935d68598c8f14323042539ca7504760acc662513f94ea43fc88b90089b2b29d46268c2518a62d2c5ad8d5d15da3c2250ccd0b1f423c8c75b8a75190e2a0450c8a5714d6365462985af16962d6c79e90b3184a313485386d319f2357420c8aed1e1226ac16684b5227d28666858a811e4611c46438c8f1582171475b8a8714ea49b46448a1914e6342c7d08a19191e3c8c2e28a8724da32245408471190e2b0475b8a7514263c846ca90cf0b5e43ac79e90a300a22dfc698887f09b6388462690a711ba1b4c1ae8d5f19f23cfc6a984190f4235d48de8bf724be3e92539c9ab14e6402486791db21fe43ac6298b4b1e7a38b40288b7f1a7621fc6128c4d214e2374369835d1e7e35743d08f0915d22fda50ccc8f150e2a042388c8715822f6c6048a091432284c7909075219e43ac8b4900b1c2128666478f230b8a2a1c9368c891d6e29d453990cf21d62ae40289169143233441168bf117ea423c68a8d1b1af22ecc85388dd0b2a1e841ae8f3f1a5221fc5bf4a7393563c8c2e28eb714ea323c5398a71202e420c8ea8e4b1a3631fc04f8a0f189a42e44c88e6b132229d46268c251e463adc6298b4b1f52429c3f586d31aa22bac6ae8ec49cd733142a88e6b1abe3c6451c4e6b8fd61b447358b851d15306666c8d0a943f287c79183b11a4634a250fc5951af127ce4f98d290b2927ce5128d791a29289651289f3143e423a4fbc9f713e6306287bd0f71c7138ae71589f1135627f47844da1a3d63682510c9f114413c865098a7506d647546ca85c5047640626a6cdc90026353489fce211ce529d6818888114ea44fc61591fca27f342c8678a751a5216546bc8d151f463ae48188881191e2a1c5cc913f1e7a3c84637878513ae45246778d97185643ac5338d3b1b3a2ac46228f5f094219bc6f68c7f225129d68188881191e29d454390f5150e433c8048d231102323c79091931f821e144eb9019229233bc6cb8c0f20ba30ac8758c8900a22adc5338dcd13562ac45bf8e5b1cce21fc04086a317e22fec69690ed17660fbc6f984e11ebe3b548f24df39a36) (ReplayFast.packedGroup 6 0x165462490551a2e37fc5328fd91f922f945f18a0b175628045078fb113ae38fa505ca0b06d63b72700cbab140238fa7b8cc4919ea33cc7dc800b0d8a27747b88e011a4a2e046f08f0915ba3632691cd231cf9440e4f99102945f348c517527d9a4649f279ecd231e7a342a8f0d1e11a1540466d09010a01b368480650019b424002636cc6d1a9138664f98e189a53348c6944fa19a623e8281bcd23206d35f66368d7c975736844f98baa99e733cc6854ee59b4227cc7724cf599ea342a5aecd231f4234a42ca8d791a61329e7d08d23198a2c746948595194e321c5ae8fa11a46329c6438cc51a5216546248d811af2186c6988e7519aa43f26c0cd231892321c694859520aa36048a58c49163a2b94676917ca297348c5408a7b190e312487b8d290b2a415468b8dff1a4631b44f98da11892452c694859520aa2c7489b90311e2a35248e58bcf1756317c6bc8d1496bb2dd46bc8b4f1a6230946228b5d191e39746de8d171f2e29f446e90a70da60d74663801324da344c6478c8915be2b047848c671aed49b69368dff0cde309456d8f0915da2d6c6098d7696bb31145a78b75190e3e5c8538d5f001645f2936ca6d0d3649b2633cb5b15d9317e6918d0b1a5216546798c5f0c2a319a87ecd231a52165468b8dff150244dc78a91cb1af2345487e4ca79f42348c6628d290b2a329c6bc8d31184a31145ae8d23188a323c69485951cea345c5cc8dff10ce31b433e90ff0c3616bc8338c45184a323c2e28ac119de325464c80511afa025434b8ea71db23e5c67c90a696bb2dd45a78f971c3636f458e86d316ba39745a68c131aed2d765ae9100994f3e846918cc51a5216546538d231a52165462490551b02219c6368a7b1892415458e905d1a9231648b1917c994f2dd46bc8d31169e329c0bc8f9696bb2d745ad8bfa9cbb37e472e8aa3245136f685d81670d8a36f2551caa307ba4402833d05324522cc48334ea795ca2c748bb89e51d4d329e5a78c4516ea3e5c65390a722021b4c636905d198235225a7cb4f16a644028b1cc250016458c3625031984a31642b68e630da2144c8b1cd5f17f6458c8184edb80163b6c3624f159a4634a42ca8f6b1e2933565728c25189219bc7d58cd515d2486a676cc2500161b146768d5f22ee458c7bc4ced969233b289bc867184a312458e91370c9a26443698d5f1aa2354c3f5800b1d962dac6ae8b41169632745a58b491682264455e832311da3c44789846f02f22cf459f913706ba344c648868f1fc2342264ec6d3226e05e443390531f2e32748cb8b749ed735e468a4cc5998a11c47b54ff39a222d4c7f98c989bc3398c6f08c5518ae3c4c2a88f789ed733146438f6b1f42348c6628c871a5216540b38d791a6231146758d5f001637c27b5cd231a5216547b58d811abe48ba779ca67150e3bca662c9ab14260dac7dd8bed1db940c65a08f78a03f002c8be4ad39a4634a42ca8ad3203e345a4f9cd2313e536866d08d239a4631b61d88c6d206233145c18a751e8a2fe468d4a759f422e0c6369031110229d466290cf21d62e6485991a51a62346c6bc8a251f462a642ca8eb915ce42a4694910309423db46748f15182e373254ccb8321ee31b48188881219e43ac5cc8a25220612845728a75198a3db478a8a99182e406469d8c6d206222046154d3b9a7612845728c6d14ea0a541d4852d20ae39ec24e86ef1b0a3c147178b4b177134ee6e68d290b2a2fe469d50b39f4231b4818888121d62a1c66290b31b2e275c83051a5950e31b4818888114ce46946cb4b83935631b48188881185543ae63690310d4e17348754cc197063302636cc6d227e428c80490191f4233146988a6708e234542e28a871822333c8678a77202d44fe89f856d198a288468a8d1b1af211c42ca905d230528867d090092032304c3268c7f198a28848a789ab14260dac7108f931a523d0a8a7cf151e8a453c8678b97199e420a89fcc49227e372479080071b0a44fc71950099f4231b466290091a62428c624913f0912372479080071b0a38ca804d00906d6299c2388a83142637d2804cd0b135612246369009227e12246248dc91e42001c6c28b6aa013428c79e8d151b92405c804913b1a7a3c842898cb108e235046018f151b222b1a69ecbf11a8138ae2228e2a98db37247d08a8718da33148598c091a7a409c7d091fd198a11c468d8d3d18da42cc5ed8a81200e28547d08d3d08e247f45ed8a81200e40245f08a1d0b2a331468d8b770912433c6988d29150e29cc63690b317e22fd45ff8f211766405428981a10d3e1e846588f3f1b222dfc6e6886f222649b402890ea942b29048478a151a7a11c48fe8bdb1502401c4d58a7f18e228742ca8cc51a362ddc4538c851f463ae45128a211a5232348b48a3707aa24b451d9103202a2a44627830d1b7145a67d090cf18da33148599169181a417c8755027a04e365c42c89d710de2f6c93d8fb1141240045f280bd1f8a2ae47ee50079f42331468d8a25144231b48598a1320ea401c8088bd1142629045f18ede97a33b945e88ede96ef3e848678a2514422a1c6368cc52166302480c8bdb182643ac8b48b77045a423c7728a1319bd47f666284711a3628742ca8d2923fa331468d9017142638c47a28a2914463c8c75b82cd06d647540b68b231bfe35348c351fda032171454091fc9a7b)) (q (ReplayFast.packedGroup 6 0x3b32579caf515e628c45438c0f1a521654625925f0da62e246918d791d7234545b88b97247a33cc12a91e49e1f34a47878b96945f2bcc5178e190b2a306c75c4ef9981e2a1c77c89ab1a5216546bc8fa10b8e446462591911abe30945358a31150e2ebc3f589ab14262f6460e8ee5202241d2612cc0f150e31446128ae714262f6483385c50f1e41d4528900d24820dac5608aa523aa32b260ecc0f150e053460e8d290b2a3cea7dacfb5150d3cee79d8c0117ea2dd49388cf29e772a1c6078a411a223cec5ba4ef994622a1c4d58d290b2a306c6bc8d151f423be45188a87181e26ac69485951af2345482d8c6d1d7e2f346ff901b10aa475c679925923721b4a77ccf17208a3be46ff4c0998122a1e5438d231d712a1e6078a8723ea38f49398bab1a52165479e8cf314ce44b2939cc0f150e42a482d8ce918d92a1e79e89ab14262a1c533836b24e53cf679e8b5d23ea303c92f86d31c362bcc57a8c0f1eca3b145448c27168e29ec76951f5981e49f48fa4f3d9e7a3b446078c5117ba2b9c8ee8b8d184a26ac6948595096a31e43698cf922ee106454b8f1102f20b347398c7f239635e468a51cb9a52165460d91cb14da2f346fc8c071bb937e66fc9229182644840728d6d205d29b678b8dff14da05b450d8a1122423a743c08a4b1cc1472e518901b208a37fc1b591ca9e2329ec7884a9798f21b4c65e8a969da334a42ca8d791f41309e6078c5115ce309c7688b411da528c65188c0e95e72bcc6074c5198a2303a57acaf5181f303c5fc8ca6981f329c60780f3194e303c545888120c229ac5834d11804605d46884c0f96ba3cf46538c0f14f640d45698ae51afa404c6478ca70cde12846228c0f110241844378cef18de1e14028910d1a222e845e990d522523c5463f8c071d21404e33784a115a631146128ca72026331c6658f151c363eac8298c070102321c4328e90a06b40d46478b98a06b40d4622901f20aa43dc81b8ca71516303c5ed8d290b2a22040b68a6d1f7638745568d791df634548088a5f14de3d3c8474b99994e303c4408fbb173226ac87b501f994e26ac80f8c2b1abe321c9174ae5812a2b946228b1d184a19bc6558bf311ba279459b81ba9a233b0468850d5988a4352663cae5163a1b4c6af8cf9198e45dc00580131f7242ac6dd8ed911c2485a527ca4f14263bca653cd29194e30646e98bed08e2298c5fe8fd6a003298c5fe8a4f20ea400405e847117952fb66538bed1c922d747158d291832374c5a78c4d1a5230646e98c43191e29ac6894b4f96ea2d3c5e98d329c5734a46538e491832374c5ae8bed191e43dc5348d290b2a35e468a8e2b1f9a3f2c5f88bf518d633cc12a91e50da636ac1ae50d58fb6354486a4d139a5216546bc8d1514323c543ed8d5094332ffc50c8fcc9887219c6214dab9b56344c5c092791e1135466af8cc71aa21fac0098bbe9c932fb47248ca71dba3cf45ba8b4f157e2af489a86d306ba3c2c2e384b516c544d65e991349dbb3cf455e8abf189a3b743698f0b06ba171c25a8b6387d2344c4d58a1317b241d452883db046e2d8c5858f349dbb171c8f24e499a5216546bc8fa097db329c6948bed18322d746e98e491dba219c6949127194e30646e98d290b2a35e468a8ff3189a40cc6af8cc71aa21fac00990bd19e62fd450f8a191e2a1f6c5df4edd96ea2d3c5e98b5d1a6734a42ca8d791a2a34cc78a8c4b0fb643546af8cc71aa21fac0098bbe9a6729ac5ff8a191a663b747e64c43989a19bc7d550bd9abe1b441ae8dab0da6313485e8c42943f29ac6888d33143e3f32819c66f1f55286642a8a18977f2efc8198ec4943f074c760512790ce329c8938d15143e37647cb5127a24e357c368835d1e6e344c36990bb15ca31346128d291832374c5358c57168e2d0c5988b5317c645dc61b8e631cca1e346bf82550e2a31ac8bd8fc5244a2ffc83382e71e29315e7cb8dd995ca313446e866f09423762893cc4d0cde3eaa8bdcc4d1f9645ec3c78f1520ce1f6c86a8d5f0fd61b4417391269c932fb487b816d1a52329c60c8dd321ee16546bc8d15206a29a47a78e48a17b313461290bd0da6357c3688c56a1ef43dc69485951bfe345c78f8efea06b43dc69485951426283c81a916e98873c443d08c431d3d315e85d8c5716923a945fd8c531e252f8e4008be297db34a42ca8bed150233145f64a819af23e842e389ab194e3cf45ba8b4f1f2e34a42ca8d791a2a2a046438bd9157e2af4509909319ee0b34369835d1e16344c83a83e914a23ce45858236998b29ec6438abf157a331483786d31e160fa48378d5f0da20d7468986d30b8e31349328f1120f62c2c874507ba4ca24d483d8b3b1d3f3a7c7894cc59a5216546bc8fa09dbb074c8174bed9356284c1b58fbb17da3b725f1c1d31741329e6538be3198a11c472e8a6715893316653847121ee34a42ca8d791a2a329c6628c032026440a601cf1518063502809cae52025440e545910314ca283c7ec8fc917ca3fd47dd89d71c012f8e6538be3191e11c433e90ff14ce30448334be3994e33142388be2974b284c5d24be394f62f8c87b8d290b2a2f2478a8c031fb63f24632905d15ca295c636856d174a2eac4088c4920aa2c7467a8f711f72174c1a88edb185247825d2c36b17492f266248bc9061a193400589dd17522d425f1d0f71a52) (q (ReplayFast.packedGroup 4 0x419e57a8a3114c6323c833878f150d419e8338801150d419e83380f3150d419e83381d3150d419e833902f05f2303c2448e7a95eb28c457a8a0f150e2ff47664a3194623c3a57aca2f15e934466888a8694c72a1c5fe8a631481303e3bd8c0e9cf739ec854857e95eb28c457a8b88a15328c48548c0e94632ff45438a311812298c77c89ab1a522ebc7f98a411dca40445274ff3950e34a46888b751f6a323c7f989ab1df22a1c607877b15ce30f482d8c8718da308467491b90dc631647f38a7b1ef2144c7b08d63240d34a677c8a87135634a450990009a532a1c6078d290b3612846478be30f1e200407981d320ce40bc3bd848914f646ac73d8c950afe082c4518c991ef234946c48a0c9a53303c4d58d290b2a35e468a8c1b23622d7260dca3117fa2a1c5098d290b2a306c5d290451e2e3b346ff4b5da0b631b2531cef914c62a1a5fecef917fa2a1a77ccef916ba3be4694859518a235e47d04b5d96ba2a1c6258f1517fe3c3c42a8a1f181e2a1c92f89e518963c545718d290b2a35e468a90670f1e29ac50c4ae3981e2b8c17c866f17453c3e5188f0e9897303c92f86d321521fac2ea8c4b1bc61f6c12a902298a3303c6288ae31a713be677c8b5d15ea28c45438d290b2a2bcc5c48d23145e35e47718a691a2a2ffc5cb90e710b2) (ReplayFast.packedGroup 0 0xa3114c63ed48338a3114c634445ba8af5191e0be460784891cf5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002200040180050000000000020460000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002200040180050000000000020460000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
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
  exact peel_all [8,34,46,58,66,77,101,102,106,113,160,162,175,176,186,201,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b56,b80,b81,b87,b88,b93,b100,b102,b120,b121]) rfl
