import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4473337)) (leaf 29140078370853)) (.fork (leaf 58384665) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 42817151055) (leaf 58039191)) (leaf 96218475782191)) (.fork (leaf 4227417) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 822053844696854088489839919116)) (leaf 114908697059469)) (.fork (leaf 1079557465668652625655670014100) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 4538779) (leaf 657)) (leaf 673482905652448238364382052360)) (.fork (leaf 4440461) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 53286355050)) (leaf 66526426865737)) (.fork (leaf 141304358985951) (leaf 4571545))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 70927023824991)) (leaf 139104127393965)) (.fork (leaf 48856629288) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 141303956119769)) (leaf 58383297)) (.fork (leaf 123709890896077) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 44535523156041) (leaf 742796666782183246296282071052)) (.fork (leaf 4309317) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 57072417)) (leaf 58384717)) (.fork (leaf 105014032031895) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 54696447) (leaf 140203907735783)) (leaf 4473301)) (.fork (leaf 132506789388457) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 96211495673871)) (leaf 469282267927)) (.fork (leaf 124805644050563) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4555257)) (leaf 827006209390692394298373619726)) (.fork (leaf 80823433846787) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4227369)) (leaf 1084509830362490931464203714614)) (.fork (leaf 464852542219) (leaf 4407751))) (.fork (.fork (.fork (leaf 4587983) (leaf 4260113)) (leaf 4522389)) (.fork (leaf 4325725) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 134705544192197)) (leaf 55056939)) (.fork (leaf 130303739076653) (leaf 141304224751857))) (.fork (.fork (leaf 4227361) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320841240) (leaf 30239321546759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 124807791796355)) (leaf 1015176725534081272640691126410)) (.fork (leaf 47834058006599) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4456841)) (leaf 671)) (.fork (leaf 62127843385361) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 461630923525)) (leaf 121510330736837)) (.fork (leaf 4407767) (leaf 4522489))) (.fork (.fork (.fork (leaf 58384741) (leaf 112705378295877)) (leaf 4325657)) (.fork (leaf 635) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 119311307448473)) (leaf 58006419)) (.fork (leaf 55528894341157) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4489631)) (leaf 732911280207620468745741565960)) (.fork (leaf 130) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 1247920940039705221737177874552)) (leaf 53942691)) (.fork (leaf 464449839883) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 467805692693)) (.fork (leaf 35736342732817) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 45099130993)) (leaf 98416693764227)) (.fork (leaf 673482905652448238364382035976) (leaf 4243789))) (.fork (.fork (.fork (leaf 4588005) (leaf 54843921)) (leaf 970605442699177659059233914888)) (.fork (leaf 99517816021045) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4571575)) (leaf 673482905652376172523805573128)) (.fork (leaf 53823291506) (leaf 4505999))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 132507191861423)) (.fork (leaf 792339658304644129070137081888) (leaf 141303419314385))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4555237)) (leaf 136904298930377)) (.fork (leaf 58384725) (leaf 442032743119))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 53332287348761)) (leaf 122606218076311)) (.fork (leaf 4506055) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 812149115899509319876720754696)) (leaf 4596271)) (.fork (leaf 631) (leaf 56335047))) (.fork (.fork (leaf 56548065) (leaf 4235779)) (.fork (leaf 141304358985975) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 95110776004621)) (leaf 68725718556749)) (.fork (leaf 4243837) (leaf 4440451))) (.fork (.fork (.fork (leaf 4506097) (leaf 43433863536647)) (leaf 132506789159081)) (.fork (leaf 4260169) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 136903762043093)) (leaf 58384685)) (.fork (leaf 4374789) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 473711993635)) (leaf 54335955)) (.fork (leaf 4424149) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 66524279136309)) (leaf 4260193)) (.fork (leaf 457201197817) (leaf 133))) (.fork (.fork (.fork (leaf 57285435) (leaf 110512261243017)) (leaf 46440415236)) (.fork (leaf 935920755438411884356153589818) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 1109271653573455062323789299776)) (leaf 55958169)) (.fork (leaf 136904298930329) (leaf 55417431))) (.fork (.fork (leaf 4440533) (leaf 5021748)) (.fork (leaf 4522421) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 1163730740281207899548793618518)) (leaf 70926889607285)) (.fork (leaf 141304224751841) (leaf 4522461))) (.fork (.fork (.fork (leaf 58384681) (leaf 4309347)) (leaf 25839664226311)) (.fork (leaf 655) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 15971647750865510403)) (leaf 4358529)) (.fork (leaf 4489725) (leaf 4342033))) (.fork (.fork (leaf 40132468775) (leaf 38655893521)) (.fork (leaf 132507057627309) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4440571)) (leaf 114912455172233)) (.fork (leaf 137997233119323) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 732911281978543932467369508872)) (leaf 1178595087991454503742496538716)) (.fork (leaf 48934106505241) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 35736342732825)) (leaf 250)) (.fork (leaf 4424133) (leaf 120406925860891))) (.fork (.fork (leaf 107211712913411) (leaf 96217938927759)) (.fork (leaf 4407759) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 40266702889)) (leaf 54876693)) (.fork (leaf 623) (leaf 4374825))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 53332555702301)) (leaf 140204444672231)) (.fork (leaf 53332287348809) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 127005338443943)) (leaf 629)) (.fork (leaf 69823216672815) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4456849)) (leaf 4522391)) (.fork (leaf 68727329169461) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 87421577420827)) (leaf 693292364427837485998026178568)) (.fork (leaf 4473267) (leaf 478410187567))) (.fork (.fork (.fork (leaf 56367819) (leaf 99517815234611)) (leaf 72018749874179)) (.fork (leaf 4555201) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 68727732084829)) (leaf 4571547)) (.fork (leaf 4325697) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 31339772813353) (leaf 4456919)) (.fork (leaf 141304358772929) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 76424849481731)) (leaf 52822711)) (.fork (leaf 44535388905489) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 42145980485) (leaf 58384705)) (leaf 4358451)) (.fork (leaf 59928820162629) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 139104664461493)) (leaf 114912858317001)) (.fork (leaf 31339638497305) (leaf 58384657))) (.fork (.fork (leaf 119307280507017) (leaf 127008828055651)) (.fork (leaf 72019286728707) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 1178586625400023222798062420060)) (leaf 45631544647683)) (.fork (leaf 95115071037453) (leaf 39192829977))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 136904835899561)) (leaf 35737416605713)) (.fork (leaf 871577492225609516479488393248) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 46173003905)) (leaf 599)) (.fork (leaf 713101823203226734181224742928) (leaf 125906229502117))) (.fork (.fork (leaf 7194383321030331514884) (leaf 1005262323854377006304043515926)) (.fork (leaf 4456887) (leaf 55531042054213))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 26)) (leaf 827006209981051255601953816590)) (.fork (leaf 1252872095844639916863203786938) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 693292363247137775041065943048)) (leaf 4489727)) (.fork (leaf 18143888236565) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 141304224686305)) (leaf 114912724066449)) (.fork (leaf 132507192107241) (leaf 4243813))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 980510172086854270676569718796)) (leaf 5218911)) (.fork (leaf 1059748007188411278803332268172) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 55630449)) (leaf 70926620958785)) (.fork (leaf 132506789404841) (leaf 4227345))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 633)) (leaf 463241732871)) (.fork (leaf 55073325) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4522395)) (leaf 85214231765019)) (.fork (leaf 53332555767837) (leaf 4440549))) (.fork (.fork (leaf 139105067245789) (leaf 117110136316053)) (.fork (leaf 55401045) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 131403384938543)) (leaf 95111849811981)) (.fork (leaf 21441483431939) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 464584073995)) (leaf 118209782210711)) (.fork (leaf 458543538941) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4342041)) (leaf 851768033450251791294591041608)) (.fork (leaf 4235779) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 4538769) (leaf 58384767)) (leaf 4522419)) (.fork (leaf 1129071441495703231432567619656) (leaf 100617327796375))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4325753)) (leaf 35737953542169)) (.fork (leaf 64328477483107) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4407695)) (leaf 24740957888517)) (.fork (leaf 138003407855771) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 4571533) (leaf 5021876)) (leaf 4456953)) (.fork (leaf 1158785629363652716749034520660) (leaf 4587991))) (.fork (.fork (leaf 67626206978075) (leaf 4342113)) (.fork (leaf 5014110) (leaf 99517816152117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 85222151577731)) (leaf 46732801122309)) (.fork (leaf 453979579121) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4292893) (leaf 69827109511223)) (leaf 54122937)) (.fork (leaf 58399683) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 445120127705)) (leaf 47833655336967)) (.fork (leaf 56187573) (leaf 58384765))) (.fork (.fork (.fork (leaf 4571561) (leaf 4489665)) (leaf 15976151900248694787)) (.fork (leaf 970605443289509498214958530568) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4243741)) (leaf 4587989)) (.fork (leaf 136905641205941) (leaf 4522487))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4276569)) (leaf 4301323)) (.fork (leaf 140204713140347) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 72018481422339)) (leaf 99513654485013)) (.fork (leaf 4522431) (leaf 53328528777233))) (.fork (.fork (leaf 53332690051161) (leaf 141304358969537)) (.fork (leaf 132507192074449) (leaf 891386950410734484999266664520))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 443375084243)) (leaf 40669405231)) (.fork (leaf 70927023349823) (leaf 4555183))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 137997098901595)) (leaf 4456945)) (.fork (leaf 583) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 85221748859011)) (leaf 985462536780692576485103419406)) (.fork (leaf 1005271995260933923337441165334) (leaf 132506252353743))) (.fork (.fork (leaf 70926889525313) (leaf 57731139264581)) (.fork (leaf 732911281978543928618877485064) (leaf 648721082183211673325238550535))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 42334217674757)) (leaf 4325661)) (.fork (leaf 4276565) (leaf 57826173))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 70926889590881)) (leaf 1064700371882249584611865968782)) (.fork (leaf 458812007165) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 106115557138605)) (leaf 452368769771)) (.fork (leaf 110511187435657) (leaf 54319569))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 57731139051561)) (.fork (leaf 136905372803303) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4358523)) (leaf 4587977)) (.fork (leaf 1119166711812874212685653246020) (leaf 4473289))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 66524279119897)) (leaf 136901614280857)) (.fork (leaf 132505178595533) (leaf 4538761)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 16084304263614980227)) (leaf 1158785629363639204299945443412)) (.fork (leaf 141304358969569) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4424185) (leaf 585)) (leaf 476799378221)) (.fork (leaf 52883652708) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4489713)) (leaf 443509318355)) (.fork (leaf 647) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4407727) (leaf 112713163448397)) (leaf 4522465)) (.fork (leaf 4424105) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 46734412161093)) (leaf 653)) (.fork (leaf 4374813) (leaf 41743278143))) (.fork (.fork (leaf 4587973) (leaf 139103053717709)) (.fork (leaf 767577834835439090877182820374) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 136904835670185)) (leaf 44535388905541)) (.fork (leaf 1010214688548219814063071363096) (leaf 53401953))) (.fork (.fork (.fork (leaf 4325757) (leaf 4374849)) (leaf 31339772813337)) (.fork (leaf 53959077) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 457335431929)) (leaf 4473241)) (.fork (leaf 693292364427837485998026178580) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 112706183635021) (leaf 4538755)) (.fork (leaf 4309265) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4342039)) (leaf 4530727)) (.fork (leaf 1247920940039705221736103870584) (leaf 44025258081))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 931005867666333557036501762104)) (leaf 35736342700049)) (.fork (leaf 1163737994057491022556762914902) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 141304358904033)) (leaf 1153833264669796396540917596242)) (.fork (leaf 118208171548823) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 475322802985)) (.fork (leaf 99517413531813) (leaf 4506059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 139103322218709)) (leaf 48934106603603)) (.fork (leaf 53205321) (leaf 58384695))) (.fork (.fork (.fork (leaf 4227393) (leaf 4465183)) (leaf 4440493)) (.fork (leaf 85214097530891) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 53332287348821)) (leaf 436126442177)) (.fork (leaf 44535523123217) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4391269) (leaf 140204577906811)) (leaf 43488321625)) (.fork (leaf 4538783) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 46574649350)) (leaf 4407783)) (.fork (leaf 140203907735727) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 132507057823917)) (leaf 4268551)) (.fork (leaf 4506001) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 125908377215173)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4358441) (leaf 57252663))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 114912455614601)) (.fork (leaf 68726792233005) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 1257824460501553204927940493436)) (leaf 4309253)) (.fork (leaf 100617059377319) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 435992208065) (leaf 34637770743847)) (leaf 89620063739907)) (.fork (leaf 30238247673863) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 577)) (leaf 4407799)) (.fork (leaf 128106594902153) (leaf 121510599237781))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1247920940039705221737177612408)) (.fork (leaf 940910596906454227163330347068) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 53328528744465)) (leaf 4260161)) (.fork (leaf 70926889607261) (leaf 4587993))) (.fork (.fork (.fork (leaf 4571523) (leaf 106115288703129)) (leaf 4506089)) (.fork (leaf 35738356211759) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 53331750412305)) (leaf 18144022437905)) (.fork (leaf 4407711) (leaf 96210421866511))) (.fork (.fork (leaf 54663675) (leaf 43085619283)) (.fork (leaf 4505993) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1049828770395719859609753681960)) (leaf 4506061)) (.fork (leaf 130303739125805) (leaf 53746059))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4268551)) (leaf 53332287332425)) (.fork (leaf 141303956250817) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 469148033815)) (leaf 4276521)) (.fork (leaf 53008689) (leaf 4456897))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 33538661785629)) (leaf 106115691372703)) (.fork (leaf 473846227747) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 127008828350631)) (leaf 4588031)) (.fork (leaf 4276505) (leaf 56498907))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 135805726941411)) (leaf 87421577486363)) (.fork (leaf 46734143692805) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4563499)) (leaf 4399639)) (.fork (leaf 4588017) (leaf 51272843340))) (.fork (.fork (leaf 4588021) (leaf 125907840344261)) (.fork (leaf 4424165) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4243717)) (leaf 98)) (.fork (leaf 469013799703) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4260137) (leaf 120406926254107)) (leaf 69827243728959)) (.fork (leaf 119307280507029) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 70927023808609)) (leaf 39035280089091)) (.fork (leaf 58022805) (leaf 51129237069837))) (.fork (.fork (.fork (leaf 4506083) (leaf 4473257)) (leaf 136905641074869)) (.fork (leaf 51129237069845) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 123709085556937)) (leaf 639)) (.fork (leaf 99515801968661) (leaf 4227433))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 140200551833759)) (leaf 55433817)) (.fork (leaf 4276533) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 4440501)) (leaf 1148876064014398190837610709072)) (.fork (leaf 4588027) (leaf 26941055115281))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 460288582399)) (.fork (leaf 139100905971885) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 50064736314)) (leaf 464718308107)) (.fork (leaf 4473317) (leaf 4276579))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 53762445)) (leaf 4505997)) (.fork (leaf 4473335) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 673482905652448238364382052364)) (leaf 51944013910)) (.fork (leaf 128107132035271) (leaf 4456873))) (.fork (.fork (.fork (leaf 122) (leaf 56924943)) (leaf 1124119076506712518494186946630)) (.fork (leaf 35737953558581) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 107212249784323)) (leaf 4440573)) (.fork (leaf 827006209980988204657079271438) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4309357) (leaf 4571567)) (leaf 132505178595473)) (.fork (leaf 4555177) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 58384737)) (leaf 134705544077493)) (.fork (leaf 29138736029701) (leaf 53188935))) (.fork (.fork (leaf 55614063) (leaf 66526963769417)) (.fork (leaf 822053845287203943693542785036) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4538765)) (leaf 134702322458677)) (.fork (leaf 106115691372719) (leaf 4456863))) (.fork (.fork (.fork (leaf 55450203) (leaf 132506252353737)) (leaf 53582199)) (.fork (leaf 861672762837928402911926845516) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 649)) (leaf 140200686117039)) (.fork (leaf 4473319) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4456959) (leaf 1109271653573446052925511303232)) (.fork (leaf 54532587) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 454113813233)) (leaf 955748349207967563039883952259)) (.fork (leaf 44) (leaf 4440565))) (.fork (.fork (.fork (leaf 43756789853) (leaf 1262776220732490710621275799678)) (leaf 57269049)) (.fork (leaf 48933703852101) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 1010224360840251973481320742936)) (leaf 4555235)) (.fork (leaf 4489693) (leaf 5014111))) (.fork (.fork (leaf 4374801) (leaf 693292364427729395758477246472)) (.fork (leaf 54494462076) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 119311441764563)) (leaf 99509627953173)) (.fork (leaf 4276503) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 470893077275) (leaf 643)) (leaf 56138415)) (.fork (leaf 105015642808479) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4292973)) (leaf 4522491)) (.fork (leaf 66526426865689) (leaf 4424081))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4243805)) (leaf 4506063)) (.fork (leaf 4538821) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 438945358537)) (leaf 45501833335)) (.fork (leaf 4522423) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 437468783299)) (leaf 792339655980340863884071403552)) (.fork (leaf 4497955) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 64328745918563)) (leaf 101717107974313)) (.fork (leaf 4432411) (leaf 24740957921293))) (.fork (.fork (leaf 69827243728991) (leaf 65424633258007)) (.fork (leaf 615) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 114912455614661)) (leaf 124808194449539)) (.fork (leaf 812149115309177476872504115208) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 47380054034)) (leaf 1084509830362490931463398277174)) (.fork (leaf 112711552868493) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 136904835915945)) (leaf 66527500640329)) (.fork (leaf 96214716899371) (leaf 734096635537178628))) (.fork (.fork (leaf 138003407790235) (leaf 1168690358751333830316596461656)) (.fork (leaf 56531679) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4358445)) (leaf 439079592649)) (.fork (leaf 4243795) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 123709085573321)) (leaf 435857973953)) (.fork (leaf 4432411) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 53332287234073)) (leaf 95115071070253)) (.fork (leaf 52212482138) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 124805778268291)) (.fork (leaf 53331750395977) (leaf 4473305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4374837)) (leaf 132505178546321)) (.fork (leaf 1178595087991454503741959667804) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 99509896421429)) (leaf 473980461859)) (.fork (leaf 70927023611969) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 58219437)) (leaf 4210999)) (.fork (leaf 443643552467) (leaf 4571551))) (.fork (.fork (.fork (leaf 4571585) (leaf 4506065)) (leaf 55827081)) (.fork (leaf 1228113899115955198964373258352) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 14844950634499)) (leaf 127008023060679)) (.fork (leaf 575) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 51129505521691)) (leaf 4407803)) (.fork (leaf 55530505150469) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 48934106112023)) (leaf 56892171)) (.fork (leaf 114908697059465) (leaf 87421577519247))) (.fork (.fork (leaf 140202833862871) (leaf 950815326183454877938036244544)) (.fork (leaf 35737416605737) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4489645)) (leaf 57088803)) (.fork (leaf 1242966761957119472988094644342) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 130304812884013)) (leaf 136903762026697)) (.fork (leaf 56908557) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4571571)) (leaf 931005867666333555936184696888)) (.fork (leaf 122609976598687) (leaf 4243757))) (.fork (.fork (leaf 136901614280873) (leaf 55024167)) (.fork (leaf 134705007239381) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 53221707)) (leaf 46843117578)) (.fork (leaf 4522451) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 458677773053)) (leaf 4260225)) (.fork (leaf 665) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 443777786579)) (leaf 4358453)) (.fork (leaf 68727597867061) (leaf 141304358985967))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 55777923)) (.fork (leaf 645) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 139105067032699)) (leaf 57645927)) (.fork (leaf 4292909) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 53598585) (leaf 119311441272983)) (leaf 70926889394241)) (.fork (leaf 128107132035209) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 62126769446957)) (leaf 4391289)) (.fork (leaf 57105189) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 48453926946) (leaf 53975463)) (leaf 113811198828687)) (.fork (leaf 139105067245805) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 70925010329693)) (leaf 56171187)) (.fork (leaf 4473239) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4538845)) (leaf 125909315919971)) (.fork (leaf 141303419248849) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 56875785)) (leaf 136905372803301)) (.fork (leaf 99509359501333) (leaf 4440469))) (.fork (.fork (leaf 96210421899303) (leaf 452771472107)) (.fork (leaf 24740152582149) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 66526963769429)) (leaf 4440531)) (.fork (leaf 851768033450251791294590943256) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4358521) (leaf 29139004465157)) (leaf 455590388467)) (.fork (leaf 136901614297269) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1124114240803434059977488121926)) (leaf 141304224555201)) (.fork (leaf 53332690018391) (leaf 463107498759))) (.fork (.fork (leaf 134702591025205) (leaf 68725718491165)) (.fork (leaf 4391241) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 72019286745091)) (leaf 140202833862815)) (.fork (leaf 127008828317795) (leaf 55990941))) (.fork (.fork (.fork (leaf 476933612333) (leaf 54499815)) (leaf 41877512257)) (.fork (leaf 105015105871919) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 53025075)) (leaf 1049843277800734667185996464168)) (.fork (leaf 70927023825015) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 123709622493337) (leaf 681)) (.fork (leaf 54303183) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 53332690001999)) (leaf 4391267)) (.fork (leaf 42334217707533) (leaf 4358465))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 57629541)) (leaf 1143928535577245169356555534414)) (.fork (leaf 96218744217647) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 53331750395921)) (leaf 454248047345)) (.fork (leaf 45636067449) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 55531042086981)) (leaf 136904835915977)) (.fork (leaf 437603017411) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4211019)) (leaf 69827243532351)) (.fork (leaf 57662313) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4456857) (leaf 141303419248833)) (leaf 58384669)) (.fork (leaf 4243835) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4342101)) (leaf 4596271)) (.fork (leaf 4243811) (leaf 4334095))) (.fork (.fork (leaf 42682916941) (leaf 26941189365777)) (.fork (leaf 66526426767385) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 140204444672215)) (leaf 139103322218701)) (.fork (leaf 444985893593) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 836910939368709853920291733522)) (leaf 470758843163)) (.fork (leaf 101716972740661) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 30239724216359)) (leaf 445254361817)) (.fork (leaf 641) (leaf 4260217))) (.fork (.fork (leaf 136905372803241) (leaf 48185458718)) (.fork (leaf 58384647) (leaf 70926620958809))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 625)) (leaf 120407194820635)) (.fork (leaf 140204578660475) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 53926305) (leaf 85218258296859)) (leaf 141304224751809)) (.fork (leaf 101716973658265) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 4366867)) (leaf 103915996749877)) (.fork (leaf 437334549187) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211015)) (.fork (leaf 457066963705) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 688339999733990172990103502854)) (leaf 132507192058031)) (.fork (leaf 51407077454) (leaf 56711925))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 140202699514015)) (leaf 871577492225609516479488393296)) (.fork (leaf 931005867408065628105368862776) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4424089)) (leaf 4358525)) (.fork (leaf 35737416622125) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 138003542139035)) (leaf 96218744414255)) (.fork (leaf 455456154355) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4374835)) (leaf 136905775440087)) (.fork (leaf 53795217) (leaf 54483429))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 66528305913909)) (leaf 54680061)) (.fork (leaf 58384761) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 55040553)) (leaf 111610833232003)) (.fork (leaf 120406926319643) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 53017886822) (leaf 18143888220177)) (.fork (leaf 434515632827) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 56154801)) (leaf 134705812644067)) (.fork (leaf 461496689413) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 51809779796) (leaf 125909316690019)) (leaf 123710025162911)) (.fork (leaf 4211023) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 44535522664463)) (leaf 461765157637)) (.fork (leaf 66527500738601) (leaf 4456929))) (.fork (.fork (leaf 57056031) (leaf 114912858317003)) (.fork (leaf 80814775779332) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 43435608825863)) (leaf 53332555767885)) (.fork (leaf 1049843277800734667185862017064) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4571543) (leaf 7129)) (leaf 121510062301261)) (.fork (leaf 85214231748619) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 68726792429613)) (leaf 4325755)) (.fork (leaf 95117218521101) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 130307497500845) (leaf 4522493)) (.fork (leaf 58186665) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 52642485)) (leaf 1247920940039705215139034103928)) (.fork (leaf 53330676293661) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 4563499) (leaf 18144022454287)) (leaf 139105067180253)) (.fork (leaf 16079734143533146123) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 140204578889967)) (leaf 53330676293649)) (.fork (leaf 136905775308983) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 49796268086) (leaf 841863304062557166928214392852)) (leaf 85221614641283)) (.fork (leaf 4243763) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4538849)) (leaf 1005271996146377638875499642902)) (.fork (leaf 4440475) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 54352341) (leaf 56515293)) (leaf 1119161876109595754168954421316)) (.fork (leaf 101716973494325) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4243781)) (leaf 42336097181701)) (.fork (leaf 123709085556881) (leaf 12645390409731))) (.fork (.fork (leaf 53565813) (leaf 62129722466349)) (.fork (leaf 812149115899509316028228730888) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4522453)) (leaf 105015105675311)) (.fork (leaf 58203051) (leaf 4276553))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 1158785629363652716749034913876)) (leaf 4227357)) (.fork (leaf 4424129) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 99509359386645)) (leaf 127005875314855)) (.fork (leaf 439213826761) (leaf 4260119))) (.fork (.fork (leaf 44964896879) (leaf 172)) (.fork (leaf 4210967) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 130306155323469)) (leaf 4588001)) (.fork (leaf 50601672770) (leaf 466194883345))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 871577492225609516479219892256)) (leaf 56351433)) (.fork (leaf 123710025212113) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 124806046703747)) (leaf 4227333)) (.fork (leaf 4506031) (leaf 4260121))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 66524279119913)) (.fork (leaf 53778831) (leaf 51133264076869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a457f4ba5864e2bfa5d1c7db15fd2e862658afe973f05c457f4b9d85022bfa5cdcaff0e7e2c025cccaff08662c025cbcaff019e2c025cacaff09ee2c025c9caff034e2c025c8caff06be2c025c7caff0cee2c025c6caff06622c025c5caff0fca2c025c4caff0df216fa5c3caff07da16fa5c2c64900d92e0e2e28afe970319244c24b7f8c9214c25bec64907292dee324847306a12de634c8b0096ef0e645804b7580822c025b9c94f16012dc63178b0096df0bec5804b6d960200ac1394a1394262c025b5cb010cde09ca5b4c90d16012d9e2ff8b0096cb0ae45804b638ef22c025b0c46516012d7e0818b0096bb21245804b5b8a5a2c025acc1d916012d5e1c98b0096ab2bfc33d8b0096a72bfc19b8b0096a31fa45804b4f9602135457f4b4d960222fc57f4b4b96021c6457f4b4995fe102c5804b479602029457f4b459602246c57f4b4396020b1c57f4b419602256457f4b3f960209441394b3d96021c3c13949f393e62c0259dcb0104c62bfa59cc41516012cde0568b00966b249c5804b338c222c02598c2d316012cbe3c38b00965b19240d84b2b8bf6132428586f1045e20bc09787d910a20fdc0334b299616041a593c77104fd2c8e1a584ac95ef2bdc28d82b095fb2c5c26887df122614cc4a58afc964b210430784db163614dc2038b2515ee2abc58c82eb08260ac419d851b0876095c0858b22964b0a8c1c182b0964712840e74b1b90422abc58d4b21849a1c2c54d8a9f10512c7e5588b1d90422c6e44181ce96332bcc4b78a35146608fc0b3865915f12c164898533129526a610e89ad91ce26b44d389a910ba11ec0398438935b2bc440f80d50e8601cc42e89ad08f52c4658889d713a6180c26889130a661f7c5824b178c062c460ef8b158f5a08744738b13162a26a44d68b10962b2c5414186d30f5a0bdc10e892b00e6293c23d4b1581aa10e440f8af1134e2172589c9ab135e2c46578885d161f1d0c40f4b0d85460e0c2034b0b87fe0cb407386f512ce153c05b88cf019a204a583c8210ae6220c3a38b0696130f3c23d4b07871a2aa40e74b058b6e2bf4537894b08f608740394b03843e015257fc8e515fd2c062e48aff8de60f9257ec9d30b6e29b44ea892a95f70fcc518870295f30fcc568870295ef240457ac89b15e725bc18a4af18c921522577c65f09d12bb63e784e895d705ac2744ae9913e13a2573c24109d12b9637d84e895c70fc42744ae18a3e13a256fc1c509d12b761c384e895b700c42744ad98c4213a256bc20509d12b56274827703252b4e274880703252b46274835503252b3e2a085be959b07bc2df4acb8d4a16fa564c3a90b7d2b1e02585be958b25742df4ac390861cba560c9430e5d2afe312872e957b1e843974abb91c21cba55cc7390e5d2ade217872e956b03243974ab38d121cba558c72f0b72108a557c72f04ce108a556c72f0166108a555c72f125e108a554c72f0f1a108a553c4e9035602fa552c4e906ca02fa551c4e9002a02fa550c4e9131e02fa54fc72f0e6a0d4254ec72f08560d4254dc72f018a0d4254cc72f10220d4254bc8f50b7d2a561c285be952716fc0178272952316fc49d8272951f16fc30f8272951b16fc1708272951716fc3cc8272951316fc1018272950f0d44045872e950b0d4447f872e95070d442f5872e95030d44150872e94ff051c05f4a7d8ae202fa53dc221017d29e636d80be94ef104405f4a75817e248c4024a73817e0b3c4024a71817e11dc4024a6f817e21644024a6d817e150c4024a6b817e1cec1a84a69817e10c41a84a67817e032c1a84a65817e20541a84a63865616fa530c351099e02fa52fc35102ea02fa52ec351116a02fa52dc3510b3e02fa52cc3510226000252bc35110a6000252ac3510a7a0002529c35103d20002528c3510d420002527c35107420002526c4570325292e29181929493072c0c94a479282064a522c2e70325290e0328192948323640c94a3f84fa064a51ec429032528ee0c9899d09d128e60c9868f09d128de1a48192946b064c13484e89467064c49a84e89463064c3ca84e8945f0f741394a2d80fe09ca515c8ef04e528a62ef8272944f1d5c1394a25830a108a511c8cb084528862da8422943f09942114a1d8e42108a50dc4230a8e1cba50cc1f70845285e0c9810d100928560c981e51009284e4c182729423221c1394a0f8af209ca506c6e304e5282e1ed82729413175c1394a07851e09ca502c75104e5280e13980630b7d28062e0827293ff09cc13c85be93fb09cc21285be93f709cc06185be93f309cc40485be93ef09cc27585be93eb09cc0cb85be93e7100413949f1923e20124f7c60b100927b6351880493d70e8c40249e992b620124f3c63d10092796182880493c7201437480be93c3201403e80be93bf20143aa80be93bb201406e80be93b720141b780be93b320144bb80be93af201418e80be93ab20143e980be93a7201426280be93a3201423c8000939f201408c8000939b201442d8000939709cc17785be939304d413949c790ea09ca4e2c56504e5270e10b827293831b2c13949bf878e09ca4dec4a3000126ee0a580009373089400049b78dbe00024dac019000126ce000883906a126c6000879706a126be000886706a126b6000855906a126ae00083b906a126a6000806106a1269e00088d506a1) (q (ReplayFast.packedGroup 6 0x28d45198c049a572ff43734d2994ba297c2ba4d27979a08b268fca1b167a2d2c68f4d0d96d6038c50381fa9353039c53a8b0513512c7652c827f163a03f45198a350e0e34346028b1e9a1b34343334d2595062a040db8baf09cd31260668c4898b32f944058c589a471bbc5c888f29a43252c2b54d1f8fee2d240ce8b2d09860a2268ec9030d76280268dc555090534663d183e09a2f1e144af4d158de220ba689c9f303fd2bd657a82b09a2319240ee4c4781321bc46234d0f88b22d242f94cf797a233da58dc57308760cec05581f102b20a54011859b108a1dc4383827f0cce2c6c686c44709b615fc30783aa9a17035421c881f10ba269c5784d0997f61ee42278cf2980b3014683cb0d180d2c7652c8ab1197209fc19d80fd0e0e199c223857f0756183c20984db05d6316c58e4d058dae0eb2681c5270429340650d8bd1167a25a4091890310461a145968b4f0fed317e62f858898132a5c5eb87f496332c6460482b099ff074c2b14c01985e061a582ca7314e22c1257dc05b16961f12579cad515a608fc5798c0115f531560668c5499fb312c4094cfb88da0d7267cc9c10b9e1efa60acc15100533de3d58b0899eb01443f885749607284c5eb8a0716c611145814cf3883e2e4c4684cf193e626f42a84cef979a03d2676cbc9141214a40ad4ceb90e61cda674c23f0bd9339e54b85b302361fd2672c15f11f531be1a58800964f0bac63a81f102b20a54011859b108a2c9c3838b2518dd2c3656883f3161a0ac2620cc411001338e0ae8cba99c330fc0054bff889a2ffc2db4cdf9646265266ec55504e9316e420853718b6101a63bc41918ee0d0265ecbd31979336e38380fc99b3223c66bc36b0135316e56a8c5a99ab2e0c42885e098b7316c518870305623004669c383047e0a8a668cb77133d333e22883ef0b1a1f2c57d4ccd97be07b2665c77f11e533265748574998f1a741114cc58de2037a583cb0709b5330e12e857499830a940048a36997f208426d4cbb952e32ea65ec7a30ee932ee5eb87f499732ac421d8c4f039d32de5f3899e996b135c0cd4cb3892e1cda658cb1b09b532be5fc86f6995b15fc3ad820e990332044204cab90261cf42704ca981260fcc57985ec994f2c7c26d4ca588a21c0c3e583ee9947130411f82a307060ac264ac43b192a15ca625c4f5189531260c58c4898e731cc00b4afd846e2bf263acc7504c12bde57b85d0989f313c2504ca1922e26241584c9f8176000c2368690993b09fc64dc5270d9132661a58520992f11b40014a4797e219ac52381bc992b0ac442083831901324e3ec83f6992302a4647c11f06a532365f28c58991710d42c281d699130d2c3064af988a20fbc2c687cb15f12e0652d8b80980b30141584c87853619c262dcc5b05613216257844698d3199c6344c838d3a1b72640c4070a6d30a657e823712ce153c61480b6984f309c4674c7f976620f2584cb87161131f660b869298f70dac1484c798536048402b858898ef048402b889496032f4c5804aff924a257a580c3cd0d9e2c040878afe98eb264c639c28715ef0524627cc4f15ee095a638c6670e0d3186630858898df199c1d58c6d8afe111a635cb1d0fe600d2634c24900cd2bd61c18af50125319e26b864098cb24fc5cd862298c71c943c74c6180ae204c090873d09c2106262fc4190242015a62ec36b0299316e56983f3161b21045798b0d0a6d31665358a9f154a066262bc0d7118d31564678c538dea02dc2a7896698a31d1c26d4c4f82162102626c14d06d60cfa625c5bb189324c40fe864f07ce2bf2623c82f0fb1311626b81949887305c3414c418696213261fc46d021130f65c3818e9877047c0794c39846630de409819f0e7a1ff2617cc2f134e217421c8b11089a1bd44b3854f016e233c0668812986b28e41de4c3397122ab4555833f0d060b2c48e87810a3a2dec52d8a5f152930c60ad89f1046130be578881f01aa2c4422686f512ce153c05b88cf019a204a616cb17125530ae37a881312ce03342a788cf016d30a64678c27819a204a60acc151345309660f884c9847283c5e483d104612c265d68802962726c45848b12983b2f5c60e4c2194a626b260fc34b134530760ae87f498370dac1f44c1991860d6260bc767039130561a580109827268c608c34b13292c164e989d50b6e24ac3388b04981f244c2994b179296087257ec51515fa20d40bb8b1695fb2bf40c3821d181b29444d64c0b87e60ac45798c0985460e0a603cc010e05301611f82a30706101c29b8840980711442c683f2980325bc32c4af395e6059a57acaf501192ffe3ef8b16962b212c58a4bfd811223e25fdc5e7052d2fe63af844a97ef03844184bf58a2206fa5f9c37b00512fc64c0866c97df0ca43ee4bed899a05ca5f5c8b30b392fa6126870a97cf0fec04e4be5921617f25f1c2b70eed2f86231810097bf0e4401d4bdd928a189a5edc2f10f4d2f6624c813897af21dc2b34bd584321b325e9c3cb00e12f460698818979f13e40d44bcd931a19e25e5c3350fcd2f2645e85a8978f096c38b4bc589a62bfa5e1c17b15fd2f0645c8afe977f168c57f4bbd84aa2bfa5ddc71115fd2ee6324855e976f19241064bb58c921b025d9caff07c616fa54bca9715fd2ec62868afe975f06ec57f4bad86ee2bfa5d5c02515fd2ea64be8afe974f) (ReplayFast.packedGroup 6 0x15540344eb18aaa090a757c555041535ae08f80db1ad52b5e08f879b15ad2ace08f84f315653ab608f89a09d57047c31a4ea988da068c5594a9588da03b454a4b7b88da1c6c5bd4ea788da15f2752c46d13353a8e23687ec9d4311b41b84e9f88da00ca74ec46d05fd3a6e23686b09d3311b41fe4e9788da100a74ac34b056603e25cec34b00de2e72749c34b014e2dea748c34b06253a3e1a587ea9d1b0d2c3994e8b8696091a744c34b013d3a1e058881b16a12db605882cd16d93a16058828916593a0e058892c9d0302c430c4e7f816207ca51bc8f7101a28da73ec8f7015e286273dc8f709f62d42500c8f710d6280261ac8f7091e30d273cc8f7095139de47b81269ceb23dc30b4e7391ee0b72738c4f10eca2a52737c4f10d36373a53bc4f109b229da736c4f102fa2dea735c4f102dd39a627888b09ccf13c44a94e6586d600746b54e6386d6156c56b4e6186d6117407c4e5f86d60bf46e74e5d86d61c7c53b4e5b86d612f272cc36b0cc1395e1b589649cab17c43c48a189ca717c41974e518be2215a727c5f10bed39362f883be9c9717c43944e498be2126a723c55d06ae28da722c55d05ae2862721c55d00262d42720c55d041230d271fc55d10aa2db271ec55d10462cb271dc55d131538e62ae87309c6f15741354e358aba18c2719c55d11bd38c6391824f057d38be39183ff08d52c5639189131629342e4958615072e04f2690c92b0c2a34846854e2d8ece21a456b4e2b8ece003c5594e298ece238c5ce4e278ece147454a4e258ece097c53b4e238ece18245bd4e218ece1ea270fc767084d35ce4d28d729c3b1e7c61a4e1b825a30d270cc6951869385e2778a369c2b105c50c4e13840e2802708c4891401383e08a8b6c9c1b11d45b64e0b8f062db2704c53f16d9381e2ab8b6c9c0b0edc3da4e038e922cb2700c4ff165937fe02f8b2c9bfb14146b54dfb836635aa6fcc4431ad537de1718ad69beb122c56b4df3812a03e26f8c3c9173937be41d8a949bdb0e746e74deb92a2373a6f4c0451b9d379e0c08a769bcb231453b4de38b5a2dea6f0c1af118d377e3ec80989bbb039c1964d1f87fe041a57ec96715f92c3e24e8b0e987721ec587c3cf161d2f9e5f38c3a9a03347c6804d6397a2358a665cbcd19952c7e5b98b1e99f32f2467c4c31979230c266acbcd19a933465f38cd09bb72f9c0024dd997ee0e6a6ebcbcd120937565e487fa9ba72fac2524dd197d6089a6e7c9e10f6537365e487be97a72f4c2954dcb979a1db26e4cbfb0975371e5f3848c9b8b2fec3954dc397ce1e726e0cbe7025536fe5f382e49b7b2fc43264dbb979a0f826dccbcd01052fa65f488289b6f2fa41b64db597ba0e926d9cbcd0bc136c65fd896c9b5f2a1c0504dad97a604ea6d5cbfd0bb536a65f987d49b4f2fec2de4da597f602ea6d1cbeb0b5536865f8897e9b3f2f3407a4d9d979a0ab26cdcbf1037936665f8850e9b2f2fc41bc4d9597f60c3a6c9cbfb0ca136465ee80809b1f2f741ef4d8d97ba23c26c5cbdd045536265aa87e297c32f842024d8797e219aa6c2cbf1004d360e5e482309b032f8c2714d7f97ba1bb26beca1b0fed35ee5e488929af32f242584d77979216026bacbc902b535ce51d876a9ae32f842d04d6f97c2094a6b6cb8900d535ae51d897298f32dac63c4d6995422fb443c4d35952e34d2686cbd71a1933c65e88cf096db284c0f54d1397a2344a65dcba91975339e5eb8ce696132f445844c6597ce3192679cbfb19e5348e5e68d22970b29945c24b2d967a2cb261acb6d18692bee5fd8afa9a1f2f346874c1d952e3072671cba919c534fe69f83ae9acf2f741f5818911e1359654b8ba91a69358e4f98b6512d135860978891105d357e236858a9abb23341e94b1f97ce2334220899e98f32f5c02a82350a9530a65c18c2898772a7c54c8ba919762e0c1ac8c3b09192c165e9877499372f4c2304d41932a2a5c1818d3498ab3154364881303a6149c2b18d4119361cf410e84e1160a106463c8186982330444004cb999720cec307841309b60bac62d8b1e9ab726546acc34b0e11355e1ba82489aab124c41786a70de1354e5bd836b0f01342e1418d0a99cb1c943c783b319c935460118d47852a2bce0ac8c9583e231d663a80ab067632541518af30876351c2b94c4b9896204a6a7c33b082531564098c55135135363218d4b810a35262858b27899233f62fd8b17962e0f1467e4b1b826635166a28b1b1a5a2c9a6a3cd2d05d5351662d8b1a962f00e4364838f162d30be61786c90a4e295c13f4b1196223512617cc2f1a8b29540c34b17980209fa64dcc2104fd26ce4d98c9b162d26ce529827e95e32bc4588cd0b089a2c4258bcc2f15e329440c34b0f961e2bc26a1cd43162e26cc4d64d43936234fc4954d4194b209fa600ca59180134fe69f8d41017e22341a84d419a8220143eb80be9a83000445483509a7f34fc6a080010b2a0d426a0c805063e02fa69fc0bf02aa0d4269eca0517a227cc45b8b590aa134ee5f982c90efe1d6269ccbfb04d92c4e610821d14ae294c316894b10f62c4c4954d379a162c4452c844d030d34d65eb85b29a672a7454d8d3197c2145a614cbe7153e2a640888bbf0f3930565e88b87179230543fd4b0b94a226b410e8a551256252c5418b0b185211ac1a08b090e4534be2e383449a5b))) (q (q (ReplayFast.packedGroup 6 0x32c4283831b1809311e2b18aff188e074a7eacc5f1a053f4e52b8c21161f342c4d589af13622c3a7e8cc4f18a13f3e5578f689f9b35247e5c9d915fd35167e48aaf1d8635127e4c9d91a993f1e54f8a991786371a663c4df1bfd37866f08aaf198d3f166eb8eb10f153f0e11e8eea9f8329bc5368e229f7f2aa46284fbd9666372a7ddcd2d0ae527ae0298d3f1cd93dce4f58f729e3718142838e189cb32ebc44c8faf069a311472c8e61000e3c6a7dccbaf1dd53c6e6848f1a9f6f1ae45048e110ed235d27dacc81158e302a7d9c5e91ba93ec62598ef89f5f22647754fad9552313a7d5c37d1e013ea66598caa962f29c47314fa79cb63e9c5c18323162e368a7d3cd27120e29f478f8df8962f180472f4daf96820d2c12c8dae96232b4c6f24af19a6e2bc45888e2293a337744e88f4d11d238ba4e8ccdb11d22c526e8cc931a2a183c57f83ab18aa31b46344ddb996e376c6e8841d0602392c4e84dd1996e376c20e8dd096572cac58b4f9b9f36312a7d2c30b16093e8e5af8f029f4332846414f6796ee3d9a7cfcd6119253e765b08d9e9f373e6c16c8d0517c6308a7cdcf9b07a23c245a38b4907a227644e08b6b01e2038c4508dcd0d5225845008e3f1486391a7cdc3d11e0d3e662948c3a9f2f373437e8f9596be3c0a7c9c1791e0528a65148e109f230b244b180eb051a3dbc66b888f031a34645cd8d389f1f37344508f069f1b31b46ef8ec51f1a3ddc6b04f8d98da377c762800d1ac13e2e0bc8e049f13274c5ff4f879f022c527c2cd1f13a63b2a7c1c9ab135e3b8a7c0c9d3190d353668b8d4d1a2a3dfe6ef8c549efb169c61a4f7b984e2bf27bccb791e653dde4e38b391bfd3dd638a8f7393920f4a65cc60f197234b46534f719a2a2c9c67e81c119253dbe5438a8301d6326a667c4c1199d3db67618c569ed72ac47b4cc4f1d813d9e6ed8cd1083a27427b2cc81184e328c57e81291a793d8e6ee8f61984e314a7a6cd431e9a26ac4d78ee29ebf35145588ec29ebb2c34640801f15e93d6e6f08ab1198d3d6649c84c11d06300c674801f16de3872692cd251941293e5278c0a9eaf29945338d269eab28d45198f5399d232a4527cad1180d3d3652a8f4c9a43348452786150c5a04f2527ca4f13593d4658e8f4f8ac632aa7a6cc2d18193d2e5d38eee9e93241c7914f47828627fc4404f45974e08f41198eef18263022692ca351466130457c4c9f97f62ebc5dd8885036e327c6924c3b80a611ec42e892b072e30ea587c05308f6217430a803f161d34665e68ba31a313d0e5b58bd706fa152a611c9c118453d065a080b1109e18e279fcb4111ee14e431c4f3d89e222ec6d74f3b968217c402386389afb2cfc2ae86851af93ce65a0855d073e18e263fca390ece114c63f4d898ece19cc6c44f378ece1c4c6d74f35967e06746be4f33967e06446be4f31947203bc63f4f2f94720aa463f4f2d9472023c63f4f2b947217bc63f4f2983863622793c5a51b5d34261fa87bb1a113c965338bcb05693c8e5338bcb01f53c865338bcb0bf13c7e5fc823a9e3b2fe40b24f1b95362f6c4534f1993e62f441da4f1793e62f443594f1593e62f444b44f1397b2031a666ca1719993c4650a8bed06653c3e5ed81d09e1b2fb45508568939b2f2c4e6880e9e172dac5eb86ac9e132dac5eb80549e0f2dac5eb83b09e0b27cc5e889689e0727cc5e885509e032dac5eb81fa9dff2dac5eb854a9dfb299c5e5845e97cb2f9455284ec9df72a6c5ed85929df32f5c54b84dc9def2f5c54b88c89deb2f540fa4ef397ae2a5c0c14ef1978e297425a4eef970e2f444014c3d97a230f2776cbd1170e09ba775cbd1170e139a774cbed1542086a773caa117da1b425efca9d17be2a9c38e49d197ca274449b4b81939611b42898b809dcb272c27880e517013b8e029847b10ba18b461d4b8596761d9c3638b849dc3272c3b3838117013b7e59d856117093b764e5883317013b6e5e88d24976b2f6454c8bb497732f6454c8bb8976f2f6454c8bb69db3280c36b81530dd53b5e501888b0dd535b650d811f10e235b276aca1b0696084c6b64ed394361d9c3628d6c9da3286c1e18d6c9d9f286c0988d6c9637204c0cf8b1b0b8e1a32624c8131892067a697c813163634ba631c34118c60ecc25b4afd86822bf405b854e990f061c64385b697ff2ffc0c34ce599ca061a681c18705360cb266dc187089a1342669ccd305612bde1c680350e8e1fca6a7c38d05d62bdc6a74cc5871a00d457b867e98a331441c64c5798ae0e326a5c2eb0926352c492804c98e70bac01a8c7308253216175843b1a9d2bfe57f82ea9a9b353416882ea9a933524117812e992b04bc64a8c8495e72bcc2f1820e964f083c6628b269a8f09fc3618d4706ea336a6a8c27f00ce354445680fc989709fc39b8d03189531c613f8c7101f93b362db80e70ce13b2e01685b699d333a40494c7598ea15142494ec98d4e124a6abc6c300ce351c6ab4ec78d86019c58b897b07ed3b16361897b013133f667e83250d85324e0338c93162d331e4208cc7039d320e64188409d87220c0e74c4f989e073a760c035087619fa6a2c03510421fca659cd451965286636b892914312cb636b843d16593afe36b83c09d7b1b5c0214ebb8dae1e4275cc5550c2628625a8c55506c62d4275bc55512a93ad62aa863e9d67) (ReplayFast.packedGroup 6 0xeac5238d9b180e2fbc12e8e65061a420641b908119593dce8418e30a10f32c46408ca30d723f548304fdf948e361c603897516193f8e82f8cb11902328c49c86b919a641847ea8cb3140e301483a900f20f2038c5a58b49180e381c7f18b0ca0f72f8c82f8cb11902328c7f48b49169e2464621907b069e234c62d8b250756334c7ef905f196232046518fe9165e2d2459d903f1232310c83d8bf118b6421c5d58d351a821a0c19f8c991c42322c7b9905f17e232c46408ca311a6334c54f8a99177e371c6e18ee917d62b4483f4f739ad2422c7318cb118b62c941d58d610836324c6588c81194610845578aab161a28bc7b98189189e31427efcaf520e22c3460388a3148e36145f585d30e8229246d88bf31fbe29dc8474fdf881a3f7c8468c92a11f32c462d8b25075631b46008ceb03a6106c634508d8aa632b2845cac721132eec63f508799623204651812918b62c941d58c01162634dc52c8ceb1f52074c62f8ddf1a0635847178bbf18522ec4088845501e6319c7568db31b4a1eac5f98c77140a3c52842cc291ad1420e6148d60a103205c764507f948e301a621d05f196232046698ca3140e301483a907901c62d2c6038b0d0c0a400283dccb120be316c59283ab1902328c80c89871fd2246481f8b3b16922cbc83c907b1faa38c42b18cb31752074c6ef8d61188641f283dd05f1962320465186b920f64182621cc431a6941f682f8cb118b62c941d58c6d1902328c4698cd3153e2a646148af520e22c346058c071786370c5f58851148e0fac634507b912e3f4a83cd05f196232046518939140e301478450778ee635ea83ad05f196232046518939180a3c1a839cecb1a3d41c63028a2f12ea41c2836d06d19a541c65b78e18a0a72c4c7178b2f20a541be5039028a0bf417c3c98fcea0bf3f3c6588c8120ba417a836c28d04523fda82ed05d19a5417e82f87271f9d41ae6148af4a0d3038c603506797863cb2832cddf19ff33fc655504ba09630da82fccb118b62c941d58c6d1902328c35c8be320c23f542b181d31d8a32c46408ca30d722f8c8308fd50ac6074c6ef8c5b164a0eac81f8d6120be32cc7e782012032261c8328beb03ce1a7c7188af5165e2da46cf50659faa158c0e98ddf1962316c59283ab1902328c81f8d612032274c68f8ecb02ba3bdc4ca8b2314ee11547e78987153e2a646328bed103a400c6fb8e311752272402e847f007a11547e78cb11902328c5578ad1161a097423385a71bf236f47038ee7167630a4832503f939240fa832cd191b76418e1768f1ea0c33f4c5049010a0bf32c462d8b25075631b46408ca30d72281c8088fd50ac6074c7628a591a3e340c6588c81194624e46698a0720522bd47e78d2f2032261c4e4905f161a301c63c8b5316922d7c5b08e0718c638c45f682c91faf302c5638fd6a0bf27245038a131272169c5178e07169a2d2470880f11dfd40468088fd2a0bb22144768ff6a0b7233466850598ede3f4282ad05519a529de6588c5b14ae294c65a8a7720af057477b505587b2129c7fb505396d2367a828d01d1b65413e5d38d34a09b34d477b8ba71872412e69e8c769b6b14243bf8db4949b32ac2b181d31bbe345457f8ad315aa3f727bfc74119593f2e7e58cad1efd411e4ec8cab0ac6074c6ef8d1515fe2b4c8234f0b92723fa45a78b491e123c2c4fb8a4d1e36341a824c079029e0c0c654504795aa3f82822cffb2049410e6818e2e9f973f2c5935041940e2d84784503f966e1c54703503d8a5233e281dcc2919d140e65df80f31d5a36927f9cc01196633ac0e98ddf1fe6345281bd01b204632aa81acb651b3d40ce5978fe8a0630c0c0db902f9df2304c7e1502d9ab62f4a815cb31138e331a80fcddf180a32c462d8b25075631b46978c8119463fa41f58b3718d23584428901ea01f028c586900f180d40a65b18c791e12301c00f8b0ca04f29c4812caff1956408e68a90218ac6377c0e94fd594b2347c6558fd49ffb24e450789c11ffa3c22648ce7513b22cbc5b08e3f1e1231e451f8a36a03f32047e48de11942317c80a8939203e3c245058c63175a2524648501f96a62d8c5af8af518c620b44a48db4a03b2e6c6d2501b9a5a316c57f501994b234bc67250179bbe35e657f8d14992314246daca9b153232446da4d779aee27d46bc50159f9237846518d25190232ac658856303a6377c68a8aff20272b4c56a8ccea017377c68a8bad075631b45f584550712319c63d8db91642252480550119382360a807ca07201b038c783500b98d20c6476450098b4e400a803c7931d8940162048b771c31400e59789c91c0d40065178e189fff2cc40fc4ffd9692381a7f3c93915aa2b4c7f08fe69ff72b545698ff999a63fde7f78c0a9feb2c4c6078a591fe13fce7f98a7113b22bfa7f9cb13181e29646558c5f1fe3274c6434ca9995233a47f7ca31180d3fb67178feb93a63b2a6b1ca051ac53fa64e489191c0d3f9e7f38a071e0d3f9e7f08939140e038c7848c0716962d246018fe58146381c7f1c9ff1c313f86283831b1fbb301c6014c899bbe31b45f58a9f1532322464c8c651ac2140c4138c691fba2bd27efca9b153211a46da4fdd95362a64315882d1b693f6e0948d1b1fb21e2c7844c9199223bb27ecc4c10a0e0c6c57c4fd798162bd43708bbb036e31fc2728da4980b)) (q (ReplayFast.packedGroup 6 0x40644e9907320c131ee83d8c7b1af2186c5f19046a12f3264614504794b2411c62f8d031a3e3f4c4e09097212a276483d8ff3140e301484886450d52028c73a900d1981425e8238c5f14b2340c68f90951f923784650907b18f635e47f98fd90c361ae45f18c04a08f42544ec8fc91bc2328483d8ff3140e405482389391e123c1c5a58b4901c63f945265093968e038c0788d1d1486330284ad09517c6424a84ad07b18f6186c6bc5093a0f6424c5388c4718f635e47f98c050d72328c64087931a89424e83d8ff518be40dc6a2907b1fe63f246f08ca11fea317c80a86b92032274c7658d1f21262f8c6025093a0f631ec16f8d789ee72d7c7844b218f5630526bcc60f075631b47628c551af142063d18e5e98f741ec7f98fc91bc2328463d9081202a317c7fa8be3123229647e48de11942405462f8d031fb23494260906714e224644e4907b16262a7c54c847d1cea3a0c71f85e5169e2cec59b8b2f1b0a361c7e68e2f17de0a9c5f58d4b05da42345908c030bb22f0c60b8dc296db2db40435091980a3f4c5078f0aa0cf27245038f091e0e2d2c5a480e316da3824660908d945e3872785c6a912c239d47858e3ea10324e463d8fc91bc2328483d8ff31a6e314c5898a59140e27647f4903f16062cec5a48b2f1e1231e47a190470a0e3d4c62f8d031fea38bc5388bb115fe3f3468a8c290222377c22a81d318ce158c6dd87a3186d423e4e18d8293bb27748134c7b97c631ea805ce751c153c2e5a48f08a0eb169c4e48b4b169241be7be8e0a98fb2d8477f502594e2409263dcfc91bc2328483d8ff318f6328c80a8c8118be35147fa8fc91bc2328452c901518be340c68f8c7d0e4e3012814c715166e38fa80fc8ed110a333a63eca711f92378465090151a4a13045898a5918be340c4e486a9140e25846488e2f1cea191483d8aff1a2a377c0e985631f9237846508b6b18fa3bfc63c80f11982169c5178e3f169a280263ec9c920f634dc6298a9f15322d4c5a48b6316ae2d7c71f8ce9186e31dc5f68715059206dc7e68c6518fa3f0a812c9d9204931ee63d907b203e40a481b87271a89407e83d8ff3140e31ec5388c470d723f4c4e18d829fc723b44428fdc9faf2c648225029a0f63fcc5038a71127204a45898a5918be276468189c9207e3f343938d451902334c8148af51fae169c8048e071c5e2cec0888c291fc62ec480f4fd7990224e4669902915ea296462f8d03162634dc5868c07180231e463b8b5316922d847038e2f17da04447eb501f9b66319c22a4c479faa2764623500f94b2340c68f906098f741ec7fa8c5f206e31ec6a24c059fa6283c8084db5975a36d263dd0190d72274c7658d1f0e4e418257cc4c1036a1f4457c4d7999fa27646bc4f1b945e3c6a83ec9d91ba136d64a48db4949f334c18d8507149d30065058b5f18f13f8e7e48d37155e2aac17a87ab1ba231dc5058b5f1e0a313c2fa8af6a0f732c4640907b1fc6417e669814f00f23fda83cc2331811310e66985d50aee3fda7f1ccb118b62c941d58c6d1fc6310c83c81d30c363b12621cbe3188641ec5fe905f1962320465188d318b62c941d58c01162629646758fa903a6317c6ef8d031fea34547f48919207e2cec5978d871b0a35847178beb17de0a9c83e8ec907120bb463d8b209fc73f8c602900f03a641ec6588c81194624e4669901f18be3ea4503906f20ea2bd4071874f180d407e6588c5b164a0eac6368ec51bbe417c52c8d031a3e3f4c47e830d1959301680781d320be32c46408ca32032261c52c8c05112e1ebc7e98d1f203e3f52602d07b17fa417c6588c811946334c6028c5f1e163ea2602d00f03a6377c68a907b17fa417c6588c811946234c35c8c5b164a0eac5898d3714b2340c7fa8d1f180a3fa448c903f200640447e98fa91676361c6c28d611c5e28345f782a720fa31dc76482ed2015407e68190031966407c718507f8b9a3f1a785c8d312323c2c6c24c05a0be30146588c811946347c7e989191ff929de5978e06a0f72f8c83d500fa0be32c46408ca31272334c6008ceb180a403c6588c81194630042b18ceb1faa3ff47e950878fe234ca83dd07b20be32c462d8b25075631b46408ca311a6334c5898a59210e186c7628cfd03a6158c6558c5f1a0641e453b8ff502c211542f4815d1dee1a0c4ca833f164641fc52c8cb118b62c941d58c6d1d8a074c2b18cab18be340c67e8d1520be320465188d319a6423c8408cfd18da423420d8ec6a103291c6cd8c0717de097469990811cc941fe57a907f1fbe028c8338ac7181541fe67e8c6d00ee174c4138e2f1d8e35845d482f519a9423658988eb0a06420c7174d0792ea228c683507994b232c42b18cab18be340c82f8c81194624e46698d3718a630045898ceb140e301483a904120f20df45a98b4916be3fd461b8c771c5e403c2f4823d0f56381c4e58c14a10f41ec82f8cb118b62c941d58c6d1902328c46986b919a640644c38fe314ee115437290870ac6074c6ef8ec51a2a2b244e990611a3e3b2c846901913a6347c765815d1dee0cfc3418ddf20be32c462d8b25075631b46408ca311a6334c847907f212240644c388eb0a063dca848c12518d1423657a90671fbe2fac3db80770cba36147188ec917de0bb4590506797da0b140518d6120ce302a847cbed0146422c605507f9a2a) (ReplayFast.packedGroup 6 0x320465186b91626303c52c8b3f145a30c46438c5f1f522dac7db4a8b858a381a83dc7ab1dd94186830907b1516418483d9045201e41ec83589d9204d41ae8358b1314b2317c6818e2f2006403c538907b18be276457f8d151bbe074c2b18b1314b241ac6818e2f165e27544eb89c917c63f246f08ca118f634dc629891911d63fa471f8e090982112437f8d8719d2291c81a8fff1756329463b8c370f8240c2801d00f14e2418483d8d6f19464024801903f18162fb47e68bc32099411630d8d789517106c83e504d994604a48078a7120f6276457f8d151bbe074c2b18c7b20be2b1c8268cb51e5941ae807907b20d62764813506ba0c241ac05a848113962a2c8228be3201e34dc4ec8919210e130466884c118f6403c67189951d1e2c8c0058c97196a0cfc341815d17e22ea45ee8be320c23f246f08ca1152e295c5578f4519ee3bb46d788250f6206dc67485d31f4e2cec71f8e090892361a7d3cd271b6638a41768fa71b462f0c6674cd198ee281466885d3188e218473985e51b0d42465168f7899a3246463d900f20c2298c67186831c42305c4e58bf114e23f246f08ca120f641246748c291f9a35a44668503166e422c7078c0319ba3342843c91913b231ec67189951646002c6af8cb50d062ea45388a9720f6295c469903f1fd23f3459d8d271b6629f43d182ed17d636bc6a58d9b1c52205c5e18fcb210e37da835d00f20f641ac4ec9026a0d741ac8228be31916403c4e4891913ae27544ec8a7118f6418483d8d3719c6002c67d8c97212231dc502908f03f205e484a81291fd22d24781509589822d0c78b8861024639cc71f90290bca2cec84a8fcc96873f245578aab1fbf17d47b6506ba08a31ec5d48be3201e29c4830907b190240dc6518cd320be41ac4698d65016a246481f8fe90d0626547e68b3b182e2c8c6148db315ea2fac7ef504598f62ea45ee900f14e2418454b907b14ae2abc6b78ca3163241145a18a8b090202d481f815d19c63f343418995067e32d45c18c1716463a3c6148d271b661e8c0f38daf1c522f0c82f8b1704ba3e9a5a1d0611ade41ae63d90611a6e417c6b2800b0d0633ec64b8c17212231dc502906a9adf32043938d44a0d7403c538907b194604a481f8c4720d63f32807d07b201e35e430d9060a01f2f8c7e48de11942403c80a8c5f1fe92d367e48aaf1556359c7618c56a0e72c1478f500fa0c2186c83d8ff518be40dc4ec900f11a610848308fc91bc232845578aab083641f483986831c9224644e48a47149a28bc1e981891d86315a839d07b20c2106c83e900f11a631ec7e48de119424064589891920063fb48398d649a0317d46804e49982e183c1d58a9f15322fac2818e49154231546328b4c9c93295c5298e24969b35846ef5079973e41e2826cc7b209a34da7ffcd0f16b60cf47ff8d9ea01f41ec7fa8c5f206e403c6a2501196ca3c0a807c72720c142463d58cf70a023752623cb670e023c12830cbe320c13fae52c8d1f1fd6340c4ec902718bd418683d906114e2311c7e99091201e1ae432286a912c239444eb8ccd20f635e48088fc91bc2349483d8b4d13aa275c4e08a131ca628243b98e491ade21bc72a81f9166a1a1c71e4b4d861a3f2a808c12520f9403e83d906114e2311c7e98a09201e360c83d8c5f13ba277c4df81f90a5235da83fc0771b3d392615581171caa330459f8a2b1401424683d906114e2311c7e990911f9237846508c7b162629644e18e490d7219144b08e7f0982349480a808718be340c48c90291c7e3f345a78b3b165e38bc84a907f08aa32d46714e499f9237846508e4920f641845388c472021392680a8c5f201d41fe614907f19d2300c4ba908ca0a734d46739052a12b2fc47e48de1194231ec54f8a9919c61a0c60b8e21185233a46c38beb18ca370c56f8ee89b0f291c6c389751981414e0a78ccea11f2cd426f8c05965a3832830cfc91bc24184650507397fa41242e98d869f97183c1d58fcaa0c33fd462f90150d7241826d0c5d311463682826d04d18a542465f1909120e61ae46518c810f263512839d07320f629c46238fd3201e317c4ee89df14123012848d07b20e629c46238fd321223f246f08ca118f635e40ae89c3211e328c80a8c8118be403c3548961009e40a47588fcd1a8a296480a8c5f1a06130463d8a9f1532414c84a8bed103a38fc6018b4f145e3df284acc6508aa32d477b83d9094e333a847d07b14e2311c7e98d7914121ae484750739f92378465090730d724182839d01518be3fd2848cbe32122328c6408d450f2641cc538907b1f9237848488d2515fe34546ef81d30ac6311c7e98b1314b2328480a8c5f1382284c6818ca3190235142608bfd18f634dc6298a9f153235e484a8a0902ba19144b0804f1dee39247588683132a305c59190291f9a414c6328bed103a38fc6018b4d16762d0c5a48b2f145e370c7178d1d172636ec68c81c701e22f2c6d64f31886e3cc284cc9d9204d36b66d68c36a0a72fac34f81e720a633a2848d07b20e629c46238fd30d7228248078c5f13ba277c602cd83137e07e42948d7694f729ec66549df93be409a808c6b91fa628248085095a0f641cc5388c471fa635e450489c31b05411e0bc8f16a0e72f8c7e48de1194241cc80a8c5f1fe93fae80c8feb1a3d41ce35c9060968f2d1c5a28e10a0c3)))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c75c4dd39e26374c5108db0a18728242e789c5167a2cbc5098b65218634f40918e731c6638fc71e86a9114a373475a8d9f0ed21ffc8608d1ca1872d9450485cf138a269c59789d3217e373437e8f0310c239cc72688a5144543065128f12a17f2cbc4e98645009e39347588a22a17b28145b28f92a1772bd46218f6f01d642e66ac8dfc9ca339447a54fa5950e2a0c7d250ab9dde394615e8eea9cff30947754fa3950e2a0c1198b9f20f226547458d5919362c1404b8f24a15b3c1450f8e449447367c6eb88db13993a165b28b31167a3a147018a011cf6288c70a4fc596c23f1477f50b782523c12853d0a7193a2c2a7c7cf8f1ba92c2e4e990a5184e3d346298ecd181d3e3e67d8ba90016302276bcc03003e33a284ecb5f140e047416c8ebb213a3c12759ca2514860b143298f131d663b5a76cc3d112721ae44e089d714123b647c74eb5938228246e68d830ed21f1c59a8b3d142638ec71f8eb51a3a332e5218f10a14b274c64e90a49f372ce475a4cdf99be349a7b1cd1f193a3d8a79bcb411e6d3d866078f6119b542966158bfea14f2e4c64e90a7184e314c6ee90a5193a3e6c6658bdd1f36338c4ca8d591646002c74e8e9902ba2ea44e089d514122f2462a8c9d13b22bfc6a689d7185e26cc5858bd116f634445428a83216a31247b28d3d024639cc35490b713ca1b547af8ccd1a923ad461d8be319d92c2e7cd8ce3196a11fc4ca8d5900163a7464b8c1902ba2ea464e8c271382275462a89d915fe35344eb8c2f1366406457e8b8716f62a0c58590b51dd631245f990ad1752338c0058c9715063bac5f98cb508fe30644ca815d152e27044ea8c5515fe30bc5fe8fa319c6002c64b8793166a2ac455689c11a9a30bc73f86d51ebe32046518dff0d0e313c57b4fa398763e8c6a68f5b150e2e1c72889c10d722f8c6764e518982328c6408f5f19421b5473f8b3b166e2e746a48bbf178633a44ba8c02a15b42b46a68f5b150e2a0c5428ce300163a744ca868302ba2ea454b89c114122bfc59a8e5117522a5c35c90ab1bfe2e741a18d49178638b412e857517c62f1c6ba4e518982328c6408ca11ca22cd44e086d5216e258471e8e3f0686028c6a48c0317062f0c5ce4e518f263d7a856cc3b215a255c7d150ad9eb642b45418a85053a2c9c2c38e50a15b33b435c86450d5213046518e7719023d7c6508edb19d2174c5ae8dc916e23952665c9d91ba2338c4ca8d5900163a7464b815d1752309c5048c5515fe353461789b320322dec5428a83216a31246b88afd1eca34f473986a91b42218c7af4da193821b546e68d83178e22bc6d04d7192923d2a666cb8303ce36ca75ac3431c7939462d885749f473e8c593829d10de33b4322804f1ca2394c75a8ccd1b2235c45f590a89f4704142c390a9037237b26d6c7731b5942de6e68d83178e22bc6d0c5750b622c9a73fcd4d1eb627045048ed90982328c6408f5f19421f1c6c1864512c239fc71f8087147e211c76d8cc11b4233a27cdc9c113aa28244ec901918963e6c1e890b714123e6c6258c9d184e314c4eb8c2f1f463e0c6078cdb13b235341e889d71db21e4c8594fa3936626b285bcdd1141232744eb8c2f216e2ff46138a0913b2353457e8bad12923e8c585834d188a325c66b847f0f7a42d462490b1127242cc3bf90ad19953e8e6138c5313ae30bc4d98cdb181e3e0c4d650b79f2e30ec29481791b9a42dc7ca4f9794123e5c45080911b9a3e8c85bcd1b009d42d61858cbc9f3305b46524ed99382275450486b91db23e646e650b39eb6328c6408f5f1fb23282858cb571e853b6659a8b3d1382284c50486b91c0e37fc6e68d83147e0d0c34387690f8e0c447888e111db20d8265eca87150632f2857ce81090d3e5e4df8b5f14123bfc16c8ebb1a0a3e5a856ca7d215142ae59d8b831bfe0d0c6a450a9858236f26b8caff17de04142978b271a961dcc14e82111ae1429e5c98ecb0c364062852cb151c5e3d3466d4f5d9902334c57a8f5d02da301a851ca8715062f541be8c490f462e8c5824b21975a2c82850ceff213f1a5c780509d8bea39527c1cf8318592e4e64e8b289d9730bc4d989d51a1626b2690cf831a41406630783ab18da33f47628d1518aa276457f509b993a309a6c3c03d17362e0c6b48f2ca12b42546c390612136418480c8b1314ae294c6588c5b19023fd47f68de718be30644e98ecb1a3e3f4c36a83d11725426e7f58fd31fea317c81b86d51a8a1e4c6bc4dad853a35d25c9cfa91f9e41546b25095a0c240644e98ecb1a3e3e9e2e78fd29eef00347bb4d879b0e41842e790191fa6347c4e98eca9b5f28245f186b51aea1dcc7e54cd194122f8c35a9087995a41363b98d749fff403c60550358bea3f427e4c5b11959361e6c38feb1fa628244e18be320c23f246f08b13181e296481a8a0913862f8c7e48de118621ae4650901518be3fd281acc8718be40dc65090150d7235d43b98fcb0d6a1b546a25045926631a26c3ccb11902328c35c8be32032261c5898d871962320462d8a5714a6411482f8d651c4a1a0a822d019208a274c76550459a3e3f4c5f18aaf155641146278c509b0f38c47178fd31d96270c5048c3098f723342818d8c9f8f2fb42378fc71ac1400e3b7906b945a3cca841d08315e93e2e4378f8aa01f2334517840907a5411650489c31962) (ReplayFast.packedGroup 6 0x2b745708dbd064638a2611cc4b1846271c1e88b351c25308e1e88c23166a35345a889c712c238fc71e891909be3d7c4998dd098472f8c61150e5941e271c59a83d11c2533665d48a8715061e8c2c18b0519b236ea7b6cbc31c59437e5d48a97138e3534541896121be38f46a484df170637447b68d719ae23dea615ce2f18563772726cc9d1615384e68b8dfe989b31342ba4d71975235c44a48c970f7a33527b6cf5b16a232842608a8715022ac455686a912c239cc86f90531a921a0c7148bbf19d22d9c7b68f049ec739dc6a68f5b163a158c52889ad14aa40647b18ddf1a2a2bfc5388ad315aa32846678cab18be1d847c28aed161d3d8e5988bcd2032271c4d38e771a9a29444d68a5518aa327457f8f6313c22e4c5878a0915da384c2e78b511ef639340ae8ba71d56002c6044e4d98963934879904d1ebe1ad45934f639cee29444d68a551ec639dc64e8f4d1662303c80c90e51ba63b346138c529ec73d8c587509f96ae427a860ca07218143de1e88c04a1eb309c57e50efa1de2c52816d079173e40b27b3c4091ecd337e0ae8cbb1752337a872c9c70c8a25848728e3ca1e7225c24f8d829c9b2d840278eb1146e39346eb500ba0163bfa757c6651b49438659a89c709be438470050c196be2cd450989c711d243047578c011dfe383c04885a72022330443050f180ea246470750ef9856336a86ecb311bfd39de73b8d151bbe26cc61789ad21ba3e0a876ca07216143ae5248c06a1d324546b950e7986e314a83bca0901d241da511cf8313593abe68d8eb11d5e269c5b28a22a15b3e0c4d650db9662271c86d50c185b23aec69e90c0978b2cec5e28e28a1832cc459e89ab05b211f475d90ad218142fe5d38e51183e433a602cb35139230146c189611c7a1d1471f4e1394122cd459e89c91426173c5b28e1316ca269c35490bf1ce634f2709cdcd0dfa1da47818e131c7a048a602cb35139206b44c88c04a1cb0d6c72a4a239a7a288a871c31b0a0e3302870ce551a03137c4e38a2d1a01437e4e3800d167238f2826ca0901d2413286ecc9d1ec1436e26f8b2c9c2728246c18dcd06721bf47098d1b1e05436664e8f609a2f1ae44e48d1695db1ae459a89c90b9e28246ff8d179c0e1fbc6c150d7938608e46184ce79752339a6dbcc9d16b22d7c6248c4b0b0632ea62ccdc718b2370286acba719cd429e33a8c80a033406485390d514a2295458e89ad0ac636dc5388cab18be1d847c290d71bbe34546db8ad31a2e3d6c6508ad5199e183c1d586b913822bb286bc61b161d43568538ddf1cee3452869c7c70daa27046c14f6d855e3db2868cb5921a136de6ef8d1513b22bfa7efc1791fbe3c5a67ac58719e93f8e51a8a331fc53bee21b908895db28246ef8be31aea1dcc1868caca1a322dc6894dad941236b2843ca0917c612e48434fbd8e9a3ef2664ca8715062a1462e8cd71f4a326c53c8cc89e730a7c69c4eab9506325c7288eaa946f367c46d8dd69e872d947828ec31442315a84fc37d213e3d0a7e2cc8d1b7d39de30783ab18da276457f8a7314ea26b47c18e7718e2158a722cc710ac53e0e7c189b1185939de60789d913a632ac57f8c5f14e2321a520ca051e0927f65028c46939b164437f8d051d69393650386450d52393473a8f4313993cfe5f187c3210d39f65b28a0516622cf44d589a7040204a46eb8d9f1e0a34f446d89cd10da1afc73e8f3f215a288472189fd1bfd3a864ec8aff185626a2867c9951811374e50489bf01fe13f46e650a7a14e374c64e8b29184e2c2c4ec8b2f13ae27545098c55185e40648678c4b16c223a45038ea1219e312c50390a7193a2ca44ec9019138a290462588e9140e2d844d38e77138a2f8c6c14a419d96431452084851c8a3742520c9d9148212146e84ea198763a8450388e916c227646a690bd219604a468d8ecb0f163c2416f90b29d432bf47508a0711d214a44e08cf90d5232444b04ea19d9617a45318ea1140e0cf41be8fc49d4331245d084851d42229437f90c51cea27e463c8f09146e3ce451e8e429d430c2c5b08a8115062a147ce8dd717d6236c5e58d4b1f4a092c1fc8e691d3a3a84372857521a22ac457687f115d23bec6db50d19c5a2ecc5678a94a18b431437f4a41934e23a45b08b2f13a63e746eb88db0e9a23ac4e68a410d7d43164748c911149433e8538dd3193a2ca461389d713aa30bc80c90cf2032186c80c90a71ba62a145418a81218a327458590d1174e05745418e51183e265460450d1974e05745e68eab00163022867cc3b219e32748538b292032432c30d8ecaa19f2bf430d8ba7193a2c2c0ae8a83179a433c7288eab00163022867c15d183e265460450cd96b60cf46eb50cba17a39cc3548a052079432635c82011bfe431e6c183731b3d3aae5418c971d322b965bf8f4a9ca32e9c72850c5993a2c2c0ae8a9716522f3462a8f7b21863b2c2f48a63218a37542428b7d12221c3474c8e271d562b92862ca970d1626640d28cfb18ba389c572cc190aea2b3c77b8ae51be9374e64e8c2718a6336c60789d7185e3e0c6e94e45965e281c47489c521620b6423e8b2d0d0e3912520c9c5167a27545098e3b1c7e3c4452090c19e72390a75cc3691a95374e4d989ac96a3328c6404e778d5242fc73a90b09d6f2cf43ff8eb71c7638cc73b8f11148228fc5a885cb1ba6)) (q (ReplayFast.packedGroup 6 0x2c3418c97214e3bba6a5cc4b13a2426c6294b279cee35345b690191ec62cbc7f487271ebd429e56380b51c4d2db673b8a7115fe34546ef90191ec617a45418a8519022db473b8a7115fe34546ef8c8113aa275c80c8dd120561aac05e8f630bd22a0c54290a711d2312c0ae8c1d0016325c74e8eeb0aea3b6c59350a795a239dc5388aff1a2a377c64e8b2f214e27544eb901920561aac49c8201150e2a0c81f90cd1a9231245e1830b1d722c1466b833f031a30746258b61140e3e748208a3718f22fac1eb8bfd1a96301c79c8ce896db2db44748c4b02ba307400586831d3a38b412e857496db40246054deb88ce37aa593cbf30b622c9c7d183d715e93ae65388bcb0a4a3ae4687508f9ec639342f48e851ba239dc7a68a7115fe34546ef8c9d185626dc6a68f5b15062a14650908f1cee3d347268a7115fe34546ef8c9d1856309c6298b2f203227246a68f5b16a232842608e851ba226dc5e88f6315a232945b68a83183a002c64b8a851e961a0c5d98a81158e02d47134b6d9896281c4e890c51f3a2db45f583d71ebe327c674508f999e014484788e9189630740058e9d04ba15d2847ce77193a3d3480c84c11806169c667805118562cbc4e489d513ae423c71f86ab0dfe43346248cc9069a0cfc86a8c4b1db641ba5b6cb2f13920fac475891916da291a837cc2b0982300c76b8ce9184e28bc5b78c5313a2272459785a720dd3e8e0e0886f1b213d0e5978f9c93770fac4758d0f13763642742c41b1ec539367268c5f0ec239dc7a68fed1ec639dc6a68f5b163a40648098e85193a377c68a901b15fe2b4c56a8ca1083637447a18ceb1f4601d43938f5e9f4740ac87b8c0518a6080458e85631f4630dc59790cc9d0b39dc6028c2718a53d0e5b08939140e23a48048c791fb943c648a82991ae5404654a81451dd526de73b8f4d203226dc5388aff1a2a377c64e89d713aa30ac7bd9011025243c420d8f62a1e3374481590bd0d55404673b89b714e22bfc68a8ddf193a3d8c80c8f4d18562cbc4e48a131a9a2d447bd89d513ae404468d90f10e4e3d7a808ca0515622ab480890bd1a7a071c3558f431c023cec7424c059e9a301460750179c9a31dc7bd89a9202e3272585cc9d161526de7268c5f0ec239dc6a68f4d203226dc6ef8d1520362bfc4d490131fda2e4c63b49b7993a2c2a5c9c12915622ab450290bd21ee271c5988f431bfd3eae5ab8faa980b274c7664f6393b239dc52889ad14aa40647b18c0514e22bfc68a8ddf193a2e4c4eb8b0f13aa1aac4db8c231ec639dc6028a7115fe34546ef89d713aa1aac52889ad14aa2e4c5878c91180a39dc52889ad14aa29c457f8d151bbe2e4c5878a09180a39dc5388aff1a2a377c64e89d513ae26dc7b186ab203229444d68a5517262c3c7be8e771a9a1ae45a88a7115fe34546ef8c9d0c8a258480c89c320521b547af8715166e3d6c6508e391c9613045418a7b0d5239cc64e8ba91a7a3e4c6248db70b06356c65e4a7b9ef629ec6e888cd163e3d9c6748c030592327a7beca7115fe35245c18d4d1eb61ae45a88ca10d5213045d48a97150e2a045418a851efa35245c186a91ce61ae45a88ab1155a34f47ef8c49165633627becf7b1efa35347ad8ca117522a5c5408a851592414c005814115293df60ae8ce300161a0c4ca8c971d3a2e047148b231dd63b6c7138b5517860a146748a03180615d47be8a7912ea36ec0f38f5e992340644e18be319d9308e6258a0f138629c457f852918460f446e64d718e9e333a611ca0f138635347ad86b90c8a1aa44b084c11ce639d46118ca107a23dec81490b1175a35246248b83197633a40888edb0f46325c3de8dba99772d8c63c8f09003e330268bcb591a2d29ee5d490ab1292307c64b89950f7a29ec65d49b79ec639dc6028a7115fe34546ef8c9d13ae2754355901914a226b452a8b93161e270c7a68c2b136e406473b8d4d1ec630145388aff1a2a377c64e8a51135a29545c98b0f1ae23d3461589d713aa1aac504852919f126de6258a0f0ada26dc3548c9112c126de6e689b716c22cbc8628dd69ae33d3461589c313ae3d6c35c86a9009e34142608b511ce63ac46138ca113aa173c59786ab219a383462489190b4e2e7c2c18f5f1806129c779800b1d5642f457e4c059c9a317c3b08f631cee29444d68a552032404c7c286b9161e43dc4e18be319d943de4ea89d70d55308e5078b5f1f25393673b8b1d0ac632aa809ce771a9a3d6c650901315fe34546ef8c9d1615345e3f08f029ec739dc58e856314a226b452a90191ec6377c68a8aff14e232ac62f87611f0a2c3c6ef8d1515fe183c1d58d4d1eb6406c6508ad315aa333c35c89c718da28248268cad166a37fc6638d1718d21b544b58f5e9ec739dc7a68f63193a39346158a51135a29545c98b0f18aa40645048c231412315473b8c9d203243dc57f89c715062cd460281291eee331c6a48dd116562e0c66c8c491a7a35c2602cd4d15fe282460286d5166a271c5a88f5f21be41343e18b26a1ef43dc6254c2398462bfc4e38a8715022a0c5428a971752338c00586831d3a2e0454a8da10d723ddc8268d49164e2e0c67a8f6d1c5136866718cb508fe002c74e8c190d062ea40ae8a9714122bfc4e38d4d150e2a045418a8516a22cd486f904d1b422c9c7af858719ea04147168ded094e) (ReplayFast.packedGroup 6 0x3d7e7b18c5b1d8632fa7bccde11ea234bc0c48a2d18b6328475b8271194e2b545698a7514e629c45bc846f0a063de465b876f0bea2ccc65489ad1c463e0c3498e891fda318c5d8907aa16728b475b842118aa31a464a89971ee926a662d8f63197e3b0c6f08bf318b6328475b857318aa2b545698aa907ea31446548a2d16e23ccc7198997192a31a284ecbad1dd9438665490a39d6e2b5456988a320e23f72727d02b18d12af669c8abd1b49269e30d8c5b194e29d453989a716f620fa789c687025228142fa8f0516962d24758cf3313fe37fa4d3c41b134e286c62d8ca7154a2a8453a8a7318ca2edc73681cc9c67062483549a798b62c1c7b150879df20d9c7754f4f898e2ec46d250bf827e4102744cc0f18b6329c5388ff09d6f378456a8ad3199e3282863cac10ae92cb650282af21a1380e5d586371a6938f658e85631e9a2d5c5b08c371c5e314c6ee50b997fa329c7ae8ba501d6097485c8f6ea19f1a446d24d219a8634824e6cc0f1ca6314c66d4fd59faa3f4a4d8cc85190215ca626cba7189a3be2641cbff19b629bc5368c0f135e30b44d650a594c63b148524c579a9a32fc7b18aab18ad37866a68de11ec6320c65f49ab94e23d447c24ce5930e3d463b08c5f1ea234bc6724d4d93b235327f5cfeb1ec526be4d789ab13623b8a67ccc81194f29646538f62a19b3d6c6368d431a4243344e98cf913a643347ad8c6d17fe314c7298c6d1a8634844e68c6d18e2158c5ff8c531956433c63b4cf99dc633e45ff8c7118a6158c7298bff18a632ac8678c769baf26cc6178a22939b2d6c5ff8c53137e2cc459e8a09184e32746348a130b9e27346cf88eb0e9a375c71e8e03165a25841b08e0d1b9a3c443b48a431401375e5988b5b0b9e27346cf88eb146e375c50989bf1412431c3548961009e3adc71f50c7937e2cc486350cf974e30dc61c823d219e3a2460f8ae4a19b350c6908f5b18da274c86689d31eb631b45ff8c531ca631b463885631a8634844df8b31217e42946ef8f4f0b9e26fc504908714262d6c5988b3d134e2f7432286a912c2013c7198e3f1d62375c51b8d9f1d6e03040ea8f13144a34743b482ab1c9d3d3e71e8961210d43367718bff18e2314c2b18cf9217e394a67cc5291412173c5978cf9219a3ac40274ebf9e263afc1b050bf97fe314c65590bf18ed26de76984e4a17f30dc61c823d217d3d6e6368f5b136e31b460789d31e9d3d6e58a8c710ac6274c6438cab18bd3a862fa8b06936f350c4db8d209e1f2e245668a949ca7309c6388cea9c8b39146438cab18bd3d3e6438c5f18e23d3a727cbdd1c9e394c7878be309722f8465649b7a186432c7715019998a3b0473bcaa9189d3d8e4ec8f631cee2a1c5408a83150a40644db8ea114e22bfc68a8ddf193a3d6c09489392146186c7b150a38bd2428c5418ba919c6002c4ca8c971ab233dc85a8f7b1a7a3122851cc4b140e428c503812913aa275c20d8dd11f2a05e487086aaa1473dec5d68cf70f562c84349834d188a325c5498a8f18ba335c85a8c4916ae0df4780841b0bd229c48518bfd0f7a19f43938d871be236cc6938bc317763f9a851ce2d00a209742ba4fe785da368a809c9c9166a331a7adce771d4229c457f8d151bbe32744db8f631a9a3d6c541901909822d4465089c9202637442f48fe7140e428c5038b5f213a1c9c4d450a39ef62eb467b8b21069a325c5478cd7214642d46248b570e4e42cc7af89a91ee227245a88a8715023d7c4d48919043e11f48059029167635245e18df09ee3246410f8e831806402c5a7908c9fcf3d8c7508fe70bd2404c6e890191cee29c457f8d151bbe32746138d4d1eb62d4465084c1136e2a0c5428c4b152e2ea40ae8ce300161a0c4ca8cb5192e3a746ac8cf70aea42d457e8c491a7a39cc024825d0b62333c7b8814f158e1c9c7ad8ca1150e2a047af8d871c522f0c5dd8d4919d21c0463d4fe78c363d8a5cacb951a4d3e465d18f9093532d448598f5f043e3c22809c41b1ec53a8673b8d4d1ec62c747508c9d1bbe345480d8aff202626a46758f5b19421c9c7af821f1fcd405e0488f00935339dc7508c9d1bbe345457f9013025226a46298d4d1eb6406c6508ad515a626dc7b18b1d0ac62a0c80c860f07562ea480b8d15203635345588aad140a106c87b8dd0a02f405c67b87ab1e8a307c61b89951aca30245fe8bd512ae41242a98f5f20e232b46018c0721d3045c3a090e89d433a8468a8ddf161540165179004a1ef3f7c87b8ec31a02315a76bc4c11dae33a45688f98936f39dc6a68f5b203226dc7268a7115fe34546ef8c9d1d0a37445938ba717422ebc6258a071942431449c8d4b13a2426c62950c59e9a30ac2608ce9184e0f5c62989d113922cbc8628f9c964f39dc7268a7115fe34546ef8f63164e423c60e8c4b13a2426c629508f964e26dc7268e771e9a29c457f8d151bbe32746158e85211e2db44ea89d72032374481586ab017a24e41008f630bd235345438a831d7239dc5388a83203223ac4dd8bf31dd61a4c60f8e2d132a43547a18c4a9d733d7c60e8c4b140e42c463e8bd518923ae458283f91ab237ac7164d4b940e42c46244c1d8bd229c45418a8502ba307400586831d3a38b412e8574964f39dc4db8e4d1e9a29c457f8d151bbe32746158e85211e3d8c5938d4b17662a045418a85183a))) (q (q (ReplayFast.packedGroup 6 0x4182744cf371c51269e62782af18a1316e4749060a04b34bc69b8c7718c640947fa4a7194e2316c4d3909519623a2430d8d789d132f8c69789a714e23fd47448c63154e28146978d4d1ea2378462d89a719622c4c8308a71155e2fc4635821f1fe601d47f68ff51d12318c30783ab19423adc62a8ddf15aa2b4c7fd868313c6305c8518ca9135635848488ec318ad278e6978d4d1ea2378462d89a714e22c4c8308aaf17e231ac03a8fed1fea3a246318cb10c1e0eac62f8ca1212a3adc4698c551bbe278c3418c17154a35842379005149a106c2a98dd11f9639245504aa794e2269c84a8c5b1962278c5a1841b1ba142464cb90909ff737846508eb7025235948248b671e092a863a08d98954b37844d38ca115323adc1a78ad515a62a945508c29170631946e38ca917d62d545b38dc897e32fc44d38ffb14e235bc84a4e899d1237846a68f5114e2269c84a8ff518be316c650906119622c4c54d8aaf1d6e278c5538aa3183629c44d387272129306e6358075043e3fb47f98cf7175a1eac1a68c971e8a306c0058b1b181235945ea874b087e2ff48248d3120e23f2c8748a4c9fc33b0c62b4e899ea229c44d390951fea317c62d8ffb20c232c4589823d06ce2c6c6b780751fda2eb43d58e891bc23d4453889a71626418403a8fed175a425462d8ca119622b545698fe114ea37844d38ca11ff629c484a8ad515a606dc8708d6e94eb3fcc6048c1320f53a2610f8ff31812002c3418c971dda37845f98a71134e3fd462f8c5b19423fec65890951d6e0d3c4f18ad515a635bc20d81b71ba232a4724907115f6245452649a7934e158c6558c5f1d1229d44d78a73185a26b2750c5c31da526ae5528aa117062efc0888dbe934f269c75089aaa19f325c8674ea19ec6316c2b98ea11d821b546f08c5b1ec642cc62f85731d423b045598bfd19423adc1a78f791f5241245838c5b1ec615cc7508ec114123adc35c89c3112e360a583cd47160e42cc62f8f791f523a4c4ca9078960f2c6c5ae81251aa2174c5838b710ede37227bccc5b1ec63de48598c5f0ae63a847608a0915662ff48698d531d6e24e48588a371635434e75b893916a62e9c7d48b57893e3c22559cde11d6e24e47b18c5b0ae63a8476090b318be2acc7d4849f14122b4c6508ad51fc23c245a98b5716363de46a98a3695673de47498995209d26a65648dd89d43282475089331aa226a43c98d46935308e475b86b91386360a749cc5b194e29d45398e92946f3de462d8ca714ea29cc7e18e230d253a868598c5f1ef2316c6538a7514e6388c34183d11f52255c82750b394ea3a244d78a73185a26b27afcb6910fa41fa7bccd2f14ea3de46318e89135e29cc61689ac9ef337846508ad515a63de47a88f5f134e316c7b18cbf1d6e04a46538a7514e629c44d689ab1c463e0c50684e51d12317c8598a7314ea26b47c18e8918be32ac2b18c5b194e388c35789a7135628347b18eb702521ae42b98aa315423a845398a75135a3e0c7448c5f17623d8c4d389ab146e26a45598b1b1d6e04a469e4ea19aa23a848698f051d822d7c7d486371b7942ce7f68b6513523c147618bf319e61d8c69e8b1a9ef332a45028f791ec528961198ef8968b28845128b449d5f281486849b7936e36924d4ce8918be283462d8eb7127215cc5fe83030f723ea4760821f1e1128de5398a75135a3e0c7448c5f16b22d7c58d8fa918b629cc53a8ca71c4613946f18f63197e26a451b4ab394ea29cc62d8ca71c4613946f1900b15662ef4757500b8ec6165c6794a37860636946798bbd0ec62aca7afcde119422b545698f5f195228dc8058f51134e3d8c75b86b918b615cc5388b652166317c65585631a923fb416486071d8235444d58a0d21a5352653a8a73135e30b44d650b394ea29cc74489af185a26b2805cd2f18c629d474489af14e630b44d64a37946e402c75b8129140a3c12805cd2f14ea29cc6318e89135e30b44d64a379a5e28dc6f08ad515a6316c7b18ca11ebe32a42b9900b1d8211c47508d510ac632ac62f90b2946f318c859500b934e26ac8598de11a5e2b545698c5b1ec632847af8ca914ea29cc62f8c631956158c6388c6d160e17d46a8853b0c0e18ec64a8c7520163d4475b820114e21b547f68b33146d402e4d78c2d135926ae4d58a7514e63dc658789aca16729d474489af14e630b44d64f5f9a5e269c7b189ab14ea29cc4d68f83161e3a246318a0d1ef32d9c75b812918b63c141578b0695171b5454549a794ea29cc4d38c5f1d1226bc61689ac968b28145a24d53997e09147614ed1966237fa5a2cb3d02523c1478b8b4b168a071c79989b51c21289e5bc8a270ff203dc79949a78c36378462d8cab0ac6351c63889a717d63d8c6508eb711a615cc56a8ad317c61c9c2a98ec115e63b447a88c5b1956158c638855315e6106c6a88f630ae61c9c7608be31a8e29cc53a89ad1f06329c6a98c6d134e2fac75b88d314e23de408888891fda31d403a88171232366a768cca9214641c46018c070e8224646cc4f799ec632fc4d482e918b615cc64a8bb91ef231445628bbd1da126a662d83f51d85269e30d89a71a8e158c6558a7518be3a244d78a73185a26b24d3c9a718b63d8c2b98a7514e62f8c393841b0c363b044d48f5f155231448598f79192a31c42b18cab18be3a244d78c2d1359) (ReplayFast.packedGroup 6 0x35d27efcfdf195640846588b5102521ae479f89f518f63e9c69790351aba27d46588b5118f63e9c69790350252358c7184d5d9fa6270c11c8a0d1aea3c5c4dc8c569fbf32c45a881290d723cfc4fa90611a6e296462f8c771a0640d468f89e718ae3f4c11c8a0d1e3335d44dc8f169f4f41845898a591a06347c7d38e2e98f732c45a886b91e7e27d48308a5918f63c647e78cb116a204a45ee8f3f13ea425459283ab155e2aac502903521a23adc58d8fa906162e8c604800b132a3a645918d11199a3584627909118a131ee6978c7a954f418452c8d031a3e0f447e94c7b9a06347c4f38fd30472420e67690131f593c666588b5102523cfc4fa90951ade34bc81a8eb71f5205745d48c090d06305c62b903507d632c45a880bd0252320459283ab1e3231ec8414c57a0c2279462a8c569ea332c45a88f3f13ea425459283ab155e2aac0ae8ba91812002c4ca8e99164634446668d612122313c6284f3f94b227d459283ab18da418469b8f3f13ea2c941d58c6d1ea22a9c7ef903518d23b1c0e985631956317c6b787931f9d3f7e4fa8fdf154d3cfe63b8d2f204a340c6b78cb11a3e32ac4f38fcf16a23f4c2b186b91412074c6ef8f3f1d89315e4ea89d703f13f7e83089e513ce32c45a88129140a2abc5558f1702f2313c7d68c51168a37fa553cf51212a3fac83e8fd3154e3fac7e98f5120fa42548308aaf15562d0c2fa8d2d16a2313c81386b918be35bc4f38daf15ed2a9e5538a0520c22d4435c81291e2e1bf44f38be31ae92a9e5538ca11fd6281452b8aaf155640544ef89dd02523f7c7618c3b1e26315a553cc5f1af235bc3c98d449ea304947a84fbb932a2e366ac8b23171935be8308a591a06347c6b74b8d8f462e32823d0611c6235be36a8fd293ef32046698b51069e2abc5558b671a0e2d366e48c4f16e231425c6cb8d1b753d4659283ab18da41846bc8ec503a6158c7ea86d512663f3a5c6cb8d1ea22c124fac41b13ea2d344fb861b1ade32c45a88129164a0eac6368d37155e2aac7638ec503a6313c2b18c511956287463b8f13208d27d65578aab1ade2d345168c4f18a12d366b78cb10e4e3f3c2a9861b1902334c5a888d308422f8c59283ab18da34dc5898a59169a27d45028c771a5e3eec6558d03154e417c2b18e2f03a635946ef8ec518d21a0c6568c171aba35846148b8315ea41c42e98d07161a302c6038fc715412d366b78aaf15562d3430d8d6f19622d440948b25075631b469b90a31ade32c43938fcf0c3632045898a591ec22d442108ffb17c62c941d58c6d1a6e318c6b787271f9e186c6588b51084232045f18b25075634dc5898a59031241ac81a905918ee34bc7dd8af51956340c5538bab1a82158c7178c9903a630a46ef8f751ac141ae0c48d6f19622d440948c811a6e42448358b4b16e22bd47f08d6f0e4e3f3c6588b51164a0eac5898a591ac2425c0948f04a12f34bc7dd8d03154e2eac6a090971c5d3f866ef81d30ac632ac7828c7698c731a464981d30ac633ac6558c5f18ee340c5538c631c5e2bd45d48d41193230a46b089971ee9428e7638ec503a6158c6558c771e2640d48234b4d989e31426aec46f1ab9411e8238fac9adf3fec8128ff317c62c4c52c861b0836154c6bc907d1f9628146b78b4d155e2d2c8518c5f206e32845a190151c663f82851cb6516b22d9c5a48b53169634dc6298b1314b2340c4ec8e2f15fe34546ef81d30ac630e46048683182e428c8308b531812002c61f833f169228145898c0f14b22d44094872d18aa2c5c7d68179121221bc78b8f8b13e22fcc5e58c870bd2279c72f8bef17c22fd41558dd914062d1a851cb431942428c2608ce918523f3446685031f6a11bc6544b4da16e317c6818aa71c5e2d345a881291e0605e48098fac969b2ea45a18ca11e0a04a474084c120a60e9c3418c7b169a305c7e685d3207535be30d8a05083641f46bc8727179241846b789e319462d245b2812918aa26c47d689bd03c132a665b8e390611428e5028aaf155604a462a8fdf1f593fee69b89ef1ff631dc5af8a0b21461c9c20d89e320f9428e3938fce9ff727bc7fd87271f9d316e5898a591a06316c71750b7a0fa40dc6508b43216e40524f1caaf155635145a881291e0a17d46278af69ff7276457f8d151bbe074c2b18caa9fef334c3a786e11fed318e5028cb116a204a45b38d4f1e2933960a7807915ad2c5e52b8a53029e01e458b8e5c9f7734dc63b89ef1f513ed61f58c7a93df087c8305059955e2aac82c5039976240e461449f193e227bc7024d4f955e2aac1578fd09d632d147585035955e2aac81a4fad93ae27540fc4f51979e3c5a4d8c9d305f13fe65388ff91361353653889b09fbf3f7c6a64f859ea23e12635cc6b1a9932165388c850ae632047d68d4f1406328c0c48fb5159210844e485a717c60f4a7e6ca711f993fb67a88fec98e729c43078c731f763b02692ca711a9d2bde57b8d4c9bc334946f04e3199ca38c26f2ca711bc939765388e5c9a5f34bc6314ad794e22b5a6faca711be937de5388df69cc729c47314ad394e238b26f3ca711bcd38965388e2495ab29c46424ca19942378257fca7115fd2c965388b2498ab271c6634eb796be282c78249bd82f239542fa8f169e332d9c2e98f19137a36425f8c14f199d41266f090491941410e8218aa780ea)) (q (ReplayFast.packedGroup 6 0x33fc3d58a5714a63ea4827800b0d06325c712902721312bae5578aeb20c637b2821d04318be1c9c81b8c571f523f7c20d8cff1686413c0058c97171a32c46408ba71942405405e8fed02ba41948188fc315ea2fcc2e98fd0a0cb1c9c8218c5f206e315c7d4901b1fda05742f48fdf083633fc5a1904f0016325c2a99065171a409c6588cab0ac6074c6ef8d15190226546378e8b0d0638846bc83eb196a306419f8ba7152e328480a834f017a2e1c59283ab163632246588c8119a6341c82c8b4c99132bd40db8eeb016a20942c78a95158e3ba47318c8918b63b2477e82111bda362c57588cd1b4e2efc8114c5b906e18046fc4fd19af22abc5558d671fa1409e6588c8119a63f7c5d38ca1202a0d3c7a28eed204e2c6a821c727168635e47ef8d3718a62c4c52c8d0313b2410c7178fcf1a8a316c57f8b5119022e9c20d904f1a2a02f483e800b1bbe40ac64b81d31f5a158c2a98fcb121221bc7028d791fbe2fcc0db8fa307ae2bd2702c9b51dd630dc5e78e0496872d0c81b8c571a023fb25a1cc5f2086351462d905f190134067d48b17962e0cfc8684c57843e41825c6c9d915fe34546ef81d30ac632aa702c33d1c0926d67ef904797423f0a832cb25075632b48324d79a0362c941d58c6d1d8a074c2b18cab18be3fd480d8d7919622c941d58c6d1d8a074c2b18cab18be2d4435c8cfd1fbe41844f39047203635e46588b25075631b476281d30ac632ac62f8c8119a62c4c52c8f6116a20d3c7ef8d3718a6106c3938ec71f9e27bc8218ceb0f5643447a2800b186e325c813909ca08f3f546b78fa71f9e36d476386b51b5a32b2813cbf3036e2bd46838b4c99ff2c941d58c6d18d233fa811cb25075635848324c5ba06e3f3c62d505b8812416a80dc61b203540de55790369843418452b90231841406e3c9901aa0470f444748e31161d406e80d8c5f155e408c4fb903798d63f3c81b50239fbe2eb480d8c5f194240541a79095164a0eac6368125204632c47e78c811956345c66985631966074c671815d20be31a40058995204e35648235023824a0c345f18fdf175a406c62f8ca1202a02f435c909513ae418452b8feb13aa40dc7e5907d1fa6351424f8fa919c6002c19f8b17204e2fcc0db90230ba636446c6886f1b5a26d461d504797e606dc57a85d31a0e2bec5fc8b4d208e2c6a5a6c5d3155e2aac5a65027987e325c5648dd9104a3baa80dd06114b22abc6818d6f1a3e279c7e9879318d63f3c5a886b9024a41f41868dad1f95316e62f8c5aa1a33f7c5d3815d1811316e62d8ff2a08f08f43d18bd293ef27dc8234feda0c22c4c03a8fec9f67298c7d95043962629648214fd796c63c027a8d03718be27d684a8aa71f4e338c7f94f3f9292427277dcad3159e3bea5a6cb5d169940965b88e329fbf3f7c8128c5ea0473d546558aff20453f7e7ef8f3f196241f44fa8d6f12663512812cf3f196227d484c90949e7f3f7c4fa90951a6e314c6968b51190204a479f902513ea3d447e78d6f1a5e28144fa8f511f9e345c84a8d6f18be3ea479f8d2f1fae27dc8238d65132a2c941d58c6d1fbe32ac2b181d321a231a2812cfeb204a41f480d90271fa6345462f8a0d1bbe2a9c7d381d31fe6158c7828b6716b230dc2c18ba915ea310c3038b8d132a3bca4fbc07520c143465a881291902434458d8583171a2fac30389f715e93f5e82f8c809ea324cc7a84b8d97462e327a8cf3f1fbe2c4c52c89f51ec22c941d58c6d18d2324c0e985631956317c5538fa71ea233aa79fcc8116a23f7c79f89f5164a0eac6368d3717e63f5c62b8fd716a234044fa9061155e2aac5a18ddf03a6158c6558c5f1ade3eb44f28dff144224cc6278af698af31a483e8c9303a6158c6558c5f18ee315c6b78fa71f5a353c7e78f7715ea0b2480e4b439a5a27d468a8aff1686315c65590b71f9e35bc68b8d2f1966353c8244b439a5a345457f8fd717e632045a88f3f13ea2c941d58d3716863c646968d1515fe311c6968d1515fe2fcc5a88129190227d484a8ba912663f3c6b78c5f1a5e353c57a86071a6a26545918c6f1b4a2e6c69e8dbb0f462c6a623ccb31a2e24cc7e74f199956317c63b8d6f1f5a353c7e78af51eee1dfc80e4b4393ea41844998fcf00ea411a85bd05d1901315e64089f518be35bc82e8fcea03b40e46b04d17843e41827ebcfdf13ea2c941d58c6d1a6e3f5c6808a0517c6345a7ebcc771a5e40946558d6f1f9e158c0e9893318d134064f390609a2f2d440948d1717e632047ef89f5212a2c941d58c6d14ae30846808c5f1fae32ac58d8d4f0ac62bd40e98ba51fee31a480e8b510d7233b280ecb0f217a05e47188f950f46181c7d4901d1ac934065a886b913ea29646818d1f19da3f4a80ec995164631bc80e8dba9fbf3cfc4fa8fdf1fd63f4c4e182391a022d4435c8ced18ad340683089f513ca3f7c8128feb1fa6283479f89c31a023cfc7ef902513ea3fac7e99095216e317c5a18f19098235bc6a289d915fe34546ef81d30ac62a9c7f98fa7141a08e44e18c471a36013c6764c4799422d0c5d48d3718a6311c68b8ce9186e30e467182c91f7534067d68d0109be39547004f19941a08e44e186b902523c6462b50b79fbe40944fa8feb1fa6283479f823913862f7484a90b713be27746509037169240545a18c550d7204a478b81f91372) (ReplayFast.packedGroup 6 0x31dc5ff4cbf997e3d8e7b18fdf9fbe294c84a8db51f4e27dc6108c5f1f5240dc54b8ba721a2002c3418c971d322b942c790431266051452c4ae594a642546da8fa718be30847d490d100163a6464b8fdf174e42ac5724a5996fe3bb26daca53212a36d452c8c5f206e345c6808a5918be35bc67f8a53212a406c6da90371a2e3ea486889951d22002c7528d5f196a1a0c0ae8a97202a02f47ef8bad1af22e1c52b8aaf15362fcc0db908115a22b1c6c3904307aa36042c783171a6629f415d8fb51e3a408c8168bc31d1142067ef8a9b036e2fcc52c8c5f1ade33fc5299095203636d481b8d171f5243444ca8e911ab21a0c7108c17067e057480a80bd1dd22b4c12e9081203635bc529909514b2317c6da90371a2e3ea4868800b1d4a243c6c050819cca42047ef8bad1af22abc54f8a9914f214047da9023170631946e38151171e41ca54dcd6f14a6425480d8a5918be36d481b8d171f5243440058ea51abe30fc64b86831fbe2eb454d8a9d1dd6360441285011bb234c4563890f15a535be529909514b2317c6da90371a2e3ea4868800b192e279c7ef4a599b6a40545298fdf14b2340c6b78d1f1f9e35147e98f5117c6002c64b906120fa279e2848f3ea0c341844f386b9210635e280acca114a62abc5a8901518d6317c6b74db59fbe2eb46508a531af2406c6da8da319623fac83e8fd30472270c6d781b70f720b2458690390d7225847e684c1202a38d48078c5f180627d45dd8d2c9b5f406c5298da319623fac7e98d7913863f7c6da907d047241846d78a3b161a1ae432289611bc2330471a8a2f13d20f4c0c48e549b5f35e45298da319623fac7e989c31b5e3f7c6da8da3196241f45299095194235e483086b90d5225842608ca5199e39d471c8ce91a6e27944f48ff3163e05747e6881d17862f9a696c99518de3692586cd7914a6368c6588feb1fa6270c6d74da39fbe36d4529909516a2320435c834f19a641746d18c0704ba119c0288b0d1a5a2bd44da8b6f14a64254028846704ba0d3464b8e6500162fe48688b13154e2d8c00f8c5f1b62364c2558cfe936b26d45f9814515d62dbc6bc8a2f212a01441a78a9f15322a9c5b1801f18be401470c8db11b92408c5f68bf917d6319464c8dfc95d72c4c54b90d10d060cfc8218317210126d66408d2d15ea334c6d18c07161a294c84a846704ba41745a889390d723f7c5d689b51dd6140457590d116262a9c503801f18be3eac58d5081a1022bae0288995067e30647488aeb1cc934b66bc8c8119a6368c6038b0d145e294c84a901b00a2119c12e8ad120ba2d4430e86b91fbe2eb483081b7059240e46968a53212a0144233825d1fbe153423f885f192e32d46b589b51dd643445fc8bcf0a022c4c7378aa71796317c58d837d160134b66de8bed1dce18a401e82f3128e325c65a8c6f1ad626d477590d11b4a2fe45e7850116262d547378aa71c322f2c62f864b16022c6a6d1cc8120ba3f7c5d68a531462302c5d98ac71b4632045188c0b158e2ecc5f18b5112721ae46968fdf1b6a2eb452990951af22c941d590611a6e2c4c868800b0d06325c821858f1dd62fcc7ea8d79164a0eac6368aaf1556377c6348d15204a2bfc6278c509fab074c2b18fd5138633b466889e51f5a331c6494da395ea06dc1648bbb1b4a1a442728c9720863fd62c78eea96272c4c52c8a531ec235e459283ab196633ac7ea81d3138633446ef4d3796c605b468650439fbe406c5c38ee11c4d294e3938a5318be27648218fdf1a6e314c7fa85e91b4627bc5038fcf1a8a2bfc5a88c811a2a24e46698ddf03a6158c6148bfd1fee3eac57a8c3716c60c2c11e87a31a1a33dc603834d15ce397a614ca5318be368c4f78fcf1a8a2d442108c812086106c83e906113d2279c4f2901b1fea17a47ef87ab175a35e45f18c291fbe410c5d68d4516a209c420d8fcf20fa17a43d58d79170e295c58f8fcd17063ffc7e78d4516a2106c83e8d79155e2aac5f99025189e2bda7ffd07b0d26325c6228c1f0f7a0b0c0088d271baa1e8c5498a8f1e6e37646f8825d17862b4a614caf5036e41ec3498c1f182e38840088c291baa35a47e68a9321123ffa6d1d06114a6317c4f489e51fea3f7c82187ab083635e46d1906114a6317c52c8b1313d2279c80d8ff50bd23d847ef90430f56106c5d69027162629647b08d79164a0eac6368bfd162e3fcc6758cb103a62d446408c6911a60d3c6698ff715ea0fac2e9907120b22bec6cc8b0d21d5409e813904f1e8a05740058683132a306465a8f8f192e2c8c7488e8f15262c2484e8825036e3c7c6fc8ad31b0e337c7f38db2a04f3f7c821901b0aa62f8c20d8d79164a0eac6368ff319d632c40e98b511902377c634842111a6334c65690271fbe2c941d58beb0ba6140c57a8d61036e40e2813d0271fbe410c5d6901b17c628c43a08c0b1b32228c57a81b720f61a4c60b8e21210a422a813cc07161a41c48078af51ac206dc08890389b473f3c6a28ff320fa2d4464090d1162e09c40058c97213a06dc78f8af5163e3f326fccaeb1bf229f43008da31a453c7e7ef904f0016325c5848825132a3a443418a571e8a3cdc65a815d152e2eb45c38aaf1706337c5ce8a7d05da2f0c78f8df915a5294e52b8a53206e409c672821f20c133966808fa919ca379a813d03720c2087c7ef90430836))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0454a4e1b9a423fc47c28c0d94aa2c3c6064e1d989e2c6456a49f994da31866308ff09fb73f7c64e8f611bad39ce51d8ccf1941405e63b8a5319b629bc5368c0f2159438e7ef8693069a389c66b8a5f1b6a388a7c1ca6f14da42b2660cf631fbe04a42608ca31942330468d878b1a6e33a47c18d1d1476333c5638e2d10c237848718ec117fa2eec0718a0719f235341d58c6d18e2158c6558c5f1a06405c7398fdb1fbe3d8c09484c1194632846608d1b0f1634dc6748f831a3a38b44308de121c63b045fe8a3b199e2eec67c8d4d075631b463885631956317c681901711d20f446fd90cf13f238bc3938d209fb731e463e8b5316923f6c4e08e0b17da42242728da5059238bc5118f869fb73f7c0948d1d194637846a683ab18da31c42b18cab18be33e486789f91977317c6818e2f0e4e34827c1c129098232846608d1b0f1634dc67480e3140e34347838b5316c234747ef8f630252328c6508cc11476333c716821f1d8208a41e88bbb19f237846a683ab18da31c42b18cab18be340c80b90cf14de29b44fc8e2f1f0626b24fccfdf14da29bc0948ca319f20b246d28b7b0d21433e5298ff11f0e348416490cf20f533060948de1202e32844308b6b194a33044fc8a0719763f6c7b181291a3a328c71689e9014638747604e439956314c63b8c3720f603ac64b869119e53f6e7b18cbb140e27e40948ca31bc221846608ca1194a405c7168d1b1d762dac7ed8fdf1ec604a46518cf9202e27e46f08d4d075631b46388563195632ec6fd8ca1194a317c6818e2d043e0f447608ec307ea1c9c7218d209fb7347470e8ec11fb23f6c5a58b491c3627fc7074d1d99460fd47614e1d9fbe04a46518cf91bc235341d58c6d18e2158c6558e1d1fbe3d8c0948ca319f237846a683ab18da31c42b18cab1c5a280c5628c51167e3b0c4fd8d1b009e048c5f187271a42270468e87691af5387670e8ec2a1cf439c66d4e1d9fbe0a3462f85191242376429a884d18de33cc1648fc11f0d27ee6fd8c5f1a06390e6078e2f1fe2336c5748c77192e3eba65dca07025237844308cc11942346c3c584c11d02048c5b58ed719d23eac5b18b6f19763cec4f289e91c8627ec70e4a4b94463e226fdcbb1175e385658a8c7719b527e67b18129194637844308cc11c5a23a44fc8b75180a31424fcc1291bc221846608b2f16c2346c3c5812310c22dac87690411e7628fc72189f91c1d405e7b190170252328c6f08e811c2a375c7168dfb1d82346c3c58a4b180221846608a2b16ea04a46518de11a9a0eac6368e81126631a42fa8f350312401a525cf63202e04a465183d11a4238b46fd87271d8137ee5af8a0b1942087c7ed50179ec604a46518b5f141638b465090171fbe303c0948ca31d0238547618cf91bc235341d58c6d18e2158c6558c5f1a062d7c5058ca11d76219468d878b0982274c6438fc109ca37ec51d8c79199e23a47178ee31dae33a47808b71055e292c6d84dfb9fbe04a46518cf9181e37846a683ab18da31c42b18cab18be274c6438fc114de29b45bd8e811c2a340c6508ebb10c23294660846714562dd46fd89e911d2386c7178ae91dad37ee0948ca31d862d7c5058ca11a361e2c7848eff17fa3b5c5ea89210a3237ea80bcec1043e3f6a771c22917762ec41648abc980b328c5548ec2944729bc5368a229f7f38b47df8ec299032b446528ca097cb29146604f5580ea3fa2519ca3320e2328c6a64fdd9ff228d65198a351fb93e8650682af16ce3c1265fccbf1f422bd47aa8d4c939f1c5459b8cb69a4b3d8c5548c511a4a2c647164b41881e2b4c563814f1bb134fe69e8c36a19326fc8644f6794663d9a759c7c70fde3aca879ca0f138643ca7cbc9bf1f2d400e5b8818920052a2e4e08a8aa13f281c84f507b975a41ea61dcd3f18753cf65a08f3c9e4f2d047934f3b939e3cea535ca6b1fbe2f9279bca691e6d2f7e5308bde9d8732fc6408ec29c5b32042b94f4f977a3d3a538ca711c592a2e59b8a8aa09b270c8265077938641da85acba3216941d651790749ffb0f447fe4f6f974a3dba7d5ca071f5543764df90dc9ebb3d746535029939240a2845c6e121153e565058f949f1330147c44d439a863b8a85dc51919e538ce2fa8e32984333e465389f71f4e2bd45a8893902522c742b189a71a7a2d4c5d28bab176231247818c3719d6024462989d11dfd3e9e7b18ca716a204a45588aad16ce313c62882af1e29269e5428a830aea17a44fb8a7f178e329c5a8893902522c742b18cf9134e2fec7d38d3d1842314c6138c37217633ac5af8f952172405a610c9f7194e2d4435c8c0d14aa377468f8b0f13822f8c6ba4fa793ee3e9a4d3cf6319f22bd46538b5102522ac45568fa716ce269c78249f7963a158c6558c0d14aa28145048c77161e377468f4fa7994e2d4435c8b1d0ac632ac6068a5518ee377468f8b0f13822f8c6ba4f65994e3d946244e6795062ba474c8c9717622ae477589331a212ae618381b71a212ba67ef828d05922ec4028846714da29bc56887bd04f620fc314854d0d2242a46de8ee7170633345df8dbb1b4a34e453c82ed060e2ba46468dc315722edc0e68e671cda2a1454185749cc7270405186d51c0d396e72d8e6317763c727f8cff1181d36d65338a69160939de56a8e771a49425656a857318163202529c9d31956) (q (ReplayFast.packedGroup 6 0xeac6368ca319f229647518fdf1ec6410c6518e2d21863b042608ca11cfe300c6938ce71c7633e47c083ab18da31c42b18cab1d76410c65190929d77405c5b290cb1d76219468e8ce916de4292751ce53139a314c74fcf831f11410e7ef8ca3194239fc6678f81075631b48568ec518e2158c6558cf92086405c5d38e9ea0873d8c6518e2d21863b042608ca11cfe300c6678d2719ce38ec7c083ab18da42b47628b6521963aec4328c0518a22dd474f8bab19d242964ba80771b91430e7c083ab18da42b43c98ec49cff3f7c7b18d2719ce38ec7c083ab18da42b47628ca319f231c42b18cab1c5a320473f901716ca430c8658ebb10ca42947ef8f63194633e47c083ab18da31c42b18cab19ce38ec6938e7f202e432c75d886516ca32047168ca109822eac67490431fbe3e041d58c6d215a3b146738ca319f231c42b18cab1cfe405c16f90c2a0873b0403b88a3208542968528ea305be3b02852cf81075631b48568ec5214a414c6504ea39942130479a8adf1a3a33a256fc07711462dc46e450cb96ca28147824c33971230ca861cfdf1c763e041d58c6d194633e463885631956317c4ea8d031a3e275c68b90c3219630ea73fd0ad19463b0c7c083ab18da3b141228e7e9a4f3e041d58c6d215a3b146508d271fbe2fcc6518f81075631b46388563195633e456f9017174e3a7a693cccf1ec63f7c7c083ab18da42b47628ca318e2158c6558e2d19f230146288d27202e17d40928c6895773ebc7614e9f959243446704adf97e632842608ac921a233845d58ce91a230abc79a4d2797e63e041d58c6d215a3b1473fcba7159e43448528e7f1df14296852800a9cff1d2c1b38e7f1bb13a865668bbd1d41397665188ab1d8542968688ac9194630fc6ec840f1d85338612e8fb119c23762619c68318662e665328a691c5130967d78c251bb137ce6228df299cf32846738fdf194633e46718ba91f020eac636800b132a0cfc64b8e9916462e6452d90a51cba29945338d271b761dec6888ec3048a3eba5cccfdf132a2c8c0058683194633e45d48a971f020eac63690ad1d8a31c42b18cab173229945338a691a4e36ec56f8e9f1752002c64b8ca31d8609147d74e9fa02e3a7c5c48acd1c522aec7514e9f9ec63e041d58c6d0ef631a45f5800b1d3e3b146ef8ca31c5a32846f084c118a217d45cb8bb51f020eac6368ac91d892ed67518bd9176a044467489fd16ce21840918ebb1afa21945158dc917ca3652673cce717e23592751cea31d2e078c2d78bde95bf3f7c5d4899516462e645328a671b7629a43418e210016325c54b8f81075631b48568ec5194631c42b18cab19f22b7c8568f81075631b45cc8a65132a2c8c5d48a671a4e36ec3bd800b1d323b145e8861b1a212b7e80b8b871c522b7c1dd8f0d059236247878ab71fe92e5e7c083ab194213045b88b7919d204446b04b999fbe002c3418ca319f22a5c7c083ab18da42b47628b7b14be2e645cb8ac91c4d2e667ef8f63194638b47c083ab18da42b47628a97001633e45bd8a5f1e1e31447618a5d1d3a30fc6718f8918a631c42b18cab194213045cc8ad1096605fc601857516ea28ac44c8abf0cae405c61b8b8b17da34f40918e4117fa26a25c5cf631fbe328c7c083ab18da31c42b18cf919c63e246298c371c5a42b47628a9700162dec52f8f0f18a22e2c7ef8a2b16ea328c67c800b16f6298474b8f81075631b48568ec50bea34f40918d7d17b22b240f14b8b824a31a25cccfdf19463e041d58c6d215a3b1454b800b19f22dec52f8f0f1d8629743418ce3175231c42b18cab1942333c6528acf1c4e2e1c5cc8b8b202e431c7cd8fdf1ec6328c7c083ab18da31c42b18f8918a630dc5ac90ad1d8a38b46288ec3132a31bc5918ddf194213042e6843715b635847608b791d6a26547458b2317d63a047a48f209d03349c3bd8d3d18d23a042fa87f9074e2f8c6c64eb59b662af475a8f63194638b46288b791d86328426082f50ef6345c55e8ce91f42209c5b382af1a013ad66748d3d18d21dbc4138d009f372fc463f50c7932a35640058e9d0466195c8638c9a9a03228c75d88651b91338e7ef8fc10d06338a71dcfdf194633e47c083ab18da31c42b18cab18be340c7c38e2f1f0529667c083ab18da42b47628a59024a31a2849c2451d8535be5038cc11f2529664ea8a591a2e281c4e083d11ade424c71d896117c6360a849cfdf19463e041d58c6d18e2158c52c8d1707a233e46558c5f13aa281c6b789c1215a3b146818d1f13ae30ec2948dcd1a02424a71dcb3507a227046508e3b1f363ad471f9093147e3f647884cff9d863c2e28c8ccea12725843228a0716d637847848f0721263c2a6b7cfdf05b2341423e89c1194633e47c083ab18da31c42b18cab18be340c68f89d71d6a37342948c3a9a033d8c6518e2d19423f643c98ec09a2f3f7c6518cf91f020eac6368c710ac632ac62f8d031a3e348470d89f9161f29bc58789ac94b33e041d58c6d215a186c76250439b922dc479a50ad9fbe328c67c89b3185e43648564ae59fbe29bc5368e6c9ae31b846b850d1994201e45f84eb799823ada81bc7691d663842641c9e1190539de85c8e769f7f3efc7b150b99ec62c647df4f359ec6328c6028e2d18a13e066518de11a99288e6818e2f162a288c7c04f699ed23d8a707cb81150a) (ReplayFast.packedGroup 6 0x3b046608d3d1d4538266518ca120ea3b5c68e8e2d1fb23b045038f81075631b46388563195633e47048ca120ea3b5c57c8fd917f615ec23e8a07198229645af8a01194632847168fd91d820f447654a0198f23bfc6958a2f0b4e3c0c4f98a59139227545038b6b194633e47c083ab18da31c42b18cab18be340c68f89d702f224f461d8a01166a382a704ce0911d20f446fd90cf199e27ec7614e099946328476b8e2d1fb23b045fe8e091d8634745b08b531c76328c7c083ab18da31c42b18cab19f23c2c3488c971f5e405a704cca319423b5c57c8d1d1c5a3f647608bfb17fa29642bd86ff08fa2dac7c083ab18da31c42b18cab19f231e46958a2f0b4e28f47ed90171bbe2ebc7048b2f166e38ec6b082c9177e36943488c97157538266518a59139234747168e091c1a382c79d8ebd1cf62cfc6288bbd158a26dc6518f81075631b463885631956317c67c8beb059233bc51149b7936e2f8c3c98bd907a53a8e68e8ca31f020eac6368c710ac632ac6508cf91bf6433c66789fb93f61c9c6904f0b859232847718f0b19e53c3e6518f81075631b463885631956317c6508cf91446405c7618f0f194633e47c083ab18da31c42b18cab18be288c16490171a3a14646798ea30d213c3e6678ac71dc61a4461f8f0e9d47325c79e4ecb994633e47c083ab18da31c42b18cab18be340c68f89330e4e3b2c7518c68a0eb275423e8a0716d6328c7c083ab18da31c42b18cab18be38b46508cf914b213047d58ff51d8241d447483d113d227946828f011a1a2f546408ca518062f5c68289e513d227545038b6b194229642608bff19d22dbc8468f411d0e2cfc79a4bd79f12386c7c38bd713aa29645b7908d1e823a1c59f8f3497af33a414682c917ae3e041d58c6d18e2158c5e88e5d1c852f5e52989f317ae2dd479a4bd7a11a3d047434bff91d23e041d58c6d18e2158c5ff8c53186e2f5c72e80eb051a328c7c083ab18da31c42b18cab18be33e45258cf30592288a5ffcca319f2336c6078f8297af119c1e888e917ae328c67c8f81075631b463885631956317c6818bff18a6309c64e8ce7194633e416487a31b9e345a673cce71c5e31a405c8d2097ff328c67c8cdb181e3e0a6e7cfc102ae373c16d8d229b9f18cc6e74d0587a223a44e98ca3194233e42608b6316be33a468284c119422d8c6748b5f16a60f4447490ce9a0b333c6828cdb17fe303c7c14d05851a328c7c083ab18da31c42b18cab18be33e46298c77186e39740758d050d22325c5258e1b20f63e1a682cca31f020eac6368c710ac632ac62f8cf919e60b245114a4b94da29bc5bd86909977319c00350cf84522eec6518f81075631b463885631956317c67c8d1d219e29bc5368cbb059236945bd8690a0eb281c6508a5909823c24783907501c632046014ff594b2378448c9067843e419a79ecbaf1f5d39165d58fb09f8b387c60b8fc49a4f39cc5638f3514b206245b88d27145a35f423e8d370d6e328c7618e731f020eac6368c710ac632ac62f8e2d19f22fc48668a451c8a2fac2e983d70882006c5028ec114463cf480b50cda1a2328c7c083ab18da31c42b18cab18be33e45a98b6716d22d7480b8a23048a43346298c37097e3bac55fcc4505863c3e122840f1bb13c365168f0ca03f1d2c6ec4bf19f020eac6368ca319f2394c4e68bf0948b37245228d949c8b39146518ca11c5a174c760901f003611041eb8beb158e3c3c6738abf194633e47fa8cdb181e292a722cca3194238b42e98ec1203e006c22083d717d62b1c6408cf91f020eac6368c710ac632ac62f8d031e7a2c5471790ef193a377c6b08d55103a31fc34186af194633e466d8c53194238b42e98ec1203e2fac52c8f81075631b48278dbd1ca614bc3938d371c8a348416c8d0521ad3cf65c38ca1203e2b1c5d68f3d1bbe42b279ecbb31f020eac6b08d551786207463f8b831e5a3cbc0ab8b9d14d23cf401b8dba957f3e0455f8ddf193a312c86190f4957f2e8c1d58d611aaa31fc5c1803702ae36ea7facf81075631b463885631956314c63b8e53186e33047574ce797ba328c7c083ab18da31c467c8b1521de336c6738cea9e1f328c6508e2d0ba63b0480f844107ae2b1c7878ca31f020eac67c8d350d0631fc6b08ddf1fb531fe5e1881d18fd3c3e6518f81075631b463885631956317c67c8ba9144536267c083ab18da31c42b18ca319f22ea45cf90e69e1b2dc40c48d7c97bf2dc41ad8d7c9d2f3e041d58c6d17562ebc80cce5315f943366518cf91aca2bc43414fdf9fbe4332585cfdf16153d8e80c8f62939b3f7c4e64e539fbe394a722cfdf1c893d6e7ef8f5aa1b33f7c86c4fc19fbe3f024f5cfdf13d533166628f629cdb3f7c7364d479fbe351a760cec11ec53dae7b58f6298e33f7c6384e2b9fbe38aa754cfdf1d51378e7ef8de298a331447b14b7b9fbe2dea6a8cfdf1aa1388e7ef8e229e8f3f7c50b8a151e8e351a64ecfdf1939312e7ef8c4a97e3314c7c18f88a197432c71d4be5959e31fa5dac15d1ded2e5e79b8e289d473a8c86150a599461c147614ebb904e364a673cfdf1f020eac6368c710ac632ac63b8e7f2185439e8738b149ae335c46504d278ede3cd273fcfdf1f020eac6368c710ac632ac6298c77184e3a8c6348c9ca18733045af8f04a08708a48444ea38bea3cd252ccfdf1f02))) (q (q (ReplayFast.packedGroup 6 0x43446018da7145e39143418fc1194638b476b8bbd18a229646ef8f8107562efc6b0899716aa2fac74b8bd1180a31b463885631956317c67c8f891f0e181c6348e7f1ace35f41844cdd99ba3b5c650800b202e2eac82950179fea2fc274bced71fea3a5c80b8e73194233740059052a02f328466790171ce533766518ed7158e35c468e8c3f1bb2103c7614e739fea2fc280bcca31dae35c468e8f81075631b46388563195633e47618c81202d30167fa8bf11dae32845d590531dae2eac6518d711a3a002c4ca8c3f18de30145638bbb1bb2369c5608ec2980b3b5c5d5899518de33fc5f5833f19462fdc6028ddf1ae234745fd8ff51f020eac7168ca114b213046678e73180628bc8688da716aa2efc5de8d611d8631442048b331242265c65b8be311ae337473c8c350eba12cc6d58e6500ea2fbc6cd50d199463b5c28c8ec299ff328c76b8d711a3a33fc6504c05994633e47ed4cff9b4a33cc5dd8cfe973b2e744ca4ed78982328c6508ce91dae3fd467c8f81075631b4638856319562fc46028ca1199e43446518ec3048a3202602d0171f020eac6518e2d180a314452c84c119423b5c6018d11145e3cd409189d713aa33e46368c710ac632ac62f8d031a3e2f7c61d8d1b009e281478690ad13862f8c67650ada15a3e041d58c6d18d2106c68b4f359a222d9c5028f049e1b34445b38a591e1a048c78a4c81974e3ec46098fae957f2b1c55f4ed79fea2fc46518ec321a23b5c6408bf3158e32842078dd9058632d48294c25881e309276bcca3190234447c083ab18da31c42b18cab19f23b5c5d39016990329646408a2d1e6932066518c811a4e2b1c7c083ab18da38b467c8e4121a23f6c6ef8c69214a2be46b08ec3081e35b46518c811c823b4c6518f81075631b463885631956317c67c8ba71752405c51190cb215e2b7a769c8a31c5a349c7c083ab18da33e47ed8c691bbe2be46b08ed318a22dc45638ec3219a4294868840f1bb20b0c29a8c45196a2bc46298ca321a23e041d58c6d18e2158c6558cf91df23ebc61c9017122a3abc8578db09adb37647608c7f0a692be657c8ca31c5a29645b98c0518a2265c6be4ed5987e3caa769cbc1171243445638bb3214a049446e8ed31daa35b429a8dd90836196c76e8dee9c833fd45f84af9994632047fa8f81075631b46388e2d19f2048c35b8af91d822b7c7208d891ca633ac8778ba3175a31247578afc9c83328c64086b71c5a2be47608adf12c2048c6938e41140a2d9c7824d8999463e041d58c6d18e2158c6558cf91b122e9c5d48eaf1c2939066518ff51f020eac6368cf9215a31a472090d11ca6314c6418f889c83328c8528ac71fea33e47c083ab18da31c42b18cab18be340c7208c0f139a38bc66d901f18ed39068568ddf1f020eac7208a589daf3fd45f84e41883601646908cad0daa41da80fcf3f192e311400582c3203e3be256fcb6915be3cd257cd0ad1902349c7c083ab18da24cc6344dc5801634d27cfc4710d3e3e7a571cda515c637127facff515f239046b88d1d1946328476b8fd920ea33047c083ab18da31c42b18cab18be33e452c8de109823a0c04389c9043e38fc8148b4f165e2cd48468a231fb63a8c6018e471bbe2b1c5dd8d61022236943488c3f1bb22f8c2d88f7f1b093fd66508ed71fb23fd257cced712322962720cca319423b5c7ec8e411d06130467490751f020eac6368c710ac632ac62f8cf914b237844e48919043e40a471f8b4f16762cbc8468a231fb6300c7238ddf17662b1c6938af91ac231a480b8bc310a242944a48b87175a3bb43498c971f8238a43de8a691e4e36e471287a5026e296c8714ed799423b5c6518e2d1d82382452c89c913a641d45038f81075631b46508de10982347471c8f0f166a43645b090c111d238fc2d38a011806391c2728bbb18f2369416c8baf21b62bf46139045193943667878b351a3a328c7168ec11c1229644e4907519f243647879075194638b47608e39198233e47c083ab18da31c42b18cab1c6e37ec69e90e69c6f377c71b8b351a3a382452c89c91f020eac6368c710ac632ac62f8da5000e13945008e3f07a21c9c7b38e1aa1b3327486c90ef1e161c9c2728d2114020f4471f4ed79dae3d62500cca114b213045f685a72116300a7b3cca319f22b92787d075194638b47608e391c1233044ea8cf91f020eac6368c710ac632ac62f8d031a3e275c7ed8c3b1d46377c7878d1d1c1229644e48f810756328426088e9165e40a471f8d610b4e2efc6018da5158e3d9a787cf0f16be35ba7b3cc7f09c938e66518f81075631b463885631956317c67c8a5905921a7c7ed8a231bbe23a48148d609c6f38dc71c8f810756328452c84c1177e2eec6b08c03001a2ce47b34ea393ae27546518cf91f020eac6368c710ac632ac62f8d031a3e30ec5d88baf144642f480b4f5994b23d645168f349eb339042608ca3194233a47168ec120ea3d646938ea29eb3328452c8de11902391c2d38f5895f32d8c5038cc11e6a0abc7824ea39f020eac6368ca319f224cc6348fda9dcb1c9c7724e41898232846748b6320ea281c52c8de11a6e3c247238a2f16de27a47204e0999420a341148cce9e17328c7858ec2a1cf3e041d58c6d18e2158c6518cf917622e94873507588fa328c83a8e0921da3b0c1e888e91946328476b8e2d1fb2) (ReplayFast.packedGroup 6 0x413c77b815d18723e247ae8c76a1e32c0c7294e9199f2334c6038b7f184e32746ef901715ea328c65c83ab163a158c4ca830d195a1d0408b8e9121e230da748ce911ab22e7c78e4d9796fe32e41d58c6d19f2365c7298fe915ea2c742b18cab1e9a2e745d38ba9173e30dc7ae8c771bba01d47174b9d99f2328c57a907118162b1c5bf8cb9075631b46cb8e5320be2e7482b8cd315a2301c6138c9d1bbe405c58e856314aa29445418a851a6a002c34189951d3a38946ac8e910bd2057478e8575186e2fd42d8891505323dfc6b95057976629545288e0f0016415c5884b9d99f22dfc65c83ab18da365c729905f19a6328c57a907118162b446038ac7184e32746ef9017069e2c742b18b9d1a6a2e445e18b53173e358461b891516e52f0e5d98a81150a2f0c2e68f2d1e5e39c47468c99129a31625b9cb731d752e765428cf919462bd48388c0b158e2a045d9800b02822a526cbccf919462bd48388c0b19f22bd45b19017194624e46698ad11a1a301a7f4ccf919462bd48388c0b19720eac5bf8c27193a377c7f488271ac22f0c03b8cd315a2301c5d9893918da2a1c5408d371ca6417c6cb8cf916fe32e41d58c6d15ea309c64e8fe90ba6106c6344d979b2e2e0c5d48b9d1ac929265b18a0f1e11365e7188f0b18193fa667c8cd319462bd48388c0b15a2301c80b834f11a624647f48d97169e2d245248d9296ff314c67c8b7f2002417c6be8f6b1dc233e457a8ca302522d9c6b38a409dc32bf47708c971506394474e8ddd1a3e33e457a8ca304023d347c4907f19f2328c35c8cb907562a0c5428a0913821b546e68d8302ba2f1c3b987c70aea3f24649507f981a33dc7178b69165e41fa770c00b209d41fe03a907e9afb2dfc8008cf920be314c6be800b152e377468f8af515022a143938ee1181a2a5473f8145187a2bf25bfcc531bba347c80b8cf915ea328c49c8a0716c63c241e88c0d043e1c9c7b5500199720eac6368c4b20023b145bf87931ed52dfe6258c531bba347c5bf8c0d13821b545048ddf19f2328c35c8cb9075631b46e68d830ee61f1c68e500198a6377468f8b7f181a40046258c531bba347c66850019ed63c2e5048cf919461ae436a8f0a96ff312c65c83ab18da186c7628cf915ea32e41d58c6d16fe106c6344b6f8b4e2dbc800501799f22bd4669901715a2301c4518f6b194632e41d58c6d15622ab47d38c27193a24cc3c98c691d8a400c6278c5099a3377c67c8ca30d7232e41d58727181a270c6684ee18e4e1e4c5c04d7d9afa34d27d3ccf915ea334c80b8ad1180e228c7b587931f4e314c6ee8d1f19f22bd4669901715a2301c4518f6b158e2ecc5fe8ca302521c9c6068a091dc22bf45b38d671e0939fe5b38cf9194604a45588aad141a39fc7824ee1a09e2a04542800b0d063b8454a4f5d99f2328c0948d671d5d3e9e7d38f5d1896377c67c8af519a6405c5688c0711463dac5638bb317fa32e41d58a81150a3b947ae8c4b19720eac6368fa71d8a33e457a8cd3202e2b4460388a31ed6328c1388b370e2a2c7c4998c689dcb358440e8bc31e563cb47728a949ce733e465186b919da404c3555007a00e377a7d3ccf915ea334c80b8ad1180e228c3c98f6a94ef173c53b4b7f99f2328c5588aad2006434261eca83192e3a647758c3d175a24cc3938b7ea02f33e4605901715ea25d47b58bfd1f4e33e4605901715ea25d47b58f5d19720eac58e8c4b19d6377c59486b5195a39cc3938c0c9f4f322c67c8af518163e9c6698a31180e2c742b18cab0e4e313454b8a8115062a145d38fb10016325c5c09010989b31dc7bd8c9d1bbe401e3938cf919461ae465c83ab1bba347c4e48cd1181939ce67c8ca30d72413280bccf915ea3e9c4ba8f6b1eba2ff465c83ab18da405c7398cb9075631b46139007193939ce6298e731bba347c67c8cd31462301c12e8ca30d7232e41d58c6d15062a142598ba7189a3ec40058c971d3a39443c990071d8e33f458585e919ea30346d68cac9ce7401c6254dad938236b280bccb9075631b47bd900719393e9e5028fa69e3b2a1c5588a830466326c58280971e3935f667c9055176a2e9c5cf8cf9163a158c6558ca302523e246298c771a7a30da76aced51bb1359e5588aad1cff0abc8684e97974a2ebc7b250679fea24e4527906695c739145d5899518de2b8a610cc211de12d564998f6b1bba347c67c8ca308362a2c6064c038a06416a868cc4f18a129667fa89c71da23ddc5a28d611cee0eaa785c9c3112e360a7c9ca091f253476656805918d13a7e5d881111b49342e370874f15a526b668589ac99b7336c6078e9ea05f08cc8174ab5956a30ca676c9c3047233b26b8c519051a33ca781cff502522814781504b98a63fd40948cab209530167fa8939140e2d844748e07147e3c225dccba501d6369a7a7cf4f0c0e04445dc4cff94de29b45bd4a5f94be296c7134ccf89663bda829cba71ca20d9c77c4cdd9c3a3b0a7c0cf811cee400c65f4f7194de29b47b84ed79a8e158a7edc5971c3a3b0a5f8ccab1fea04a46298c771d5e30da876cff5127243b27facff517e2328c67c8fdb1dae2eac6508cdd000e32d48294cdd994233746678cff180a328c76b8d711a3a3e041d58c6d18e2158c6558c5f19f23c2c5114cff994638b47608ed7175633fc6b88d1d194233e452c84c115a2)) (q (ReplayFast.packedGroup 6 0x1af46b44c4996fe33e46218bab1a6a42fc6248eab152e3a746458b0502ba383c72d825d134d396e3418ac715a52c165bf8cf918862eac69a868314aa29447124f6f963a158c8254ef396fe33e46218bab152e2a1c5408ab11506160c7798683132a0cfc6ac8f6f160a326c56985251cb638a45f285cd170931266248f891892377468f8c0d19162dfc67c8c43175634d460c885f132a31bc59186831c422a5c85f8e991c1e3c2c7b582c9199a399c5698bbb15723692666cd23199a29f46de8ae11dcd31265bf8cf918862eac69a8683132a356477d90bf192e3b6c601cb1d0ac6412a77dca5514a242d47124a8b96fe33e46218bab194632e41d58683132a387c60b8b2321522a2c7b550a99832217c3418b7f059242a42338efaa17f2dfc67c800b217e2ec46018c431a69300e6018c4915fa281477b8f6b163a333c7b98ceb1ec93dce67c8ca31272293c10f8f729893300c6298ddd1a3e32e41d58c6d199e31246018c531bba347c80b8c0d16422a0c85f8cf70d261eac5bf8bb10f7a29545408a51150a298c60a8de510fe29e45ca8e2696432a0c85f8cf7188a1a4c3d58b7f17623bdc7b587bd19f22a1c52a8a8114a237942f48b2115262a3c6dd8ef71ed6300c629891919f22c648338c4b1bbe2f8c52a8a511bca42fc31487bd1946234c6698cb907562e0c6b48d611b0e3bdc7b58cf91806314c6ee8b7f169e422c6054d879a460bb46aa889d1b0e377c6ee8cf9194632e41d58f4d1676416c6b08b831eaa38ba6c3cc0b15a2361c6038bfd01a236626ddcdf11b662eec5df8b4f181531266248ddf1d8a36ec5bf90bf176229545288a830f56298c60a85e91bc936ee6068b7f217e2ec477b8f6b107e09ec3de8cf9194632e41d58a5514a23794545ca8b1ac22efc0888dba98933bdc7b58cf9194624e464e8c4b213e312280bcef7202d333e85f824b14aa294485a8de498073bdc7b58b1d0ac633e4651893919720eac6368e53213e30dc85f824b14aa294485a8de4a17f3bdc7b5824b19720eac63690bf1806394c10f8ccea17f002c5bf8cf9217e2eac6218d34a17f3d346298ddd1c5e42fc58e89e5189633ac6ef8b5516b631247a68ddd1c5e3bdc7b5824b19f2328c1008f4d181e32e44e980751d9a3e945e585251aaa25c46874b55a17e312c4f28b5519f2328c09490bd1dee36fc7b54b5595fa3bdc7b58b55165e01d467c8ca3040203646774b5599f21a445bf8cb9075631b46ef8d61177e2d545f588eb18d220b47fb8da496ab33e46518b2f00ea08046cf4c0399f2002c5bf8bab188634d285fcef71ed633e46518939149e42fa4f2cef71ed62dfc67c8ca302522ebc57e90bd1b7f27544e989d700ea370e73e86aa9b772e0c6dd82ed191a370c2488dbe969f2dfc67c8ca304e232e41d58c6d1e9a40cc7178607169e087c4f28c4b1bbe31a46018d60969f27243028cf9194632e41d5903f1c0e35845a78ddf1e36312a819c0752065416e67c8ca304e232e41d58c6d20b62d546344ef780162dfc67c906d1dee2eac69a4ef796fe33e483686910caa01ec13d824b194602f465c83ab18da2a1c5408ab11dee401c5d98ad117763d746a58bb1216a0b246f88da51a722e0c5f98caf14d60bb42978be917c62f6c1498e97193a377c7628c691ac223346bf4e9796fe06dc7b24d4b96fe33e4836900717762b445d98ef70d2219542a6824b150e2a045588d4b19f2334c8038ad1180e2dfc5dd8bb320da328c49c8b1d0ac62a1c5408ceb140e038c74b8c7d13a22b1c795881d1dbe37c45d28baf20953a5e718869116fe401c5dd8cf919a62b446038c9d163a33ac8368f5d19720eac6368ec513aa3d347178ddd1d2e275c0718a0716fe33e48368b1d0ac632ac651893919720eac63683d11ce640fc77f8c0118d23e7c5a98c77105a369274bc7271819352e6a58e9716fd352e6f88edf0d3e207469c8dbd0a5e29f47d28caea00f3bdc5bf8cf90496166465c83ab18da328c58e8a55181637d42338ae9200e2fac34f84710f76352c6ef8b7718d235846cb80511dfa37a42c385e9195a36b46758e3d1db233e46518201166623a46774ed99c623b626d6ccf919461ae45948dad1819352e64e8d4b1895401e5bf8cf920da3bdc6fa84670a9a32e41d58c6d2152401c2a68b7f19f241b477b8df508ce42a453f8ae9049632e41d58c6d163a158c6a58c9d1d8a3a446298c3721da23a47188cd09d232dfc5748e90a00f394c6258c53200e3b1276cced91819352e67c8c2718a6328c49c89d11b2e352a748c9d11d212dde67c8ca304e232e41d58c6d1bbe31a46b088cd16ee273a7aecbbb159e10dc7954ef794aa29446f24a7f8496365a667cb7f19f2328c49c8cd3163a158c8768a07149e30dc7838bd501c63dbc60350179e163daa748cddd19f22b446058b7f19463d3452a8a511bca2ba48048e2e9b2f2dfc3238f6ea1e32e7c5124b7f96fe32e41d58c6d19f243c47b58c27193a2bd46518ab1155a1e4c4998ec518d2400c6278c50a1e333e45bf8af5194624e465c83ab18da43c467c8b7f184e327465c83ab18da365c7628af5163a158c655905f1d22365c67c8b7f184e327465c83ab18da3b14564905f202e2bd4651834f14aa29445418a8509660974667800b0d060cfc61f8e9d1c4a37642ba812517e629fc6348e650ba62fe457d4e919d22) (ReplayFast.packedGroup 6 0x43246cf828b1d7e38426ebcdd71e9a32747b04b3594ce3fd459a89c51bfe2cf450986d51c0e28246c190371b99334657a8e2c963b37d46a34f5f9b722cc47af4e4f9fea393c7624ddda0263fd24d9ccd31cb332e46034d0b9592342c6ec4df5881e2b246fa8dd898c33d346304df58dc21d3c6fa4ac19f7e38b43488ac11e9a3efc716869f18ba396464e8f611bad2b066b88ac1175e3dac6fa4ac18d2235c456082291be92b063488d7119e62b044d98c7118da37741d549b38ac626cc77a86911ae217d458e49b39bea27645638d4d1bb20eac29a8c6d18d226ca64dc76319353dae5dd82291b4937764ec8ad4963b3acc77a86911bea2eec6d28b53140a3c5277accdb195631da848c9c706b61b6272cce5921220eac4ec8ad4a1233fd466d8ddf18da35846388c692122158c2fa8cab18ed39664ec8d4d075631b43c98ec49caf2eec6d34c5d9e9a2ebc7d786931f823114161834d18ba395c44c88c100160b542078dd915121c9c35a8e031de239642ba85190ec63bd272cc8ab1cb130be63683ab13b22b524d9cf4d136630bc7114f7b869e3fd276dc8d31fe9272e1388ff49fcb10847fa50bf817a3fd252ec9391fe93ace0948ff49b7308047fa4a678d723fd2532ca6514ce36e2665ccb51ac9336e7a68cda9c23284c50486b91b06373470387691c223acc6654dd5975234d27b8cf711c3529261e88a4896f733ec5328db299f73d3467d8b7b14b7296c52e8dd496ff30dc72983d121d933e6638856320952ca67fa893919a62bd469b8c06a08731cc65f9043212932e65688c0a9e9b3d3465c83ab18da2ca467c8b7f217e325c7f289cb1db63dec64e8ec5163a158c6558c771bba347c5278cd11ed5272e59489cb217e325c5bf8cb9075631b47298edb15f93f965948b1d0ac632ac5bf90bf192e3b6c63b8ddd1a3e2bf44e58cb9075631b47298f4d1ef632747628fe519a23daa7a6cb29139642fc64b8b7f19720eac6368f4d1ca63b6c57e4f4d99f23d3452787931ed53d3659490bf192e2dfc58e856319563d345e68edb18ed3d3685f8c9716fe3b6c5948b1d0ac632ac7a68c771bba38bc4e98cf9194624e47d58b1d0ac62ca457e8c37195631dc65090bf1d4e2dfc7a68c0f15622ab476690b519ae39a44478fe51ed641b469d8f911a3237dc5cd8acf1e613f965038cf9194624e4669821f1e123c1c5a58b4901c6301c5688fe518152f3667c8ca312722f344e890409943328459489cb217e325c5bf8cb9075631b45418a071f724062650cb29163a158c67c8cab194231dc6ee8d1f139632e41d58c6d15fa394c85f8c3f16fe328c49c8cd31fee2b246ec861b0f2609746068f6b180e0f44527900c994342fc64b8b7f15063ee2594c9cb19720eac6368b291ed624cc6508b291ed61ad43938a1d140a2f4485f8e9d1d3633e4651893919a62a0c5428b5f1a1a3c046038bd504ba30842ba4b29943a281467c8ca312722ca462589cb19720eac636841b194228147b94c4b981a312c5af8b569897272c67c8ca30d7232e41d58c6d18963ac46ef90d118d2049402c8ec5209a32b2650cc4b1d6243446344b29940a272c58e8b291ee633aa50ec9cb19f2328c35c8cb9075631b458e8eb121a228746ef8c69024a24cc20d80591d8a3dac6568a4f209a33ac5948c0c943b3ac45568ab119f2328c4e58c4b189e314450e8b5f1ade275c4ea86ab149e3dac5b590d113e62f8c65089bf1f6d43465588aad0bea4342650ccb9075631b43938933181a31a464e8b289d6333e44ea89d7140a328c0948ab1155a3c1478b8c4f16962d240bc8c511d621aaa51aca3519413f767ee8ca09fc73f8c6504f539ea63282674cce91941272e4e58f6b16fe33e46218bab189234d460c868319720eac6368ca31e9a29545288de713c22a046538a81189229545bf8cf918862eac69a8c1914a2379c4f089cb1ed6328c0948cb9075631b47a68c2b217e3a6464b8cfb16fe3b6c7d9846916f930ae7628c9d13ae275461580751b8642fc64b8edb16fd370e7bd90bd1b85329e6538eab193a3b147798f6f1bba347c7178b2f181a398c4e08c0b14ee2b3c5f690889503312454b90bf19720eac6368a81150a300c77d8c9d1d8a298c5648a949df72dfc67c8c43175634d44ca8d590d063bec85f8c97150633dc7b24c0396fe33e46218bab1a6a26546ac86831df6295460c8a511bce329c6018ddd1a3e30345a88b7f19f2310c5d58c491a6a32e41d58c6d1bbe2a2c7624b51993a3d92653cb7f217e325c76d49cb96fe33e46218bab189234d460c89951ab21a0c85f8c9719720eac6368a5514a21c9c4e58ec5193a379c4f08eab1df63b6c7b24eab93aa309c6298b29181a42fc7558f7b194e2d440948f4d1bba38bc4eb85cf217a39f435549cb95921c9c5bf8cf918862eac69a8c19152e42fc65186b914aa2a045288a85152a272c5c08de721523bcc7558f6f13ee377453b8d1f13d230345f18d8297032a145408a97217e2a543938b8094ef33e46518f4d1bba347c7178a77181931265bf8cf918862eac52a8a511a6a1a0c7128b7f19f2310c5d58c491a6a1a0c85f8e9d15062a14543872718912a1e5438ac715a605742f48cc2950f2dfc67c8c43175634d44ca8c6f0d06388454b90bf1d3a2a1c5408a83150a2a54531815d0bd215d412e83d515a62eec8448e291b4a)))) (q (q (q (ReplayFast.packedGroup 6 0x379a82acbed1cee31cc82a8c5318e633744558f3d192e1a445d78f7b184e2efc5da8cdd11563cf462282c3192e37d25dacd470ac633ac84f8c370ec63d3c6d34df39bea3b1258eccdb19ba39dc7898c7711563cf462282c3192e2ebc58e8563195637ca82acc950a062ce24edc69f1ed537ce66d8e771e2633741fa8c771f5e3d3c73b868719ba1a4c64b908b0d223f7428c892119e62fac5f188991be62f6c6c54f85942e32125a5c5f51d6d379e64a8b39967206845bc8cb6956f12cc5cf8c18956b2adc55a4c19932a35640058e9d183205fc32b8d291b6a379a703cd1f1c0e0eac6368b4a9c0f347c6818e0718be3ea44ec8f8513b6353482a8fc10d062ed2703c9db1f0a276470389ff18da0eac6a68b6f197e33fc6078a3914da3fe45748e30981f3e1467f869113fe31b41d58e0713b235345b78cbf140e2b544ed90951366303c7188ee3189d29b64749008981f2d844748c7893ff347c5a5cc710ac632ac62f8d029c0f276c68f8d0318be32ac2b187931a8d276e4ec89db1c0e0eac6a68ad518e6087c5278a071695381e68f8d0318be32ac2b18c6d18e12d2e7848f0716962d2407189b30146381c4ff8e1893b7347c4ed8c0f1f0a347c6818c5f1956158c6388d4718da0eac639903319c638c24edcfa918be340a607cd1f181e3ea4655856318e231b41d5812517523542607cc5f1a05359682f8d64a1572e9c44c90aa98a7314c66d4ad7894e0f645694d699ad2422a756cead1ae23b8c56b4d0b945a2dd43028e189f27024485050f596ce2d8c87a4f7b9c3a33b451a8cdd16b32d6479e4ba99c3a2e9c6768a3519ba3ebc5accc810d2626b662282c31681387673b89d91a9a38744d68c851f023b3c5d58a35081e37641618cb51a6926b64d68d2f13b22b5466d8c771956158c6a38b5916a62eac5d48cbf14461dbc5b883d71b923dec4d989750f2631ca5acccdb135a31dc65585631a8e2b245ac8beb1f2632fc2e9879318e52d6666d89ad18ee32ac2b18d47159227646a68e1d081e28d45ac8cdb135a31dc65585631a8e34bc4ec8d4d1c3a103c56a8a350ede2dc46858b5d16d22c6c5118657144a08cc671800b0d06265474e8d591a5236d47124d0b9b923dec4d989750f2631ca5acccbf1d9e37641618cb51a693e4e7678cdd146a103c6708dd91fba21345dd8c6f157932be3e484e51b4a369c3a98cae935b26b46558563146a3e4c5a58b5316ce2d6465f8b1b1d9e28940058683187e39dc66e8e33081e342c6a34f939cee17d452049ad98be26b45118f931ced26b662f89ad1cee27546818d1f0bea338c5028f1702f2350c61d8c0f13b6321a4d6cf131ced29be70d8a6f14da26b26bbc5291aed2e265de8b891c06002c64b868317562a5c4bc87ab208e2b8c5cb869f170930ce5de8c329adf2d7c6b74ecf87ea33727b5cc970d2231147b58df71ae233727a7c6e10e9e3f72562c007039a2ef42638ac51e9e3b3a4e5cbbf02222af466e4a4587ea2b246ec856f1242422c5694ae38baa2b8a51ad05f029e01e451a8d4c9feb2d9c52082af1ced33b61228cdc980b053c03c8ad2939327245978c049f272d942fa8a409bbf17d46974a49997e2ca400f8cb89dd709147754e4f9f523eac58d4dd79c9e375a52eca5d1491296652c8dde9d673acc7c94fd794ba3f5a67fcf4d19fd299e5338cec9e0b3acc7825033a0663fd281eca67207929067598a409ef73dec5224a539e9a294a7d5ca5d1f553fc67a68ff093f33d344fc4ce39e9a338a69fceb31a7d35566aa8dde95cb3d345724e339c663fd24e7c9cb139d37ee7a68dfa9a6f297469b4a239e9a288a802d0051fe93b467688ff49e273c4c7fa5003a0063fd2513ca271fe9404e8098ff4965b3acc5964fdf9e9a3f7a5a2cb451fe93abe7598eaea13f297484f49fd9d6627f262acc551fe943ce53390f2a09b299c8264f879e9a3e1a86ed0dd1fe941de5339076a17b3acc85e4b47968e3fd2815d02b1fe93ef66dc8fbc9f833d347e04ddb9396376a4f5cf4d13d53c6e78d8ff4a0e341c47fa4ffd9ffa3fd281fd03f1fe9410652e9040a01340247fa4f959d663e5269eceb31a793dde7bb8ff49e673ccc7fa4e079c0e3fd26b0cd611bbd343652e8d0c98f3297463c4ec59d8a375a6abcd571bad38ae7a68e2a9d533d347544de39e9a378a656ccad1bbd31a66348dd69c473d347114c879e9a321a681cf4d1a053d1e7f28f469eeb3f947ba4e199c323fd27c6cdd71f1a3fd2618ca67186133c67598cf0960729745814d139d66344a78bceb31e2d3c567598f149e1329747844f0794ba3c1a6e6ca671b99372e6dc8dca9b933dec6e44f0194ba3c0257dcf7b15f532de4e58cb69b3f36e46cf4d9d9b72367276dcedb1b3136567bd8d94a17f42fc6c84d8fa17e363a6c5d0bf1b15360e5338d829af7299c6bd4d7794ce35da6baca671ae927b652e8ff513da27a47838f0901e22d1a6f9c5191be63ee250bcfe5142e28548484db38f7a1a446d98b9b157939b67a68691000e3a747348d291b6a39b25b7cff517f62ca465c801f16dd28a64e58b4b169232da750c6651d4143d667590f4a1cb43947fa4ddf9bbe375a5b5cff516d6284451449b3936638b2668ce550cc636a2850ca5d21413bfe52e8eff1e0e2d8c6688ec10636141c7a94aed8b9e36e47fa8a0915da2cc44df8b3d16d2) (ReplayFast.packedGroup 6 0x2bbc2338d3f1e4a2e9432b8bd2996739943238d3ea0ab2de482a4d2596b224cc6394b5996b233726b4ce211ad12d666298b591c0e3b3c51a8c2715f634942078cb313ae27546558c5f201632cc6558c5f1429402e6ab8ec51a8e33ac84f8c37174a195c8058c6d17d618ec29d8c75192a2ce461d8a230d0223a45978b611b39402e620900b0c8e39b250ad033144532ce2078d2516b22bec2b18cb318e235446a38ff7140e2fac29d8c9516f228544cb8f1b145237cc6174b5995f639dc5ac856318e235446a38ff717d614ec64a8b79132e273a5acccdb18a628d47678cdd16b22eac6558ed518ed28961618cb514493b5669e904b1872195c5128c11132a2e3c6ac8c9a98232eac3b18a251822369a59ccb39142b3b3c51a8bed142a1df484a8ac717763b527fbcafb1aa23fdc6a34c41946a33747ee840f158e2eec6ec8c411b493fde66d8c531fee3f6c51a8cdd024a103c6338cdb19ba103c7fb8fdb146a2b1c5dd8dd9109a31bc6d2900b16a62eac4998c73163631dc502904b1e063e4c6594c679fba14646798691000e13940c68c3f1d363a746338cb51cd6387c60b8e211bb22b947228a8900b224cc20d8ee91de231cc646882b1cc2195c58d8c5f18ee386c69f90f31965323666d8a331586116c2ee8575191a191c6328b1b1e46317c63b8d231c5e3fc452c90bd1a8528ce66d8e61179e195c58d904b18ee3e546594ff79fb628d485dccdd175e30947d78ac7192e3f7434890baa07f087c81f4b1b96363ea27f1cc2718a528d64ec8a349a270abc6894a35946a3f8c6398d4d1fee28cc4e98cbf15f63b6c0928d509db7314c6138b0319d5274e6298cbf184e351c5818cea9467314c6a68ff7197e2b547f18c73146a2ff457d8c27146642544d98ad917c6274c69b8fa91ca633ac62f8d511db62bec6a88ced170e32fc6398a33212a2b1c5d990331c5e3cfc5d68b830d26325c6f88a5f14d2388a76dcc9508de209c76d874100b22bca4e9cd4d1fee32fc7f18c7314662b544d98a35145f336c69b905d1f5231da821d03318e541765b38a051cee0abc78a4fe39fc641746a64afb93b22bec8218ad5136628bc4e98f811c3a3ea450380e3043e3c1a57dca2f15f6342c4e98cab0ac631c45178afb200a32544ec8a391ff23e0c7678f4f190a1a7c66e89211ae231046ec4d0b98e6342c73b4a2f93b22bec6a689d31f0238747d48a4f208628e45178a3f147a3fe46a689d31f0238747d48a4f18e63e0c7678f4f15f6321456a8cab0ac62f7473b8c4f12423764161884d18de35c45f58ddea08731cc4ec8f831d9e2fec7a78afb190a2b547c089d31956158c6388c6d212a39dc6278189081e376429a884d208631fc6378bed192a3b8c6848b7918ea38cc0b48d2f196e2ccc7174f8395f632fc8018e769e9f353457d8ff7197e400c73b4f8195f63e045d78cdd1cee06244e98cab0ac63d3c7c18afb1f0233744558c451e793e0e1618f830d2629146128c8517c63d1a7c1c8ab1e79274e66d89d31f0631dc5d78afb13b232146124f839f06317c6818d1f13aa275c61d8a0502f23c5c2fa8e769f07336c4e98afb20563e0c6fd8c771b1e337457d8d25184a28b47c24d8f99b62b244e98f8318ee2bec8158dfb184b33b466e8f4f18493e0e7898e7693a72bec65f90031ced38be6818e2f162a274c7c18c86a17f42fc2168d8e963b1c9c5374b1ba13e2c6a57dcafb197e3b3c73b8cdd1e9e103c58e8cab0ac6351c5648dd9058621346378c3f1ef63ea45ee89d91a9a334c5158a0715a23d746038c7301c60c6c10f8f06945742545158b7519ba311479e8e691956158c7d48fdd212a14646798beb17522c6c727909f147e31cc6efc69f059231c46a88c950ff232dc5728f331666377c7c34ba98cae2ee45d28647171e326a58eccdb1cee2bec65f8f4f1d9e33742078bdd163a27645d48e1919b6311479e8b4b18ed386616180071bb2280c5638fdd212a14645ba8b4b19e631dc79e8e1911322b1c7ee89d91a9a4254527801f18e632fc7dc8c970d2235c44998c5c9c33325c70c8c5d014631ca5d4cc531cee2bec65f8f4f1d9e3dec66e840f184e33ac6598d47159237641618c4513d62b9479e8a530bea281487ac1791e2d2bee6298e7719ba309c57d8ac9158e351c7ee90f519da27b46758a3519012bee73b8cdd15f6091470e8ba91f5227b669b8a0716e22fec4ec8d4d15aa29244d98a2b13da38625d4ccdb13fa31da57dccdb15f62ea466d8afb21ea351c70e8e771fae31dc7d484450f2631ca5d4cba921ea351c70e8e770ede2dc47d48b631b92174c3c98c72975327f463b4fd78ede28145b38f14a1eb314c66d8e1d1cee1dbc5fd8c270ac633ac87a8cab140e31dc68989d9012235345248fd695f7314c73b876f16e22bec60f904717523dac6ca89db1b2a2fec52489d91a99276e6e48fab13b63b5c61b4d9598a639dc66e889915f6307c8238ba91ed61dbc5b8840f184e33ac6a389db1b2a2fe474a8bdb17c642fa4edc5d30f2631ca57dce7719ba22643b78b71081e21346ec8bfd17c60d1c63985d31b922bec5a98bf91dd60d347308bdb217d3dae6298b6316ba32cc61b5055996e2ccc5114d0d8fa234326f9d0a101c626ca58eccdb1cee33747898c7711563cf464b8c4505862c746f98bed19ba22ac79e8baf1cee41547b589db17d6)) (q (ReplayFast.packedGroup 6 0x302c6368b87175628b454b8bbb195e2e645658acf172e3b146ea90331c5d302e7df8cd31fde302a750cbf31d423ee2657c6931e7a32ba722cc6d17562a5c7228c8100163aa464b8c3320f63b148198e2ea0a7414c7b18b87175628b45f98a971a6a002c3418cb5192e3cf47768ea9171237da829cbf31d423ee25c2d04919b631b46388563170a31b46388563175628b452990531b4e22ac6eb904e9b4f414c50d8b97209d2e1657a8cab18ee424c5c24afb9c5a3b025c2cba715ea3b0c7d78c970016413a6ebca1b1d3d2e5e0058c971e7a3aa2829d0531d4222ac4bc8c4f18a1414e82988ab12f22e5a829ce0717563ee4829904f18da27544eb8c691d8a002c3418995192e31bc79e907b1c5e375c61d8b8515f62ef46798da717d61d4c85f84951aa92e166278c50972f313c62850539f722eac3158eed192e002c8274df7977a37dc5658b989f7331b44ea89d717563b147038c710ac628b46308d211f722eac8178a9720a6001c8278b8700161a0c64b8f3d1e7e3aa46798bbd0a762e145cb4fb998d237745338c3a9d3f3aa40054e2f98da31c42b18e9f1c5d3a867508bab152e325c7dc8f3d06ce3be46198ea89d43002c8274c33959a30ca527cea1149d3e1e6368c710ac63e1c74fccab18bd273e6928beb0a76273a5dfcbbf1d3d33ce6d28cf317762ef456985191d51315662a8b491e09273e4e78d609fbf2bd47df4f8798da3494638856318c23f7c7c34c6d98da34961d58afb99b62bec6928d510ac632ac6398cbf157e3fd463b4d25824a3492639cc5315f631cc6138a3519d635440928d24946b336c6928ac9146a2eac7678ce1157e2bec6128d510ac633747ee8bbb1822412a527cbbd195d30960928d24995f1a0c5d590f11c8a32ba639cc730f263492639cc73184a293c4ec8d4c984b31cc612821f140e3c22612ccdb157e349457d8b5f18ee32ac2b181251aa1427e4749040957f2afc3c98d24957f2bec55f909f1aa12c0e504903ca13f04946924abf98a631cc55f8d25184e158c675909f186e2e845818cbf15923092581cc5318e62afc6138b0319d528b67e086831a69340e4ea8d031a3e28b25ccca5f1732389255fccdd19da2afa516ca6f02c6270c2e78d82a0a732d462290529deb3cfc7174d259a4a337477a8a2d15e6317c55f8fa91c9e2bcc62f8cab0ac6351c57d8d511a4a32fc563907114452b1e77a8cdd081e28d462282c31bb22b1c4ec90949c9f411c7278a4913b23532511c93318e52bce6298cdd145a2bcc77a8d25197e309c57d8a231cee410c55f8ad519d624cc6a84e7798a627646a68a2d1dea39dc66e8d25197e28d46138d4713da355c6758c811fb92b564ec8ad51a6e27244d94abf946a32045d38fdd157e3eba6abcc531a8e2bec6ab8a2d1dea33742078d25146a309c5688ac71652376467582c3188a42aa516ccdb145a2bcc63b8d2f1956158c6a38b5919b628b463b8cab0ac62bec4998d5096b331cc8198a22945b34947fa8cbe95e7336c77a8cdd081e39dc6928cbf146a2bcc6398a2d1a8e158c4eb89d51956317c6818d1f16b2314c5168d4720ba3bd45798c7319ba103c6928cbf146a309c4f38c45058637645638fdd19022c0c6754b5998ee2d6461d8c530ac62dc46138a0516ce344c59682af168a024461b8f3321422e8c5018ceb144a3762516cef515e631cc66e840f1cee349465f8a3520e228b44f58af318e6349465f907120ba337451a89e7157e276484a49eb93d6285c56a909513662b1c5178dd919960b0a4f5ccdb197e41c451a89d91a9a425465c8ac7165237641618cb513d62d6463b8d651f5135ee2948d7a96b328145b381791a25417666d8ef515e631cc66e8d25197e28d457d8d511aae158c8388cab20ba31dc5ac8abf13b2425277accdd1a4a32fc57d82450e0a35442b1905d1de92bce4998afb18d235446ab85631956317c6818d1f0d6a1c9c579904d1ee12d665d68fae9a4b28d457d8ecf1a4a2ec45ac8cdd1cee103c4e582c91d5a31041c580f30a3235c4499869109ca06346348d57176e30fc5168dd9151a2a445f18c9505922ec45df8b83172e3704323837f1cc9325664a89971ee9272e66e840f1a4a2ec47678a3513961a4400384e5187e39a47108dd9151a2a445638fdd1dd214645448bbf170604445cb8fc50cae191c01b8bd29513314c4e58007196a28d466e840f1d9e1a4461f8dd9158e3f7472285191512325c79e8e9d1d3606346398d25207e181c519805908363fdc5618cff1de2158c52985750c8e34fa81fcc53184e2bec6348d511aae325481f8cea939733742078e771a4a2ec47678a3515f6272c85d8c531a4a28d45d889cb18e633747678c2715f60b0c29a8e69196a35a47ee85191c8a2ea467986071aa2158c675909f186d42ee6ec8a03158e2f8c7ee851919e6181c6348d57192a265c7ba4b59943639da692cafb1a4a35442b18cab18be31a46368d5716b231cc7678bfb146a337473b90bb058614d44268c3f1cd231146378ac11e7a342458c8c752116336c5d4904aa1173f74563908b18fe2fb464a8b79132e41543e68b371bb542ee57d8d251aae39dc5168c6916b231cc5f190bb0d3e32544cb8f74a177336c6298cdd146a103c7678dd9158e3f7428c8b5918e62bec6928d510ac632ac85d8d7118ee001c0c68e691cd632cc629851903b6) (ReplayFast.packedGroup 6 0x106c5914fdf9ade3f7a872cbb318e241247f190e519d535be7cb8e0718e241247f18ceb176635bc62a90e49adf381c6388bb320923f8c6758d6f1f2e31c45d990491fc633ac8098a0b13e6271c5af8bdd148233445b58d0d01e228640da8f0094832d7c5205013a02631a26b7cd6f13ad315662a8eb3149e38bc17a8bb09d6735bc4eb4c5598d217d462a50e596be381c69090e51d66275a872d0e51a413e5e7038c71176641247f18ceb1f2e348430d8ec49f2f2d7c75983d11f2e275a5d8cbb11d6e3ddc5f98d61177e32ec66a4a19943242e470b4bb398e241247f18ceb18ee2ecc5fe8563140e3eac7848c711fc633ac5d78b6117fa281c1e88f07114227046e64b6196c23482784cc3717422d8469083d11e123c1c07880e313823ff47a98a43168d307e67b87ab192e307c64787bd0022296a5b0cbfd1f5631c42b18c37047a427c7178cf70f56325c60f8c8f0f7a004452d4bb3a09231c47f18c7719d62ecc5b08af5036e31c45e48baf20923f8c67589d918e2158c6698baf20f61a4c1a68c9719ae1a445d48c970d2231c42b18bbd1b4a43b4474821f1c5e0b245c28ec0a1db281c8768c61186e2ee46034ba99c562ea4474821f1c5e1eac5df8db3059235843038cc5144e31a25d4ca0721da318461b8ba9180d41ee83d8cb911d238ba4ecc9d91c5e1eac83d8c97183e323c3de801114b52bd657a909318ee284463c8c97183e323c3de801113b238bc5d687ab14b531e663b907b13b238ba5b0cbb30c363b12508ca111c5e2eb43d5907b192e307c64787bd0022296a508ca1116c223a463c8f171e11296e52d8f571bc5276647489d897932f244558ec297932f2462f8c710ac632aa5e4cbc918e241247f18ceb17ee2ebc4748e2f0f5641ec64b87bd0d22087c8288afa97ef2fdc638856320923f8c67590ed186e322c8209047192e1a441a68cd7188a1a4c7038ac5163a2efc7158d6917522b4a820ce2f13b327645038b61208231e480490331a56391c2bd50518592414265cccd3140e31c42b190ed18c230dc603823d197233dc0da90411c5d2ece63b8bb315ea424c6388563176632ac8248c771cae381c63885631956317c67490491fc633ac6908a0f1d8a314c8238c4505860f445648dd90f2609748348efe98c3038c3e88f0697672ecc63b4d219c0e31c42b18d2118c227e45874bb3a0922ecc7038c711fc633ac2b18cab18be29bc5f189c2976741240db8e0718e2158c6558bb318be314a72bce0718e23f8c6758c5f14de395c63483d120ee016465649c39386281c87283d11af6275a72bca6f14ce43944eb4bb39d8a2ebc5c390470d260d3464b8cd70d222ecc71587631752395a5d9cfc1177a2b345dc8b9917662b4a629cc710ac6314c5374e579cae2b4a5c2caa9189d3c5e0da8f52a093412478b8af5170a28347618bd117e628846388563138a338c55b8d3e97a33c5c57a8ec318e2158c5c28bd11d5e2fc461c90f1173e195c0058683132a3a746ac8db51c46103c6944ab7a1e22adc0058683187e2d02506cf171fbd2c8e2fa8c68949f2c8c5274f17a0922e1478b8a0d175628842fa8c691baa27125d5ca0d170a3c5c5f98e0717562f447688a0d170a3c5c5f98e0718e2158c6ea8e2f16ca42f46d489d70a762962768cc691da2186c5028cdb21e2002c341899518de33cc5f58b311c5e0b240888f631ac23e341f588cd08de275c6c58a2919e13b4630d8ec49647271c59149c59c0e38bc85e89d7138a3b42598d02b149f42f44eb4b6596ca31c42b18ec5217a293c6d489d717d611c45988d9f00ea3312506cb851e2e2fcc6388563175628b46308d21141a30cc5c28f171a7a287c5108d25139e3952692cbab145a34943038e549a7b2f745c28c710ac62eac5168c611a423c5c5f98d3d1a0638bc3038d3f21e2002c341899518de33ca69ecb8518e2158c5d58a2d1e2e2fcc6928d3d0c0e3be2619cc690bea32ac62f8c33138608e46c18c31190e34d42e786d5162a002c34189951ec631bc1648cf2986731c42b18bab145a3c5c5f98a971d8a34f469f8c3921e2002c3418c33187e3aa460c8b409cab31c42b18d3d1e2e2fcc77c4da99a7a3be2681ca0d18e2158c6558c5f1a0636a472a86629e2f381c78b8f13137e37546ba8e2e9e2731a478989d7140a43d2591c35b1da13c5e4df8e071e2e2c8c6348c55940a315487a89d6964726fc6ea8d751c5d293e5548a4e9bab2eac6ea82f50c0e002c4ca8b2316f53c5e638856317562a5c7628a051d5e35d47178dd5001626546198d5918de314461c8c371e2e313c5e78763193636d45e98b8f19f606e455e4d7596ca29024dfce0718e2158c5d58a2d18c234845068f1702f21bf44eb89bf17c635d277ccbab18723be40058683132a31bc6794c13a0f6304c6ea4b1d93aa2c72537c9d514dd314e6298c6d16fd336e66d8c6d19f12fc65f88cda9a7f34fc6294e5398da394c6294d259a4a3d347ad4d619a4a3582762cc6d1d8931c66368c70995b34946564c6998da31a24ebc9d713aa30ea61bcc3718a53e366928f8c987330e46294c7798da336c6388563195631da5c2ccdb18da31c42b18b851f5e2e148248c6d17562fcc6388563145a294c8298bab1bae3cf464b8dc49f5f32ac63b9049174e2bd45f98ec31f5e325c005904e9baf2eac6eb8d34a0a72fcc8298ea11c8a))) (q (q (ReplayFast.packedGroup 4 0x41248018c691436413c0058c9721563a7a640c95720be2bea69aca1b174e34d46408e9e9cb339646694d779aee2cd44eb4fe398e23f8c63b8ceb159a2b5c6288c4f20be38b2566cc711fc633ac566905f1f7d297e3de8a5e95af313c5d38b8715ae1a4c341895715523b0456590331c5e33dc1b38c089597381c6908acb18e2158c6558c5f189e00844ab8aa91d82285479f8c050d252b2e5338c6895af2a5c8248fc115ae2b2c5698a3b1ec641c450c4c4f989e38ac7038c710ac631a45338d21152e2e9c8788c3718262ad469a4c13a0922d748788a97174e2e1c7038c13210e38bc79b902b07ae275c19e8fbd1b962f146b04c4f98a232046274a6794ce37744eb4e2b883634847158e0718e2158c6558c5f1dea437458189d69c5714248438c811c552b2e5658bc117313bd60108ef5192e002c8274a5f94be2e647118ad914ca2144794503d9a4240f47174d778f8e1b546bb50dda0922bb486e4aa99552313a566cc711fc633ac5668c81189e3142640cba7048a320477589ad210d3bae44c8eea959b0c847628acd174e28b454b8b87210e2e645e08ce114e1421e5d386930d06421a878ca97174e43c455a902ea09341247cb8bfd17662d7c5058f0101223e52824d0491ca53e5e7cb8c71176641247f18ceb14162d7c8728fdf1e2a) (ReplayFast.packedGroup 3 0x111457d87931d8a400c4998c6894bb3f8c52e8d209a6f34dc7f14e59803e05b472c4c7198e2158c7d58c37174208f484f8c1f1c5d34de69b8b6f0c363b1269bd0491a42297469b801f1cb23efa52eca5d20912dbe8248b6f1f7d3f8e7f18c771ca634d48279049200631a482f90ab180a1a4a69acec51a6a35dc5fe904916e231c42b18c81090a31a43b785d31b922d745b48c371c5e1eac7a24d779a6a34847038d771a6a3b145d38a97170e286c8248bfb12ae282467189491592279c3498c97188a297a504ce071a42282476290491c5e3e1c81e8fc113ae1a4c7af90ab1ed135de6348d771901417e82f8ec2a09f)) (q (ReplayFast.packedGroup 1 0x299c634904d00b232b2762cfe320923b144fe812518d13f8e8248fe318ee396469b84450e4e2bea63bcc771a6e31c47f14d379fc6412469b8a5d1cb2) (ReplayFast.packedGroup 0 0x41247f18c690836381a634c9fd18d1381e7038d211d8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6040000020000040180011000004000040440000000040400800420000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6040000020000040180011000004000040440000000040400800420000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b104 : plus l z d 104 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 104 = true ↔ _s 39 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  exact peel_all [8,29,34,47,58,66,102,106,114,134,156,160,175,176,186,209,234,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b33,b51,b53,b57,b67,b78,b80,b87,b88,b93,b104,b117,b120,b121]) rfl
