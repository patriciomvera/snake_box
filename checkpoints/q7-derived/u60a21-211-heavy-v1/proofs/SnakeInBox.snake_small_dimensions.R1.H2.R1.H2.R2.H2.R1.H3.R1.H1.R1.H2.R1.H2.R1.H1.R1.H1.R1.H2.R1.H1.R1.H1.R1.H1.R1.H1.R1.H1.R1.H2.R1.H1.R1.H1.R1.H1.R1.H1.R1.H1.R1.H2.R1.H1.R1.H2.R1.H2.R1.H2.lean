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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4563499)) (leaf 4440573)) (.fork (leaf 469013799703) (leaf 4243813))) (.fork (.fork (leaf 67626072629275) (leaf 35736342700049)) (.fork (leaf 83022322917507) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 633)) (leaf 1109271653573455062324326301760)) (.fork (leaf 53823291506) (leaf 4440499))) (.fork (.fork (leaf 4292987) (leaf 4522493)) (.fork (leaf 4538839) (leaf 4538765))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 140204310323383)) (leaf 53330676293649)) (.fork (leaf 127008828317795) (leaf 24740957921293))) (.fork (.fork (leaf 4456857) (leaf 57731139264581)) (.fork (leaf 473846227747) (leaf 4506059)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 657)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4506031) (leaf 4292961))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 757673105447744466510940487698)) (.fork (leaf 1015176725534081272640691126410) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4440501)) (leaf 45631544647683)) (.fork (leaf 141304358985951) (leaf 139104127590573))) (.fork (.fork (leaf 4325757) (leaf 476799378221)) (.fork (leaf 55530505150469) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 1105924)) (leaf 53332287332425)) (.fork (leaf 4243811) (leaf 116008879808643))) (.fork (.fork (leaf 57729796874309) (leaf 46732801155093)) (.fork (leaf 54494462076) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 120406926254107)) (leaf 4399639)) (.fork (leaf 141304358969569) (leaf 5014111))) (.fork (.fork (leaf 53926305) (leaf 139103053717709)) (.fork (leaf 4309265) (leaf 4588003)))) (.fork (.fork (.fork (.fork (leaf 141302345490649) (leaf 4473257)) (leaf 732911280207620468745741565960)) (.fork (leaf 140204578824383) (leaf 66524816023605))) (.fork (.fork (leaf 58384665) (leaf 66526963769431)) (.fork (leaf 139103322218701) (leaf 53331750395921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 58384737)) (leaf 140202833862815)) (.fork (leaf 673482905652448238364382035976) (leaf 58384765))) (.fork (.fork (leaf 4563499) (leaf 812149115899509319876720771140)) (.fork (leaf 4497955) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 99517815234611)) (leaf 4325755)) (.fork (leaf 57613155) (leaf 4211027))) (.fork (.fork (leaf 4342109) (leaf 66524279119913)) (.fork (leaf 53331750395977) (leaf 118209782145159))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 140202699514015)) (leaf 4473241)) (.fork (leaf 140204578660475) (leaf 57252663))) (.fork (.fork (leaf 140204578889951) (leaf 742796666782183246296282071052)) (.fork (leaf 1228113899115955198964373258352) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 56924943)) (leaf 4227357)) (.fork (leaf 105015642808479) (leaf 122610110881991))) (.fork (.fork (leaf 56548065) (leaf 133)) (.fork (leaf 58384717) (leaf 62126769446957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 68726792429613)) (leaf 4358525)) (.fork (leaf 57662313) (leaf 95119232573485))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 85221614641283)) (.fork (leaf 4432411) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 53332287348761)) (leaf 1143928535577245169356555534414)) (.fork (leaf 52212482138) (leaf 131404458745903))) (.fork (.fork (leaf 53017886822) (leaf 4440517)) (.fork (leaf 4506061) (leaf 4440571))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 137997098901595)) (leaf 653)) (.fork (leaf 44535523123217) (leaf 54628696190))) (.fork (.fork (leaf 4342099) (leaf 950815326183454877938036244544)) (.fork (leaf 24740152582149) (leaf 4243717)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4325655)) (.fork (leaf 53959077) (leaf 127008962797667))) (.fork (.fork (leaf 47834058006599) (leaf 35738221977645)) (.fork (leaf 56171187) (leaf 136904835915945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 64328745918563)) (leaf 4407783)) (.fork (leaf 4227437) (leaf 451160662759))) (.fork (.fork (leaf 69826438094895) (leaf 141304224751809)) (.fork (leaf 48856629288) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 66528305913909)) (leaf 4456953)) (.fork (leaf 122609976598687) (leaf 59930430972003))) (.fork (.fork (leaf 55531042021381) (leaf 4211015)) (.fork (leaf 5014110) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 693292363247137775041065943048)) (leaf 851768033450251791294591041608)) (.fork (leaf 1049843277800734667185862017064) (leaf 53188935))) (.fork (.fork (leaf 54352341) (leaf 4276563)) (.fork (leaf 455456154355) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4243805)) (leaf 4456945)) (.fork (leaf 76425118900227) (leaf 136905775440055))) (.fork (.fork (leaf 123709622493337) (leaf 4571545)) (.fork (leaf 54876693) (leaf 92919001325703))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53332287234073)) (leaf 114912724066449)) (.fork (leaf 457201197817) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 42334217805837) (leaf 55827081)) (.fork (leaf 4325725) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 123709085573321)) (leaf 136901614280857)) (.fork (leaf 58384693) (leaf 4407687))) (.fork (.fork (leaf 4489613) (leaf 4374825)) (.fork (leaf 70925010313305) (leaf 4227369))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 47380054034)) (leaf 85214231765019)) (.fork (leaf 4325729) (leaf 476665144109))) (.fork (.fork (leaf 59930162520133) (leaf 467805692693)) (.fork (leaf 940910596906454227163330347068) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 4538837) (leaf 4407803)) (.fork (leaf 458543538941) (leaf 56695539))) (.fork (.fork (leaf 4243837) (leaf 55990941)) (.fork (leaf 105015105675311) (leaf 96211495673871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 48934106112023)) (leaf 136904298930377)) (.fork (leaf 444985893593) (leaf 470624609051))) (.fork (.fork (leaf 4358521) (leaf 141302345441489)) (.fork (leaf 4555177) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 132507057823917)) (leaf 599)) (.fork (leaf 4432411) (leaf 70926889607277))) (.fork (.fork (leaf 109411004637315) (leaf 68725987057741)) (.fork (leaf 141304358985975) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 53332555702301)) (leaf 114912858317001)) (.fork (leaf 1079557465668652625655670014100) (leaf 120406925860891))) (.fork (.fork (leaf 106115288719541) (leaf 117110136316053)) (.fork (leaf 51129237069845) (leaf 95110776004621)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 4456849)) (leaf 125909315919971)) (.fork (leaf 4473335) (leaf 455858856691))) (.fork (.fork (leaf 54663675) (leaf 62128917192721)) (.fork (leaf 70926889607285) (leaf 461630923525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4366867)) (leaf 454248047345)) (.fork (leaf 4440475) (leaf 51272843340))) (.fork (.fork (leaf 141304224686273) (leaf 38655893521)) (.fork (leaf 101716973658265) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 136904835899561)) (leaf 74225826193411)) (.fork (leaf 437334549187) (leaf 136905775325399))) (.fork (.fork (leaf 53332690051161) (leaf 4325687)) (.fork (leaf 99509627953173) (leaf 4342039))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1158785629363652716749034913876)) (leaf 99513654485013)) (.fork (leaf 4489725) (leaf 43354087511))) (.fork (.fork (leaf 122) (leaf 123709890961617)) (.fork (leaf 822053845287203943693542785036) (leaf 56154801)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 24740957888517)) (.fork (leaf 861672762837928402911926845516) (leaf 137997233135739))) (.fork (.fork (leaf 623) (leaf 134702322065461)) (.fork (leaf 443509318355) (leaf 30239724216359))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 56875785)) (leaf 693292364427837485998026178568)) (.fork (leaf 141304224751841) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 107213323526147) (leaf 57269049)) (.fork (leaf 56908557) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 110512261243017)) (leaf 42336097181701)) (.fork (leaf 641) (leaf 99513654517813))) (.fork (.fork (leaf 4391269) (leaf 693292364427729395758477246472)) (.fork (leaf 1010224360840251973481320841240) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4268551)) (leaf 141303419347153)) (.fork (leaf 4243795) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 127008828055651)) (.fork (leaf 52883652708) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 980510172086854270676569718796)) (leaf 123710025162911)) (.fork (leaf 141303956250817) (leaf 96216999387271))) (.fork (.fork (leaf 67626206978075) (leaf 80823165411331)) (.fork (leaf 46732801122309) (leaf 767577834835439091427274276902))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4505991)) (leaf 4260161)) (.fork (leaf 4276505) (leaf 4342033))) (.fork (.fork (leaf 4588005) (leaf 4325657)) (.fork (leaf 4506001) (leaf 135804653068487)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 54499815)) (leaf 132506789159081)) (.fork (leaf 4358441) (leaf 134702322327605))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 47245819920)) (.fork (leaf 457066963705) (leaf 4211019))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 29139004465157)) (leaf 140204578889919)) (.fork (leaf 4407767) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 140203773452463) (leaf 18143888220177)) (.fork (leaf 54532587) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4301323)) (.fork (leaf 85214097530891) (leaf 123709622395033))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4227433)) (.fork (leaf 57088803) (leaf 58219437))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(monoC true 30 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4342101)) (leaf 4530727)) (.fork (leaf 70927023349823) (leaf 64328208916533))) (.fork (.fork (leaf 4260137) (leaf 106115691372703)) (.fork (leaf 58384761) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 51129505521691)) (leaf 4555235)) (.fork (leaf 99509359501333) (leaf 4243797))) (.fork (.fork (leaf 4325685) (leaf 53746059)) (.fork (leaf 99517413531813) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 69827109511223)) (leaf 140200686117039)) (.fork (leaf 70926889607261) (leaf 26941055115281))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 125907840344261)) (.fork (leaf 4243763) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 55531042086981)) (leaf 139104127393965)) (.fork (leaf 931005867408065628105368862776) (leaf 118210990497927))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 54483429)) (.fork (leaf 95111849811981) (leaf 4292973))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1010224360840251973481320742936)) (leaf 131407277777123)) (.fork (leaf 1168683104938148213610415063128) (leaf 4260119))) (.fork (.fork (leaf 4407727) (leaf 136905641074869)) (.fork (leaf 136905372803273) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 70926889590881)) (leaf 140204444672231)) (.fork (leaf 95117218521101) (leaf 141304358969585))) (.fork (.fork (leaf 135805190037703) (leaf 100615582834823)) (.fork (leaf 57645927) (leaf 121510330671253))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 58384705)) (leaf 53942691)) (.fork (leaf 58022805) (leaf 55810695))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 460288582399)) (.fork (leaf 35736342732817) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4506085)) (.fork (leaf 473577759523) (leaf 4309289))) (.fork (.fork (leaf 453979579121) (leaf 134702322573365)) (.fork (leaf 45501833335) (leaf 4571575))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 1247920940039705221737177874552)) (leaf 639)) (.fork (leaf 1010214688548219814063071363096) (leaf 4522489))) (.fork (.fork (leaf 141304358510783) (leaf 4260225)) (.fork (leaf 55073325) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4489631)) (leaf 250)) (.fork (leaf 123709890896077) (leaf 54893079))) (.fork (.fork (leaf 4538769) (leaf 55777923)) (.fork (leaf 54303183) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 643)) (leaf 4358529)) (.fork (leaf 44) (leaf 4334095))) (.fork (.fork (leaf 100616656707719) (leaf 172)) (.fork (leaf 35737953558581) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 138003542139035)) (leaf 4358451)) (.fork (leaf 4260169) (leaf 4465183))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4227345)) (.fork (leaf 48934106603603) (leaf 469148033815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4473303)) (leaf 4522491)) (.fork (leaf 55528894341157) (leaf 4260217))) (.fork (.fork (leaf 110511187370119) (leaf 43488321625)) (.fork (leaf 138003407855771) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 127005338427527)) (leaf 671)) (.fork (leaf 1158785629363652716749034520660) (leaf 467671458581))) (.fork (.fork (leaf 4440533) (leaf 1158778375661147563935220793428)) (.fork (leaf 53778831) (leaf 4325753))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 54843921)) (leaf 55958169)) (.fork (leaf 69823216672815) (leaf 4260121))) (.fork (.fork (leaf 55530505183301) (leaf 141304358969537)) (.fork (leaf 4309317) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 119311307415701)) (.fork (leaf 655) (leaf 4211043))) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 871577492225609515379708264480)) (.fork (leaf 4588031) (leaf 70927023808609))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4243781)) (leaf 4292939)) (.fork (leaf 100617059377319) (leaf 136904298930389))) (.fork (.fork (leaf 4489723) (leaf 4506063)) (.fork (leaf 4243835) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4260113)) (leaf 123709890928845)) (.fork (leaf 464449839883) (leaf 50467438656))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4391243)) (.fork (leaf 127008023044231) (leaf 67626072694811))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 18144022454287)) (leaf 4407799)) (.fork (leaf 4374789) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4407775) (leaf 5021748)) (.fork (leaf 132507057627309) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 841863304062557166928214392852)) (leaf 4522465)) (.fork (leaf 58399683) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 123709085573265) (leaf 478410187567)) (.fork (leaf 98416693764227) (leaf 140200686117047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 443777786579)) (leaf 4210999)) (.fork (leaf 99515801968661) (leaf 4440469))) (.fork (.fork (leaf 119311441764505) (leaf 114912858317003)) (.fork (leaf 665) (leaf 4473305)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 106115288703129)) (leaf 4473301)) (.fork (leaf 68727597867061) (leaf 119311039013063))) (.fork (.fork (leaf 31339772813353) (leaf 66528306044981)) (.fork (leaf 4587977) (leaf 4555237))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 135805726941411)) (leaf 131407143362735)) (.fork (leaf 127007083520135) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 95111044505613) (leaf 475322802985)) (.fork (leaf 141304358772929) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 4506097) (leaf 110510650499207)) (.fork (leaf 101716972740661) (leaf 135805324288227))) (.fork (.fork (leaf 53330676293661) (leaf 466194883345)) (.fork (leaf 136905775440087) (leaf 4571571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4522395)) (leaf 4587989)) (.fork (leaf 851768033450251791294590943256) (leaf 55530236715013))) (.fork (.fork (leaf 136903762026649) (leaf 121510062301261)) (.fork (leaf 59928820162629) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4538845)) (leaf 64328209031237)) (.fork (leaf 4473319) (leaf 51132995575837))) (.fork (.fork (leaf 4571585) (leaf 4235779)) (.fork (leaf 68726792233005) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 58039191)) (leaf 822024830477183337389646970892)) (.fork (leaf 137997233119323) (leaf 41743278143))) (.fork (.fork (leaf 56367819) (leaf 48185458718)) (.fork (leaf 1059748007188411278803332268172) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 33538661785629)) (leaf 31339772813337)) (.fork (leaf 4227417) (leaf 679))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 136903762043081)) (.fork (leaf 464718308107) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 5021876)) (leaf 46843117578)) (.fork (leaf 4391295) (leaf 463107498759))) (.fork (.fork (leaf 51809779796) (leaf 141304358985919)) (.fork (leaf 4473315) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 70922862534689)) (leaf 70926889394241)) (.fork (leaf 4325697) (leaf 452637237995))) (.fork (.fork (leaf 136901614280873) (leaf 4276579)) (.fork (leaf 136905372803303) (leaf 4243741))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 464584073995)) (leaf 105015105904687)) (.fork (leaf 35737416622125) (leaf 54319569))) (.fork (.fork (leaf 139104664330421) (leaf 53002939)) (.fork (leaf 792339658304644129070137081888) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 132505178595473)) (.fork (leaf 70927023611969) (leaf 68725987057749))) (.fork (.fork (leaf 130303739125805) (leaf 4407751)) (.fork (leaf 965653078595662189055595044870) (leaf 127005338443943))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 72018481422339)) (leaf 439079592649)) (.fork (leaf 106115691372719) (leaf 70925010083873))) (.fork (.fork (leaf 54696447) (leaf 56351433)) (.fork (leaf 4424105) (leaf 2698708711537573147103288501221146424141955106)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 89619258433539)) (leaf 4596271)) (.fork (leaf 53332555767837) (leaf 226))) (.fork (.fork (leaf 40132468775) (leaf 140202699579551)) (.fork (leaf 135805189939383) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 53762445)) (leaf 461765157637)) (.fork (leaf 95115071037453) (leaf 141304224751857))) (.fork (.fork (leaf 70927023808577) (leaf 68727732084845)) (.fork (leaf 4538783) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4489665)) (leaf 44535523156043)) (.fork (leaf 132505178595533) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4374801) (leaf 1188499817268455153417690808416)) (.fork (leaf 98) (leaf 136903762043093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 812149115899509319876720754696)) (leaf 51944013910)) (.fork (leaf 99509896388629) (leaf 4243757))) (.fork (.fork (leaf 57285435) (leaf 827006209390692394298373619726)) (.fork (leaf 48933703852101) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 1262776220732490710621275799678)) (leaf 53331750412365)) (.fork (leaf 128108608643271) (leaf 48933972287513))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 128108608643239)) (.fork (leaf 827006209981051255601953816590) (leaf 4358445))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 836910939368709853920291733522)) (leaf 111610833232003)) (.fork (leaf 136905775308983) (leaf 132506789404873))) (.fork (.fork (leaf 4424185) (leaf 1010224360840251973481186525208)) (.fork (leaf 615) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1119161876109595754168954421316)) (.fork (leaf 4211023) (leaf 54712833))) (.fork (.fork (leaf 4473317) (leaf 442032743119)) (.fork (leaf 4260193) (leaf 457335431929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 55040553)) (leaf 1084509830362490931464203714614)) (.fork (leaf 812149115309177476872504115208) (leaf 139105066262651))) (.fork (.fork (leaf 28039358603267) (leaf 35737416605713)) (.fork (leaf 46734143692805) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4292941)) (leaf 1049843277800734667185996464168)) (.fork (leaf 128106594902153) (leaf 47782756376))) (.fork (.fork (leaf 4506083) (leaf 4506087)) (.fork (leaf 96217938911367) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 66528037642313)) (leaf 141304224555201)) (.fork (leaf 58384725) (leaf 53328528777233))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 1247920940039705221737177612408)) (.fork (leaf 635) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 585)) (leaf 470758843163)) (.fork (leaf 18143888236565) (leaf 475188568873))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 56498907)) (.fork (leaf 132505178546321) (leaf 822053844696854088489839919116))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 141304358904033)) (leaf 58384685)) (.fork (leaf 647) (leaf 132506252353743))) (.fork (.fork (leaf 42145980485) (leaf 4555191)) (.fork (leaf 4276533) (leaf 891386950410734484999266664520)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 931005867666333557036501762104)) (leaf 871577492225609516479488393296)) (.fork (leaf 4588027) (leaf 112706183602245))) (.fork (.fork (leaf 96210421899303) (leaf 132505178579089)) (.fork (leaf 645) (leaf 123709085556937))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4374849)) (leaf 136905372803301)) (.fork (leaf 45636067449) (leaf 96210421866511))) (.fork (.fork (leaf 48453926946) (leaf 66526963769417)) (.fork (leaf 4210967) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4309293)) (.fork (leaf 136901614297269) (leaf 29139004497941))) (.fork (.fork (leaf 4276503) (leaf 106115288703145)) (.fork (leaf 66526426865737) (leaf 135804116164807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 125908377215173)) (leaf 4325661)) (.fork (leaf 44535388905489) (leaf 4276531))) (.fork (.fork (leaf 58384681) (leaf 54335955)) (.fork (leaf 140204713140347) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 56515293)) (leaf 4358453)) (.fork (leaf 4374813) (leaf 124808731320451))) (.fork (.fork (leaf 57056031) (leaf 136903761928345)) (.fork (leaf 4227353) (leaf 4489713))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 99509896421429)) (leaf 931005867666333555936184696888)) (.fork (leaf 57105189) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 43756789853) (leaf 452771472107)) (.fork (leaf 1129071441495703231432567619656) (leaf 688339999733990172990103502854)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 140204577906811)) (leaf 792339655980340863884071403552)) (.fork (leaf 100617059360903) (leaf 43433863553039))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 127005875364007)) (.fork (leaf 124808194449539) (leaf 673482905652448238364382052364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 46173003905)) (leaf 629)) (.fork (leaf 464852542219) (leaf 4440549))) (.fork (.fork (leaf 62125695672337) (leaf 1168690358751333830316596461656)) (.fork (leaf 871577492225609516479488393248) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 458677773053)) (leaf 4440493)) (.fork (leaf 121509793800269) (leaf 70926084087873))) (.fork (.fork (leaf 42682916941) (leaf 4522461)) (.fork (leaf 4497955) (leaf 114912724066501))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 70927023824991)) (leaf 4596271)) (.fork (leaf 96214716899371) (leaf 29140078338053))) (.fork (.fork (leaf 4571561) (leaf 96217938927759)) (.fork (leaf 66526426767385) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 4276597) (leaf 41877512257)) (.fork (leaf 583) (leaf 4391293))) (.fork (.fork (leaf 92918464454791) (leaf 91818415939715)) (.fork (leaf 53331750412361) (leaf 139104664461493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1109271653573455062323789299776)) (leaf 62129454227497)) (.fork (leaf 62125695672361) (leaf 4424081))) (.fork (.fork (leaf 4292893) (leaf 1064700371882249584611865968782)) (.fork (leaf 4424129) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 437468783299)) (leaf 55056939)) (.fork (leaf 31339638497305) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 49796268086) (leaf 57731139051561)) (.fork (leaf 139100905971885) (leaf 57990033))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 135804250415303)) (leaf 469282267927)) (.fork (leaf 1247920940039705221736103870584) (leaf 84122371432583))) (.fork (.fork (leaf 106115691307167) (leaf 55024167)) (.fork (leaf 100615985488007) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 473711993635)) (leaf 53582199)) (.fork (leaf 123709622509721) (leaf 54155709))) (.fork (.fork (leaf 4325683) (leaf 18143888236557)) (.fork (leaf 4391267) (leaf 1178586625400023222798062420060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 35736342732825)) (leaf 4276521)) (.fork (leaf 132506789404841) (leaf 4456929))) (.fork (.fork (leaf 55450203) (leaf 136904835915977)) (.fork (leaf 101716973494325) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 732911281978543932467369508872)) (leaf 56138415)) (.fork (leaf 123709085556881) (leaf 69825498701903))) (.fork (.fork (leaf 44964896879) (leaf 4358465)) (.fork (leaf 4456887) (leaf 14844950634499))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4309347)) (leaf 135804116164759)) (.fork (leaf 56187573) (leaf 125906229502117))) (.fork (.fork (leaf 4538779) (leaf 121510062301381)) (.fork (leaf 72019286728707) (leaf 4374837)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 58384669)) (.fork (leaf 132506789388457) (leaf 4342045))) (.fork (.fork (leaf 4292909) (leaf 136904835899593)) (.fork (leaf 4309253) (leaf 53332287348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 68727732084829)) (leaf 53332555767885)) (.fork (leaf 113811198697607) (leaf 4391245))) (.fork (.fork (leaf 132505178579145) (leaf 5218911)) (.fork (leaf 130) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4309321)) (leaf 452368769771)) (.fork (leaf 136904298930329) (leaf 4473299))) (.fork (.fork (leaf 138003407790235) (leaf 69827109511255)) (.fork (leaf 58186665) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 57629541)) (leaf 445254361817)) (.fork (leaf 50601672770) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 128108608430249) (leaf 130307497681093)) (.fork (leaf 123709622493385) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4407779)) (leaf 463241732871)) (.fork (leaf 62127843385361) (leaf 66527500738633))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 931005867666333557036501631032)) (.fork (leaf 4440531) (leaf 4424089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 106115557138605)) (leaf 87421443301511)) (.fork (leaf 140203907735727) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 68725718491165)) (.fork (leaf 458812007165) (leaf 99517816152117)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 85218258296859)) (leaf 473980461859)) (.fork (leaf 631) (leaf 26941189365801))) (.fork (.fork (leaf 118208171532423) (leaf 42414448713)) (.fork (leaf 68725718556749) (leaf 4292989))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 34637770743847)) (leaf 134705544077493)) (.fork (leaf 4235779) (leaf 4473271))) (.fork (.fork (leaf 58384741) (leaf 681)) (.fork (leaf 114912724033613) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 55433817)) (.fork (leaf 99517816021045) (leaf 132506252353741))) (.fork (.fork (leaf 42334217707533) (leaf 39192829977)) (.fork (leaf 87420906365063) (leaf 649))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 1049843277800703140339202981928)) (leaf 35737953542169)) (.fork (leaf 461496689413) (leaf 4456873))) (.fork (.fork (leaf 4227393) (leaf 4243821)) (.fork (leaf 935920755438411884356153589818) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4276569)) (leaf 95115071070253)) (.fork (leaf 4588017) (leaf 132506252353681))) (.fork (.fork (leaf 134702591025205) (leaf 43085619283)) (.fork (leaf 4407759) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 66524279119897)) (leaf 4358509)) (.fork (leaf 4276565) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 476933612333) (leaf 4325717)) (.fork (leaf 68727329169461) (leaf 51133264076869)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 109410601984131)) (leaf 136903762026697)) (.fork (leaf 4538777) (leaf 96210421899279))) (.fork (.fork (leaf 130307497500845) (leaf 140200551833775)) (.fork (leaf 1247920940039705215139034103928) (leaf 141304224686305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 128107668906183)) (leaf 1158785629363639204299945443412)) (.fork (leaf 136905641205941) (leaf 58384657))) (.fork (.fork (leaf 53330676293657) (leaf 1183547452611514839356069757022)) (.fork (leaf 48934106505241) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 7129)) (leaf 4505997)) (.fork (leaf 70927023825015) (leaf 4342021))) (.fork (.fork (leaf 4587973) (leaf 70927023825007)) (.fork (leaf 29140078370853) (leaf 141303956299993))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 132506252353737)) (leaf 101717107974313)) (.fork (leaf 443643552467) (leaf 66527500509225))) (.fork (.fork (leaf 450892194535) (leaf 26941189365777)) (.fork (leaf 55401045) (leaf 57072417)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4268551)) (.fork (leaf 112711552868493) (leaf 4292929))) (.fork (.fork (leaf 51407077454) (leaf 44025258081)) (.fork (leaf 70926620958785) (leaf 4342041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 134705544192197)) (leaf 120407194820635)) (.fork (leaf 58203051) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 96218610196615)) (.fork (leaf 4555201) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 140200551833759)) (leaf 4227333)) (.fork (leaf 29138736029701) (leaf 128108474425541))) (.fork (.fork (leaf 70926889525313) (leaf 56711925)) (.fork (leaf 62129453998121) (leaf 4374835))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 140203907735783)) (leaf 58383297)) (.fork (leaf 66526426865689) (leaf 56335047))) (.fork (.fork (leaf 94018647187587) (leaf 65424633258007)) (.fork (leaf 56531679) (leaf 50064736314)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 4555257)) (leaf 54680061)) (.fork (leaf 53332287348809) (leaf 42951385169))) (.fork (.fork (leaf 4276601) (leaf 131403384971311)) (.fork (leaf 40669405231) (leaf 445120127705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 53331750412305)) (leaf 110512261111943)) (.fork (leaf 64328477483107) (leaf 55417431))) (.fork (.fork (leaf 4309357) (leaf 1109271653573446052925511303232)) (.fork (leaf 35738356211759) (leaf 78624276406403)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 871577492225609516479219892256)) (leaf 455590388467)) (.fork (leaf 4407711) (leaf 460154348287))) (.fork (.fork (leaf 53565813) (leaf 4243789)) (.fork (leaf 132507192058031) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 118207768879239)) (leaf 56892171)) (.fork (leaf 66527500738601) (leaf 139104933028021))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 66528440164439)) (.fork (leaf 35737416605737) (leaf 123710025179345)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 435857973953)) (.fork (leaf 4522457) (leaf 100615985504407))) (.fork (.fork (leaf 105014032031895) (leaf 4456897)) (.fork (leaf 58006419) (leaf 577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118c4d64b0790020c7a582c6cd03592c0e0d686cd09112c06188801295ff238457ec31111a5286642984c695f72bec3c1816114312bee4be816a95f30e841408a0115ef09d41a04af595de19c2579c21f04ea0d041da84cb0f1d2bc61ff852107412bbe45785dc940328040a74a0394060252576c7351431285e3cc8a1695d7024441d4ae98aee09aa573c6c307e92b9606e877a95c712b40d34ae1867a00aa56fc8c10bdd2b76176873295b711c40ad4ad98fee14b256bc22b0cf12b561d580a495a721342c74ad1850a1b7a567c40d01e92b361a58040959722042db4ac9856e1c02563c43b02552b163e184fa958707e43214ac186e601e255fc0cf0ec92af624c81929577232c2fb4ab985f61ce255bc7ff0a71282e23b8a0a956b058c5054ab38ff6282a558c53514152abe1178a0a955b19fc5054aab8ba213ca554c5d103d92a9e2e88636954b282c1c3854c935f26bc5054aa38952282a550c1a314152a7e19c8a0a953b00a45054a9b917a282a54cc5eb14152a5e1758a0a952b1cc45054a9388de282a548c15914152a3e12c8a0a941b282c3528a0c951b282c0c78a0c9517282c1938a0c9513282c2fa8a0c950f282c17b8a0c950b282c39b8a0c9507282c333854c9503282c1ca854c94ff174403a4a7d8ab2282a53dc5d1118929e630a8a0c94ef0d3c5064a75808a2832539c889141929c62de8a0c94df0af45064a6d941a00b4126493d927a2832535ca0d0be20932534c84f1419299e2c88a0c94cb0a1c5064a638dc22832530c40f1419297e07b8a0c94bb1e5c5064a5b8986283252cc1bd1419295e1a68a0c94ab282c2fc8a0c94a7282c17e8a0c94a31cec5064a4f941a11e45054a4d941a08cc5054a4b941a1a145054a4994160ee45064a47941a02ac5054a45941a216c5054a43941a0a545054a41941a22445054a3f941a08b41264a3d941a19ec1264917922e283251dca0d047a282a51cc3c5141928de0588a0c946b21945064a338b422832518c29f141928be3758a0c945b17440ce4a2b8b1a11b4253865f041e1de4091872f0f420e940374a298db2095a513c01314470c442284a05940a12dc14049398d76283449e8939141d28963c7859f08fe287426583b5144a28144e18a1b05620f0c1408305096e0f9411880ff1445289613a83410501288e22381b0943b1dbc4e18a1c9443271450fc76f143b1f340d84a1b940222bc4af895d043e053c2ee8a06943316540df8a17942e286447288a0943325e44bd842310d2158c15c8648942f239c4504a1584ea0d041da4a118ede14143e686ad1421284e480854294230d144e081b0941f07f402c4a0b9046282a506c55d141719841c44a098742256c3384a07874227a43384a059086280e3f28a01915e0b724ffc2e1091927f6391848c93f7119424649f982a212324fbc523091927d6110848c93e70e6424649f1806e12324f7c1e5091927b6246825102f127ae246875702f127a6246831b02f1279e26a854c93cb073c2a649e38c4215324f0c35d0a99277e028854c93bb22642a649db836a1a4a4ecc03d0d25275e43e869293ab16cc34949d385661a4a4e8c6fd0d25273e21a8692939b207c34949cb8aae1a4a4e4c69f0d25271e3028692938b1a4c2a283d293871a4c12083d293831a4c37883d2937f12340cb80c0937b123419680c09377123400b80c09373123446680c0936f1a4c34d8316936b1a4c1ed831693671a4c064831693631a4c3ae8316935f20dc2a649ad868615324d5c54d006a09324d4c54d03c609324d3c54d0c6209324d2c31701261a4a4d1c1ff018126861e080c0933f03044308754933b030420f8754933703043508316933303041ee8316932f03043b18316932b0bbc2a64993862e11cc0604991862e057c060498f862e14c4060498d8ed60c5a4c5c199062d26264678316930f17ec18b498586020c5a4c1c73f062d260618b8105000125fe18b804f000125f618b8893000125ee18b85c5000125e618b82c9000125de43d817892eb16bc0bc4973855e05e24b8c06b02f125be40b817892db154c0bc496b84aa05e24b4c69902f1259e1ec817892cb05e446d848c92c705e4305848c92c30c3c0bc495f82f2090c246495d82f221c4246495b82f21be42464959870609324abc08704992556418824c92a7120c1e9495182d20f4a4a7c80907a525362a083d2929708fc1e949498d120f4a4a3c3d309b21a4a4a2c1d507a5250e0bc81010ea925060bc879d0ea924fe0bc81c50ea924f6461824c927704ec12649398fa2093249bc50b049924d6103824c92671954126493186fe0932497c56f049924b6131824c92571adc1264929849a019c2a649278aa20932492c24d04a61532491c24d07aa1532490c24d018a153248fc24d0eb2153248ec24d091e153248dc24d02fa153248cc24d0172153248bc3af0499245642e875492270d643aa4911912a1d52487c5c70ea92436165875492171d5432c80c092131d5404280c0920f1d5445b80c0920b1d5417280c092071d5439480c092031d5423480c091ff1d54210800091fb1d54085800091f71d543d3800091f3093415a854c91ef04a412648f58f820932479c4f9049923c60fb824c91df190412648ed86e20932475c01d000123a600084b9062d239e0008367062d23960008065062d238e0008813062d) (ReplayFast.packedGroup 6 0x1ca61fc965116530be5358c2e987b26e456d87c697a3242421b8a9b0716051c5e7870717a20c1a604c9af18112c8e5628b22987724f40e54bf3957e2fca5d3ca9b174d2f765628bdc96272afc5894939958a24e25a6cad516992f9e5748be6932f2aec6004a7f932e29fa516ca3d14592c9e5368b2694132ba45044a1f9576287a586c9af161930e654d8bce986f2b2c1c8816d106530d64d78a9b181130ce09187d90ef130c620a851c985f2b1402c821509b530b656086dc98572b042054c11968218fc25f8c1096232a0455f81fb16212bf657e87509853234c613c3110ced309619b8228984710cc3bc86230cbd2c7e2b18b1f11ca22825ebc68d0de60d945eb4c21804e305e1338a0182862e060e88b6196c202bc1828b8104ea28041f28c170a092cde59b875e983f0c141e14b418ebe2d045094c1d8b96306e0468c19894e28a62368beb8b1a304e609836f17d528760938c15982a28745798a28982f2bcc1584c15936e2872609c34912fe095a608c97f04ad303e560826d0f8930364958abf122e1fe452c84e098172ba41234c09958a14fa603cacf09613016362851f16032afc5408ab716021d2a601c55b06192bce4af895d15e5288656087c497472bac32b4aed957608325fec947147a292c5fe4b2394d6037c49681d6963725fc12b84bf0c7e2aec4be816b16362c8c3e48308942725f40b5899d07f22bb450949c59302095c4e280f112ba257c33a8ba315e628825d1cba30bd12cd60668b3498031974545883497ff221c27f4bfd8e9229240c28a2d08c209725fdc8450c66249a5fcc4e5084d2fde374889a97eb197c3bc4bf3922e076a501ca030501287e2028a490b09287628283e5060a02bc0e8814304ce009c29487930db219d412b85e9143a2e8e1f8847f0a26167c1af4a1595d21c241fe8be695e72bcc50a8af4938b26044e28ba304ae0c1407886750bd20fc4289835f0b3e0f0c23f82b1136e287a5f8c64d06c12fbe25f81f497db251c55f8a3d114e045442287710c0228b45278748968f2d1c28d4af7935e2b143a34a1b94362bdc1404aef935e2b144034a0980be292c38b4a0193da27ac10f8a0115de28225a0c0cd16812fae59b875e97d310541924b0196021d4a507c93d158a24b453183ef141d2f9e1e78a8d10192f965628a6b0eda298426d4be38f7e1a725f0c21f0af92f7e0ab871d101d2f764d7853f021a1d1a5edc29911ae271a5ecc0f917312f5e0a4883c96b32b144d78746944b0c443a84a2985622d840e8814304ce009c2948793145219d45128b58942b27a41d08a1505012f564728b7697a70d8432682a297a30cc415f4bcf828e2e9a5e6cb2f00152f2e1fc8aed0a852f261068bc79446234a5e2c147174e234c1dd88e10a3e2c4a5e1c4e5049d26de3c784cb136e0ed25b2c3c916ca0c225e0c67501e12efe19880a0936f27b44db4bbd94fa1e842b949b7936e256c338828115de2eee1a0821f04e92ee653b88dc976f0ffc1cb85210e3e28225dacacd03992ece3728834976318641004baf8cbe036a508ca1108fd2eb611b8506975709dc004896097531dbc23f4ba7935e2b143a34ba5971a0ed4265878e974727141f28b3b03612e8656a88dc973f11ec0c14b9d88721a725aecb5d04ad2e6e57386649733144c35f81ee96db2db43c74b978ebe1a8c2434b95813a0e84500857c9727288423f4b9187fe19c45c7c71f072d2e3622f821f04ea0d041404b8187ca2e042824b37892e2cda59ac16f16692d7e5af801a95f7086457d4b6196c208ea502ca050ad12cee59d844696fb2df43c34b8b90ae231c1404b1b963618fc25f897f04ad2e2612b84bf0c7d2e1e18884bc970b1c345c1c415000525de56f85ed12ee06925c0c2810f1e0d045b64b5d86be2d725bfc72f07492df6338871f0cd12dee088831893372b4c4cd4b1b96362bea5bcc3df0a2e06ea503c3ff072e148438f8a0696ef2b3430f4b75862220b253dc98f14f52bce579828096e709bc2f94b71824601bc229822907e217a24dbc9b705012c7622983f096a317a45a84b2395f62c8c50b8b1d0d152dbe30c865096db0ed42654b199632202a5b5caa50f152c765898b1d06112c4e5408b1296d32c143074b67866209925b2c11300b61f7a5b1c86311352d864688b5f84b628160998b3b967628141184b5d8a2603c41f88b5b8bd219d25a4cb490a352d662f48b5786be2d5628983f096a7287c3a2803a96a308a40374a038682280c04e4b4f88f617225a6c879141a16b25a5c68d0de52d2602d875f02261a8c24383c8968f0f24089805a968b0cc409a49b793d60e8450ac78f140228542654b1b963608624cdc99b136e26f40bf4b4381a620125a0c80b167f198c05b84df11492cf6356847e967703fc3c74b39826a0cc41834b378a8e2cd643681d90baa0e3457d4b33824601bc3ec83a50ef21cba598c47b02f52c2656289af03521e244698a7b16112cbe20a80fc965b2a040ba4b2b84262ca63af81870d461d32593c96306d12c962458987049124560a2891504212c8e429847507f22c86331875f114a033426f880b016d2c7e4bc8422963b086458dc8a509be02dc4058b19819a1d7a580cb0111c12c5e587879a962b24dc55b837504212c4e54f8752961b2b145864b118a3e1d4a587c31111c12c360a3874696170cc41c74b098e8e)) (q (ReplayFast.packedGroup 6 0x124c3fe89a49b7f29042c1804b0b8136f651f84ef0c0231326ddca4109de0d542e04b6b92c61b342008b6a9b731b3434089a49b6f28fc0bb8c4c9b6b29040e385c09b67258c13c8b6a9b63258c04b8b6a9b5f258c2c08b6a98032aec3238437180128561d1870b14292f7e5408abf087e2f7a6d6cae7029526ce56489b302a936ae48b8abf0c5136a648b8abf114d369e56380ca96ef250c5bb4bb592862ed26d2c93f15b60be26d1cac9036523ee55c88fb0eb536865358ac500b1367e5358ac506c5367648b8abf114d366e48b8abf09c136665358ac503ad365e5358ac509b5365656289af0901364e56289af100d364656e89bb0a5d363e5408abf0ea52cb655f8b2c964b2afc5408b249b1b2afc540824891ff2afc540848a959b26e456d8644936b26d456689bf0d0d2b4e56988ff10e529ee47c8415095e29ea53fca3b0d9a18f453f4d8b91f21e0453d49b191f206a453d4aa7958e26c45534aab958e26c45554aa9958e26c45544bd592862f526c4c9290c9a04fc32d4d87925220e4227865a9b0b24a4277850f0cb5360e49487d50cb5360649482090cb535fe52a84e501f6070a620c94702221ef46204d7d928e105427a8c409af7251c18881f3188135e64a386cd0c7631026bbc947024a310250ec75f030e28742ad8608966b1d7c59a818698071d7c50e8c0296970c245a5836508ad2bee1848afb016e137a5b9c16b16e6150a5e5cbcb02d52f5e5eb816a9aeb05ac13782f09ae705ac1fc847497772eec1404bef85020bd41484a05868a00ec3568744983f0d141588a05183d2f061a2803b140a17f259ecb3d06892d0e5a1834498370ac42198c1b10c6014a5afc2b100762d7c1e14baf85620f9460f4b6396c60ac260ecc1d053a0ac260ccc19041e048a58ec12317022c72500ca010aea07ba514c1ef175e28a260bc2570c72305c19b8bc09843095c0378c210fe603c259bc2570d3a2fbc59b4b5b84ae2d6c0784d718062150a5becb7d07412e3e04e8671171e1b2a5f0cbe101392d865b084d7086535be3118432984b18e40378c17184935b631c806f182622ec1d24d6b8c7222ec04f4beb97d60ba431c4b7f80de2dfc6094bb18f1e2ec40d84b6f96de1e3a6b4c78f009201fa6b3c7cd03612cee59d81b09acb00ec1f285fc982b00ec3b78744973b30545ce49458c9a219c4a249278c9a13ac4934a2d8c9a0f9c5164d638c9a0db26b0c64d008d357e32688969abb193437a4d5b89ca168c4a24a5189ca0cac5284d5989ca03545164d5789ca077a6aac4e5111d354e27285489aa313940384d4f89ca08926a6c4e503d5271e0888495138d352e08888de9a9304442954d47882a162c0774d45882a062c4e348e9882a20944744d43882a1d026a0c415007134fe20a82c09a7b10541d84d3b86220a0c0774d3986220c8c4e34a8f862201dc5474d3786220b6269ac3110e7934ce18886969a6302d43b38a50987702d414d8c3a9a5f02d412e8a2c9a5b02d44354d2b816a16a2694c0b503a5349e41c80b31289349641c849b14a1348e41c87b3124d2c9e41c8431164d348641c844c9a3f20e408c4d1d9072169a68dc8390549346624987f4987f0cc40108c3e93df0cc427489ee9a2f0cc420480ee991f0cc415f8c8e9a2b0cc435488e89a270cc422e4d1186620572687c3310bc534362c186ed1289342e2c182f29a13160c3d24d078b061622682c58306d5340e2c186909a03160c21e496189de0c744b04cff89de0a844a24cfd89de00545284cfb89de07a45934cf989de1e8c61d4cf789de1dc45164cf589de2322679c4ef0d2933c6277824499df13bc2df4ced89de207258fc68b075a104a50bc68b10a6285a5ffc8690b4a2ffc58f4ceb8d9a1ec44f74ce98d9a00444e34ce78d9a208454749ad8d9a12ec4d649a18d9a08e44d04ce58d9a1c0a671c6cd07ad338636685b0988f088c6234cdf8df62c9a66ec7b7164d336e0908b2699b318445934cd7818e258266ac18112c1334e248896099a30f1c4a24ccf832a2942666c2a914a1332e0f38926999310ac4934cc7820e30ea662c41b1875330e3738c3a9983134461d4cbf89ce30ea65ec6af145932ee24f8a2c9973018c5164cb787da30fa65ac11d13dd32ce15589ee996310b44f74caf8ec2271a656c789135932ae1a98c8e995322346474ca782ce2682652c8031341328e03d88e895ab066c4024bcf8e5e027a57dc8a515f52fb65fe8bec97672aec5d94bc9957628345468bc9179d245655b8914977b2aec5de4bb995aa2ee2650cad50009327e56c80ac993b2b941a84c9b9576212264ccad90469325e55b874a992b2b642244c9395b2080a648cad9026d323e4848706991b2adc3874c8b95821e52644cac10981321e574845a990b2b542174c8395aa047a640cad5055931fe56f85d298fb2aec1c24c7b9576022a63ccad70ee931de565835a98eb2aec2b948e991d20f8a639cae9115526964d280a698e32bac2b84c6f95c21caa636cae90a9531ae57480bc98d32b6429d4c6795be22fa632cabb01d5318e56f81a498c32b7c2554c5f95be0cea62ecae905a9316e57485d698b32b2c0444c57959620ca62acacb04152b3e56783b298a72b7c2f64c51956e0842627cacb0a2131364a3874898972adc3ed4c49956e0512623c9650da53116567853298872b3c33e4c419506) (q (ReplayFast.packedGroup 6 0x2c646088b631da210dc0968bc515da2bec5438eeb166a303468d862515a223bc4978c490db611645144c5f8c960a4c62f4efb94fa072463a4ef99336321277bc13919d52f4e2b08db09deb0c2c67b4ecd8db63b32774c8ef1822241c5b18ed1166e0dd47748b3706ea23bc77a892f1c0e2cdc5c48b1915f60dd449788a11dda3bbc70f8b349dd3340c5c48ef512fa2c6457d8885125e10dc1c5851f1c1209f47098ee90db62cd46468bd31ddd3bd64508ef3925e38143f48099191a38645fc80549de3054c5c84eef94ae371a776ca3511de24bc151842517e228b467a8cf918a20c2c4b587191b493bae16d8c2c978b1f245e24e0591da297c4978d97054635745f88e049dd322145898b830e1a0c4c5df860f153e0b446168a89150e31ec674882f01b227946bc4b858f9210dc28f8b85132d3b7e51c8ede988b0a3463f4c1b96c62b7407c84c51452306c36d827103e23112773ced30b563b42772ca1712fa35ca771cc150a0a359c4e08a049dc309f468a4edf861628b465d854f174229e46864e99953e3a6276ecd971db7184c6cc4ed98c8e2a7c6024ed78b0e343276aca5314be2c445b24a278c8e30045138c969da72e246fa8a1916322cfc4be8d729beb37d45ff4ed18b3e0d7c5aa8beb1ad62fd4608890716c53b3e0218a0d14fa30f46d84ecd84e231226f5c00f1bd53b2e4978ad10c563b265cc8ec78db63122762cb8d02362b8419a8d9d14ce280a761c86f16a13b0636b8ebf92ae36da75ec959076e0de275dc917023633240d58d9a9d732a1c6164eb7953630e45e38bbc9d6b1c146c64eb392ae37b2758cb4f17793abe2cc8a6f116a33ea756c92b17db161c5f64eab94ca24d41cf8d9c9cff2a4473f4ea994d20c540f0884b06f6321c5278c649d4f29946cd4ea594ce19bc6ce4ea390523192750cc0917ba04e45db4e9f86fa112c5db4e9d948e29146644e9b948e037c0738bfb12e22eaa74cc705160130ee61d808e9d2f0fcc6294e9591ee24b46d08d9f1496292406f8c3b19822eac749c95919bd3a36312889d1a3a3a3467c4e9195b22d32747cd1d19853a365248da09bdf14dc47b8a4b149237bc6614e8b94c2365a744c82b0f9e2eda743c70d132d3a1641587cf1c7d281e22f819f0e4e281a717c9591c5d2e165c28b129bab2eec17184a31ba93a0e4988a5f185d3a065dd81390106256a73fc21315ed39665aa8e59179d39f64ef8e7b955a2daa73ccc8f060d354e6a9841c9cef1b6c6254cd98b32256445a8a6f19b139d673a8bba9cd339a45944e5f91ee397a73ac7cf1056256a739ca6918c939c66cb8e6f8fd23232736c8f104363142735ca99181139a66068b649ccf24bc0798c8c9ccb020c09c82c51729398e4968a611b4139862ff8d949cbf28dc3418cbe9cbb03a46a58c6a9cb7105c5d04e5997320fec5a84e57945e3912614cc291911395651888f517612da65b48d8e9ca72b6c24e8cbf146e30ca728ca491971393e63d8a0d18d539364ac8cd89c9736844988b9716c9390e43a89ed13d639047214e499776256e4ad8af89c8f24045b94b95972a2f844adc95b15e935c658f89011ae1391647b8859197d390e721892d1b3d390e7208875125a037c6d08af51496292457880a9197e249466c4e4189460b8c71fcaf515e138f608d8bf91c761bbc6d04e3b88be128c1718a069c73003c6f54bb1890a32e24e1cad513862ec271bcd4f0ddd38d610e88fe9c67270459e4e3195e61412717c59909463362716c57b192d38ae22a8d949c531f8c47f4e2794a62a6c54a8e23143a24b4712c33f1b31388e5ce8b9693df26744f74b3392fa35cc4138a1696e307ec3e48b1f17fd340e5bf8bf50b3e2d8c1af8c1116aa2d42649cba11942324c1e682c31a062b4a649cba119420f346494b81970206243018b709827304c0078485166528ae5158c129c43211c6d64e1f8b6a05343e48a9f1c360b4470f4e079c0e2cda70fcb13150e0c4c70ecbbf1859386e28f8a9f0f92363c5c28aec9c33297c6cd4e17962a2c4a70acb8b16dd384e5fa8a2901da2dfa708cd9b0cd632326f1ca771bc5383e37281c91c1b30cc5bf4e0b94c23192704cb1b086e2c5668a83129c0f381c1518bf115a22c52703ce0706ea36845238a4906ea241c4778a6b01ce037c3f48c8d0c4a22746918cf912e22582703c3751b3d3816646866b1c07297c6cd4e0196aa2f3c6b58dfd1bd630ca6ffc8750236297c6cc80991b3537f65aa8bcf1ad6003c6194dfb95422c926fcc901179537ce6f98a169bef2a845884df591ce22826f9c90116e530765fb8c1d17ea2f3c6084df190ea25642cc844119b2292c6d04def8a6e2c9a6f6ca791b6d37ae47a8de9947232e26f3c68311ee0de25dbc45f176d379659d8d649bc732845dc83cd15a5378658c8b3e9bbf21d422f8d2d15e22f840118a6f19bd377636a8c7897cb2f945c54ddb92fe25f46744dd59baa2be26ecc95f12ba375e5f08b951bab27a457a4bff92f62ffa4e2c9c51ba713dc5cb4dd187ee10dc64b8a2715d9373e54c8d8e9b9b04c449287ca9b972a6410e82131b93363c57f8af697cb257c4ae845f140d2ade2808ab7126e2f945e9870e978b2afc54c8bc49b8f29ac562833f09b52c564778b14989b28fc326800d1899371652084e50c3617026e1ca41016a1e7c2e04dc1948220e426685c0934b) (ReplayFast.packedGroup 6 0x2d246f94f4591a6288c6138c7d150e3c127a1c9ed13d62edc5fb8c1517162dba708c92f022a22747084f418c1e0c4c5828bbf19022a247824f3f9dce2f3c5fa890716c53b6e19f8edb1b8d3cf653e8c329e7730cc53e8aec9e732e0c3868c7a9e6f266c6404f3595b22fd41af82df094235bc6198f3390fe3cc653e8c7a940b147c6c74bc7886e30e45e389969deb2d6c27b4b759432241c4808b9716c62d1c4ce8b729bbb24ac6ce4ea592563a925b3cd0f177e345464489db1365361676885ab1b093b5e518892b14ca31941cd87ef1a363b5c6ce4c438a3e3c9263cc791073a0e4c63c8c891a920e026c2c59f06be2d545ad84f711c63b9c5e78bf51c26241c48088f3172e2d8c5a3899d16e628646fa8565125e36142cf835f16aa2d6c27b8b971dce2f3c5fa890716c6284c4808b47133a2dcc50c8df51a0a2d9428f8565167e27b44f589bd137626e44798a3111c63b4454c8c431532147c5188f2506262c3c5b38f1b1656296c6e5852518ca326c56c8ab9103237746b74c439a06310c54c851f125e15944798a31179e2fd456c832f105235bc5ba8f1b1656296c64a8bcf17ea2fdc5db8b8b16de1bdc60a4c439836319450f8a5b15722ca45958f1b161e309c5c38d37164a3bac6448a89150e274469c89c9117232146d68c3315ae3bd46214d8597c629847958c8d0fd23a2c6e582a2988718d447d4c1b8a4a19b45f88f1096eb2c3c5ba8dcf1312261463c4dcb925e2fc45688c50974b24b4738c62f10ea39c25daca99028e2bdc005851f17063c92684c71918a2318c694cd29011d241656887151d91248e0db84c5191d3706532892b146228f447388e303c2046c64d8c651b3a303440c88fb0f7218d46938dc11e46253467e8923197139e673c8b589c27241c5b18b2114253c6e4698af69dcf3b9c4be8f1a92df238c4138a61145e24047058c9b10321acc41488fb12de18d264ac62f03c232e478fcc5106663192792ca991e493c6e5c48b19167e35cc50c8f1b1bea16ac7684cff945e24b441388f31dde0a8c2128a2d0c0633fa4b7c8f3147a240c49e8cf519f236944b78dbb9b7633f2770c8ad1dc13c6e5c48f1b071622844798a3d163230444838b63145e24f47688565125e341457d851f1e3e294c5308a5b14d22cdc59a8347192a18bc65f8cb9191a314436d86cf1c26332438c82d70616180c7974c95925e15944798c95068e051c1c5890716c624142e68d091a162ed45d28b591b96306c1834ba5945e23cc44e8cf70aca33e4497893d147a24142e68d09176a189428f8907174a02a462186db0d9e384c691860315ca3612621c0550b9a310c3018d5a9887342c28f8e13107e310a5d2ccf7158e2e3422f8c1d182a2e9428f843f1b9e0c4c68a827d16da2d4a5d2cd031dea180c60c8ba50a0a28144f28a0b16de2e2c7518be0992b2b446284f1f97122c644508d0515f624bc2b288f3147a238c78d8c11120e2d8c517893d1e3e147c1c58147153232544c28dc89e3f2cdc7038f2b191a31443f486cf1d160a8c2128927145a33e44a889711e3d3cbe4b88f2d9b120ca46d24f0f971a2db2621cbab0d4e310a751c8b9164a2cc46bb4f2b8c4a3ca468e8eee992b147c497856511e628f4517893d120e325436d86cf1c263cac4798a2f113a01547518f0e9e57314478887190cda319419986b3197a28b469183291e1a331264acc950a3e24bc2b288f3145e241449e8907191a1734312889d00aa34246858cf919ee353c5da8c9b18ca206468f80a9014620a40dc8bab1886384a64ac51f125e159447988e3145e24044838f29191a1b6c7098f110cda18d47904ea39a9e3a8a621c1091885347e51e874f1aaa33d46768d1f1b4a25bc4b58a510abe32543018d5a992b369c64a894d18e53416497856511e628f4517893d14ca341460681151a3633b467c8cf70c4a1fbc6468f1118ca1b3c3a78f2b17f53416532892f0aca23cc4718a2f12023ca4646866b1b361ea468d8d050fde3c82795c9511b4d3ca651789010b9a01546828d4f1e413c967928dce9e4f363c792c28b11fd3c8e6ce894b19fd3c866328c9b103223ea58acd1b0fde319260dc43f191e306c6814e139a06384c21f8b151b9d3c7e00c8d849e3b1c646284ab781e61df455b4e379c6e382a773cee71e353c6678c8c969e3725f47844f1997d22a6c0058af69e2f2bc40118be09e2b33cc5d08b6d14f214145024d5192a225c414985d91b4e35446c14f138b6a0b6c7828d4919453c46477892f191a314436787191e1f28d451e893d19ea33e477a8bfb1e1b25c46d24f0b968a141a784c90117123bf2783c0ed042e23a2782c5b51dd53c0e51c8ef497a72a6c10985b515ee27d65e38aec9b7329046dc4ef781da085c68a4de1943237846b94f018f92147c5894eff8f922c4a77ecb2117953ba651c8ee5861632e2773cb891dce2c6459f8ee517123ba477e8ee917123b4477f8c3911a6288c54d88ef1822241c5b188a1086e28d478088a105b6261c59a8aed181a29f408a8ef518313c060a38c3915360c1c2ff88d3184e2f445cf8f0113ea3bda780c8a1146a10dc477890716c63c04312889d1a3633dc606830b166a30647758c89151227e44f789e717a53c06477892f16c62b4462486db05a628a277fcee917122c645e28afa9dfb241c6818c3911a6309c51181471536)))) (q (q (ReplayFast.packedGroup 6 0xf2c68184851e6a138c1628b9916fa35841bc895712893ac65f181fd1d6233e42128e9496fb09a463086a716fa2e3c4ac8a6f19b53a5e67c8e969edf23d42428b0a9d23167c1af8b5516b613dc4df8e911e122e5c5a38df3120e2d8c7b7807d1ec53dbe3478f429d232fd45e78f089ec7167c1af8b551dce28d447a8859198a2d0c1e58b509a9b2fe46a78d4d11c629947b14dc983f6147c54c8dc8980f2aac6bc4b0b9ed230327afc485146223d44958f5b19752d0e51888f5168536ee1518d5d181a36ea795ca3111ea0e6c2928f6714593b5e4148ed6982b385460a4eb185c6128c5be4f5193a236b269cca991a7137360a68a931e4d36ee5188a3d11ce0a8c2128d5d1e4636ea4dfc8a11e122f3c5fa859f06be2d545ad84f716ea37d47b6892f120e2f3c5fa8b63146a3b9c47b89bf0436121467b8d59113a222c20e8ecd18a22f544888f511b9926fe4838bcf17ea2d8c480859f06be2d545ad89bd1372384c5e58a351dce23dc5a8812d137e0dd43258be31e862a6c758889d1d8e22a45cc49bf8b3e0d7c5aa8b51125e241c5e78bf516c626f44dc8b5b09ee2e5c59f8a351dce23dc4df892f179e2fd470984f711ee3cac2cf835f125e241c5e78bf516c626f44dc88f715a23144312889d1a3630c46068f5f16513cae5f18a5f1eb22b4462849bf96ca2a7c7ae878d137e22745688c509d6330c44df8c331d62100a4dfcc3119ee30cc56387a116993d6651a88f7120e22747ac853719f13db65fa859f06be2d545ad84f716ea37d44978b97168e28d477388f7120e37cc2b28f6d1dce24045fa859f06be2d545ad84f716ea37d45cb8b471be624bc2b2890716c62f2c7b58b65137e26f44dd89b91c262cfc51a88e311ee3cac28f859f06be2d545ad84f7172e2d1c6f98ee715323c946218f5d16560fa435883130f1a296c5858c07113a01546188cf71a9e30cc5638e9118c9301e7638c0717313cae5f18a611e562b446284f6d9a0639b62428e6d1ab20152603c0ed180d3ca609686e5132d3c9654c8f25161e3c6a789ca951e253dae4978a35147a23dc49e856514ca3dac53288e30c4a3ca468d8c0c9ed7323433586cf1b3632166428f6999ee04527b3c3211a193d967778f209ec730347904f6185c6128c5d54f5f8b6a2a6c5e78c3314fa2d545a8812d0f4231ec0a082cf160a35246408a8916563c127aecb8317be2c940128d449eb72fb46864d3995ee002c4698b8317be2c940128d389eb317343128d1d185e2eaa5f6c48511ea255c5f64c3191ea003c51c8cf6930704b477b87d715d93b1e49780e31d8d2d0e2428a2c990b24bc6288c8d060619ac6658bf91b3526265c48de09e9f35646654af395e626dc5b18bf5179e3d3c5c48b19167e35cc50c88a11e1e26246fa8ee711ee3c3c51a8af317620f2c68149fd886e015c1c58a9f1db2147c58889a706262d1464789fd0a0d26264508ee717ee285c51a8ee711ee2fd45e7892f1bd632e45d88c191a0604b47ab83751d6e2cda7abc62f11ee3d5a5fbc62f146a23dc2b2892f19723d5e65f874318a13d3e57989b716c62fd45e78f08922b23c410d89149c0b25646644f3f952a3cfa5eeca9b17b93bce0118e3e9e7f16d45764ed1946223d42b28cb90d5632fa6c2ca9916493b9e4be8ee7179e2fd46c28e131da2167c1af8b551e7e284c59f88a116b613dc5ba8b971de62a7c54d8a9516ca2f8c594833f1c0a16ac6fa490b94b2242a742c95f12ba3a12702c3751c09242e3fc8bf29de73b442d58f3f1dce2f3c5fa859f06be2d545ad84f716ea22846c28e131da237d47798ee7179e2fd42cf835f16aa3cfc4508b5b09ee2dd46fa890b137e26ec6c28ed11e9e1f2428f8b1306262c3c5c18b0b11a61c347ab8af707d21ac431788ed125e167c1af8ad11d92312468186db173228d46038cb9131a0c2c79d4f57979e1f2428f8b1317061c344768f5717ee23b45e78bf50b3e0d7c5aa864b1e863bec6198f030f562d425fbc89d1ea13d5e476892f1216045c6818f5717ea2fdc4f589ed176e2e2c5b787c90a3e2c4c3078b0511da26f44dc859f06be22747818c3314fa26245638603190a282c5a14989946a33da7abcad118a13d3e79f8a131dce2f3c5fa859f06be2d544508b5b09ee2dd45cb8df516ca23b44978f3f1dce2f3c5fa859f06be2d545ad84f7136e284c59f890b137e26ec6c28bf71da23d3c7ab862f023630345948f4d1cfe04b44c489830016340c6188ecd1732301c482847d1a8a251c3258ee29eaf3d3c5e7890b11da24bc7ab8bcf11da24bc2cf835f025a3d3452c8f471d913d5e6818d271ea13bce5f183751bea23b44978b9714262cfc485859f06be3bcc5b287c90a3e2c4c5c1870d022e340c7ab8625113a34747818eef18662ca453e85b515d93d5e5688c509eab2ef46194f53958e32e2766c92f1d993d464978bf50b3e0d7c482864b1e853b264978ad108b23b227a6ca13167e2ca45958e7f17a6234c5438c271e093d3e2cf835f16aa3d3c476892f1a4e32346288f110cd604547088dab1492161c0d08f4c9e9f045c5a84f4d9a1a32ea693c625113a3d1c5248cf70c06349a7a3c6251a36227451e8d9b1b3a06ac6938949129a348c5268cf69e7f3b9c5e78bf5120e2d8a6c2c97d1142167c1af8b551b0a3cfc5ad899d1e8d3d2e5348f4998ca206464d4f4789ee) (q (ReplayFast.packedGroup 6 0x3c245e78dd30aca23b44978ec9127a296c5188a3d11c62b2c2e68625113a01546768cf91a9e326c7a48c651a3e030c0dc8da712a22fec367827b1a0d374e67b889d1d91358e6d38d6306513c965e58b3f172e3c945b24bd39af21222792cb29165608747924b7396aa2dcc5e98b55143224046e94b73942e2d6c27b890116e62e5c5a34f658b0e28425e9ccbb1be939b64a68a1097bb24ac48b894d12a236ac0d58bfa9b4724ac7a34d0b96322d6c5f14ef59dea342a63bc7bb18ed342e5b98b97168d374e5b98b4716b6374a683cacb1a0e342c6d18ad108b22b3c5cc4cbb9a0a2282579cbc11aca3b9e4e08b3a975b015c5d64f6b91ee28d45d84ef183fa390a78bc45f1e2e2f844f48ef0931b0b3462b4e2594ae389256ac97d15a92d8e35a8bb697eb298c6178da100462eaa49bc93711ea28d41ba8f5719712ce659c850695ab2b544f68bf5120e2d8a76dca571db52fd64508bf5179e2b544c4898d1ed637d45c48ee715e632ec5fa8bcf0c8e10dc5c4871115362f744698a23184e2bb46e48a3b150e3a647368f05022a303459a4cbb966e24b44fe8e99079632ec5bf4af397ea2f3c56a8989131a3dac6fa8b89120e307477388f5121227a45798b2114622f4c59b892d14c22c6459f8d7316663d946818dbb1d323a0c6e3845f1d1e2bc405d8c149d1f24b453588f5147a256429b8e8f198a039c4934dbb925a36ea5e9cbf5179e26247b58df517123b9c4c68af317a624ac79c4bd39b923a627b5c92f17ea2f3c5c489071dce23d44c68f6b086e2f4c59b8a6b146a0dd458c8f591cee32144df8a291d323bdc6814bd3931a2fd45e78f6b17122f4a7b5cbf5179e3dac4c64d5f95323a6258dca2319513a6658c8afa96432c8450b498d97ea2f3c7844c299cfe2a446144de3876e378a56acad5114138665068aec95ab2b5470c8bcf17ea26744838b6296a737245b249f59786222a5d3c147174e2a6c4fa4f6791ea173444e8f6719ed38265598d789c27342c2e64f6591c6285c5998a611ec93a3e7478d969c332b545c48b191c32384c496892b166e372457d4e139c26386451a89071dce23d45d883cb1a05371e0fd851f157e21d41fb8907183a371c50b8e1f170a382459a86e504fa295c76d8b529b8f07ec28f887507ee29844138cbf1cbe371c56d8c19166a0d1c6e6860f0626263468a4e139c323b9c5bc8ad517122c6459f8d73146a0fdc7098bf5120e30744ce8b8d1d32241c7738cbb0796340a74ccafb0a3e07ec6e48b371d3228d45fa88e31212298441383cb1eca2dfa74cca17086e3a6470d8e1f170a382458d89ab141a29f459a8ad91592183c1898b31161e306452b833f19c2003c3418e8315a20f2c5bf8aab1abe14642bc8db113dd357e6728c3d196a2dac5758d99054610946af8f1517de313a7b2cb4309e214941518f649b93051c6e44cbb946a23d42428f5b19753a0e51a88f503fa21646618cc11a3a3d846d04dbb94be28d449e88f5104e36ec6a68e831b2e331c04c85371d4e2eac3d44f399c262fd451a81471e720fdc4838c1d11ea0f2c5bf848517da3dbc6ac8b3513060d1c16d8a911cfe0c1c77181dd12462d9a4c1c07d10b2331a79cc4fd1ebe2dfa590cb211ae528ae5188cb89c332b54769892f1712384c4838ee711ea24f451a8b191ed610dc5e98b3706ea3d6476389bf1452340c6428afb1def147c77b4c8591ea24bc64686cf0cd628f452f8c851c313d6651a88f5113a3d646188cf714a6297c60c848515f629f46818a2b0f92147c79c8f2697a710dc58c8a35125e384c5fa8ee711ea2a6c5e28c39028e2bec4698a23184e39b408a889d181a3b1c59a8a2905b63c145438bd31306266c5bf89111a5d39b647a8c3119ee30642428a7d145631f27b5cb8916322cfc6b98a35127a24bc4838ee711ea28f47588a171ed62bec7368d03176a2cdc5308f59191a1fa43678e8b054610944938a2d01a233e2736c8f51cd934be10d88f5090a34bc30b859d1ab201547638bd50886255c6684eb19ae6159450b4ad595aa22827b6c95912d60de25f7cae11af126fe47a89be933704b4628821b16fd2636671898d0daa266c5f74f4d92ae33225bac92d1ddd3bce5ca8a631b4230bc7794e9191721fc46744ad595aa167c1af8b551c262e2477388f51d222dd41e58f4c96eb2d4451a8bb09e9b167c1af8b5515aa384c5c48ee711ea3a447a68ee716f2167c1af8b5516b613dc56a8b751bea3db47098b891d2204b47588a9f0a3e2c4c5c1870d177a3802758cb79179e23d408d862f0b3e0d7c4838b6314262cfc5cb8b65181a3b1c7008b29173229f47584f4d96a2121451a8cb89d632a542da82db13053d0e5948b3e9edb2b542cf835f16aa2d6c27b8b971d223b9c7098b891eda2d1c6f98e5507962d425f7cb050a3e1b1427e8d151dc233a440d86bd169935a62678ab119013db67098b891eda2f3a56acbf5179e3c2277ec77d1df926fe10d8c509def04b477b83131dfd39de49780e31ced3a4674888a09c972afc52f8e4a9d233a442cf835f16aa2d6c77389bf1e121a3c4838bcf17ea2d8c60e8ad51ad22fbc4f584f712022f2c59f8b19146a23d47a188591d622f3c5fa8b631e862de460e8ad51ad22fbc4f58b970c8e23d42cf835f15363d345be8b551ede0f2c5a84b7d96ca2c445878b8311a61c3461a8ad115d6) (ReplayFast.packedGroup 6 0x23aa64fc9b715aa2ea464f89c11acd327e2d58c1d136e2b5462a81fb193e363418989810c1e33a438e89ed13d62e2c6818b950a0a2cf45388b8300162a7c45089bb15b234cc18a8a13167e30441df8ad10d1e35947798c3515ee2bac5048c2116a2309427b8b551daa3364595813d15e229745b08e5d15e93bce60e8d0311422e2c7798c2116d2305a504c315017e1b5c3018c4f14122b246e34c559752089c6b34c9f83f6327c4d586c51ba62c3c0098c96993f30744f689eb136e2b545c58d03172a26047a08b47133a37cc53481fb13762b645d48d33062a141464f89b715aa2ea44e08d66993f2cf45388d670e3a2cb41898b8316620bfc14783bf193a1a3c5758c9f18b60e746e3cae71a2d340e4db8ad51a062842741c8a115b234cc0f089b7130214144ce84190b3635946f98a3114ca01f46324d0395aa26ec7418d0291f728c465c4e83929225344db8ad51e8222844dd8d3307a214146088ad10d1e0f2c27185ab1aca3a0c4a4894d168e228456c8d33017e26dc4c08c11133a23ec6e381030fa637cc72a8d6b18aa2d5450081f116c1371e4508d3307a2304458e8d6b11ea21641bc4e83984a23d442c83789a0726dc4508d330a0a30441e58d03136e228456c8d33017e1414608861d1aca16ac5688e830c06315a741cb51184a255c19088a111ea34cc1e884e3140212cc42c83789a072e046818a790d1e16ac75f8d6511f63092681c8a115b234cc05f8c1117022c745a88ad118ad23ae51e811b1b3a36ac5258a45035636dc4758cc89a0f1ac46ca4f41936e2e5c27b8ad50a0a2284568868f079616ac6b28c21182e28445b4c8f51a6612141e8895710b20de2713c3211472105c53c8ba09c8726dc7214e05925a29ac699887513da27ac5918d9915ea039c7028af09cbb165c62d4e438746359a4ddc9b715aa14144dd868f1ac926ee4db8ad513762842725c4f71a6621d45a08a1315d639945f181fd1c9526ee2d589bb1c8630446b58b1d11f60f2c61248fb914228e40c48a791a66092c2508293174126ee72189b715aa34cc1e8850515a21a3c1e585ab1aca26ec4e08b3d12ae3b540b688a111ea21641bc49bb95aa26dc6b38ba89dab255c69983d118222d4458e88d51bcd301e6708c069b1b2a7c6c64e5b9472003c72d4eef9a6627b44f587ed19b238fa554ce5516a1396e53987731cb52f7e5508bde9817302c4e88c6a9a3f39546f94935926a101c6ce4e438b562b544db85051c8630741e58d1f128e2aa43078141136e2e2c6998981182227b44f5899d1dde228476a8c1d11423bbc1e58d1f128e2aa43078141171634cc4f689eb13762e5454e8df715ae397447d4ed59842309427b88f506422e5c5a38ed5172a2a7472e8df3146232e2721c68f1ac9397653e864718e92b5e301811b1256161c6ce8a4b149231e66db892519713b566998a1314e23afc570827f1ba62d92554c9bd137233845828aa9169926ee60e8a71136e2b545d48d67171634cc18a8a13167e30444f689eb137a26ec36b856b1daa305c6b584f716aa228445686031b6e25545788af50fda321c5048a5314ba165c5948b2b18f22d8276ac16d1d7d3bbe60e8d1f07962e2c69989ed13d63bbc6108c1702da3b5460e89b715aa2e2c7778c17079630845d48d671a6626044f689eb137a26e44ce8ab115ae2bac7208e23168e0e8c4508e551be629f45518e5d19012b5e60e8ab1171634cc43a89bd13722b5c7118a1f1c8629f47138c8108062d3c3238c7495af307455889b707962b545c58eef1842305c68f895702da2ea46b38a13137a26e445088ad15ae23d47218ead14fa2a8c3238b6516d2320276acb9514e23b02777cd3310ea26dc4c08a13167e2d044f689eb137a26e44ce84f717c63bcc5cb8e41125a287c5a381fd1be636846cf8eef14fa2a8c76a8ac31e822ca268fc9b714222b52729cb5b18420fec5004ef396822f8c0fe8ef291f7300c4db8981133a2d2c6f98d3314262d945cb84f711f6228277ccd950d623272787c46b154631aa721cd33136e26044ce8df3168e388c0fe8e4295af34cc43a8b41143e2f8c47dcc211caa305a50fc12f1cc53d4e7a98d7c9de734cc43a89ed13d63bca6e9c1fb0a3e2cb2779c92d1de533166be878c970f28644db8981133a391a699cc1d13da27ac5db8b8a97af24ac13f890a96df183463549c39432342c59f8d7297ff2ebc5b6850496732a6459c8d949e372f2c6b98a191e3637245ff4c1d983a270c56a8b6f175127163638b47138a300c5eb4c1d920e307278dc8e711412e4e5b6898193022e4c56a4f25914224047928b7316aa2f2c59f8d0b16aa37d478f8b5516b613dc5e58b3f11da28c456a8ba916322e5c5948b2b17122d94548821d1e362f3c5a88b0f184e34cc5c38dcf1c6a26146168c8915122a1c4e88cc50aca306c47688e3125e2ea45638603061630cc6e98f1118a218d438c8333143e23ec6b38af315ae3c3c7298ef8998b32e47878d669e3f296c5e58b3f11da28c451e892f16322e245a8893d0aca306c63288290d663c7c67b8cbd145a22741948cc5191a369436789711a453c7e5188a5b0aca306c63288291e92326c49e88ed125e3c7c312889d00aa347c67c4d8792e2361a6e9c62f1e1e284278fc8ed14623c7a792c8a112022dcc5aa8bcb167e342c5aa8b5b09ee37d44768a311e4a))) (q (ReplayFast.packedGroup 6 0x2d6c6998c7514fa37ac58e4a1395a2371a5a5c64b1ac9305636d8a00980726dc56a8a11180630545a58b87114226ec6fa88ed136e284c5b28b9709ee2d6c56a8d330c5e14147a08c0315aa30545a58b87114226ec6fa8a1316ca2e5c27b8117182e255c19088a111da34cc1e889b70a0a2b44437837910b235927a0cc211d9a327c500862b1ac9305660e8b8b13da27ac60a8f41136e2b5469988a11dde3bcc5084c15972a24ac60a8ad49a3f084c6ca4f6594e209fc1908db69de725344a88ef29ddf3bbc7b289b715aa347c5084f65938a2bac4dd89b715aa34cc43a89810a0a267416287091aca23cc47d8d711be637d45a389331c46297c0fe8da09a3f26ec699811b1a3e30747778ae9136e2b545c585051eca1c246b28e4b16b6308458188f515462b546998cb91cda28e47028b1d08062d3c0968bbc9a3f2b5c68f8b87168e2e5c27b8c211ca2292c48d811b1972293c5248db7123a367248dc91b1b39242e495890a9ca334cc75f8b029a3f34cc6fa8d1f11da3942581c117182d3bbe4dd89b715aa34cc2828eef1bea24cc4768b031c8629345708ac7129a2cf45578f0f13ba2f4a526ccb9149a292450889491d75390e5818aa31dde390c4dd8df511da24cc56a8d330236284c59f8c11137a26e468f8dab1492296452f8abd19722b1c7478b4d15462b545d48a13167e04b46b489b7130226f44dc89c69ad32c745ad8d0b09ee2ca42da8d69000e34645a78c7b150e084c6164d69936e37a46b34b4d98422d4427b8b1d16522d3453e85b508062d3c63e4e05937a26e451d8a3919022c72736cd33136e14145588aaf163a2cf451c818919712c0e7778b03137637d44768ad51a6626dc5328a2b1cda347a581ce43137637d44768ad51a6626dc4c089bd137226746f98b47172e13dc5ad8c21160626dc4768d331422253451a8cb89607347c5298a4919722b1c7478b1d138f2ac45a680e91a9631ac60585e7138d340e5e98c6a9c8726ec6fa88ed15aa34cc4db8f651a3e292465c860314213bbe56a8b87168e2e5c27b8eef138a2e1c5a3899d1c862e5c27b892b1a05390e7218d709ddf3bbc6104e43983a26dc5cb84f716b62a8c48b8ad517162ea428289ed13d6390c08b8c1711ea2b444378d6516062abc4ee8f0f0c1a001c5978b9f193a1ac46ca8e2314be39047024b0391ea2a8c5d48d3307a226dc28289bd13722cf419089571ace0de420b8b1d156229f46058b031ad1340e53289b715aa34cc08d8d9d1422253447d88f5022e305a6f4c6c90a4e2f9a7a0cc1d171627b44f58f41172a37a468189c514922b544ce8a651d062d1c5cb84f71dd235c42cd8c211dde2282774c9b716b626ec56a8d331bea22844768cb91d1e2c742678c210c062842741c9bb15aa34cc4db8981182226745c38e831be637d408188a111da32e45c08a109a0730746018de9149227b44f58b8b1e822e545098b6516962e5c27b8b87114226ec6fa88ed136e2d6c56a8d33130214144ce8cb91a0637cc77488a115aa34cc4db85051c720c2c5b48c2108323592774cb1d099e18746108d651caa2da2681c8a1136e2d6c56a8d330a0a0a5c0818d65163a37ac5b44eef9a6626dc56b8a109d1f26dc0c48a109bd337a47478d33023624ac6ce4e8f983a300c6f489ed13d626dc56a8b8b1e822e5456c89bb1a6602fc2828a1316ca2d2c5cb8b8709ee37d45ad88a11d1e39746b287e11dde30842678d029a3f34cc08d8df512663672777c48518ad37a660189bb1bd230744f689eb136e2b545c58f41172a14147778d65083226ec7b28c2109ee2e5c5a38b871a3e37d26f4cb4b170e347c6fa4eef983a300c4e289ed13d626dc56a8b8b1e822e544dd8d3303c226747778d1f183a300c4f689eb136e2b545c58f41172a34cc5a38b4b172e13dc5ad8a11129a161c61084cf163a22844768de89ddf37d45c38b4716962e5c27b8b5b16aa22847b28c21099e166c2e18b1d1ae22d8451c807d1e91347e60e88a113da27ac4db8ad517163d045ca8d331302284c4ce8d1f114223b469989b7126628444a689491972293475d4d1f96ca2e5c27b8b5b1d1e37ac58e84cf0206347c6104f419142300c56c89bb15aa34cc12589b7130214144ce8f41172e13dc5ad8eef1492299c5348b4b1be62e1c6fa88ed1dd235945b48e5b163a1e845d88c209ddf300c4db8ad91e822e5c27b8ad51dde30744db8ad915aa2e2c76a8a109ddf2d2c7478eef14e22842777cc1d13762e1c6fa88ed136e2d6c5aa8ad915aa2e2c69983150496260428289ed13d6267472e8d651cb633647778b1d15e2321c62d8af5142225342cb8a2b16c204f46f94f3993da27ac3f688b51c7d30565338d33023626dc6ce827f14213a3e4dd8b871bea2b6456a8d3303c226dc4c08505133a2da46b28ee91be628c42b28c649dd323b45ad8d330dca07246108ee916392da660b8b87137637d45ad8c9f18422da43258dc7925e23b4699862f18a12da641f84591401327e49788ed1a6618bc38c864b18a139765ad8d331cba34cc4db8981133a39546f58df303922c7272ecc2106ae340e71c8b1c9e8330744db8ad51716284c5b28ed5142126ee60e89b715aa2e2c50989ed13d626ec56c8f411142340c5ca8e5d0796327a72ecb6514223b565338d33062a27b44f58a7104fe321c62e897315ea2bc44b48ef39256) (q (ReplayFast.packedGroup 6 0x37d271ecc4b1242359471d8e3d1496292466d8925198d312e5c683a316d924864bf811b171a2e4c60e8e3106be2d545ad84f7172e24844bf8ad502362e345c98c1d1c620d7c5aa8b5b09ee2e5c60c892913ba2cf451f8b6d19be2fe402a811515a21a3c6fa88ef17f61b3c625492192422db27a1cf431ae524861308b09096a217c64e828f0f362cc45128be7052e285c6b98b2516c9337e5848b471aea311650c8b1f1c8e35cc6228b65170638a25fac92d023630743d48bab17162fe4377845f1a5604545358f1717c238945318a6f17ea36fc486891119fa248466f4b0995462a84608ca1716ca35ca48fcad502362e3460e87a917563064413891f14ea2d2c59e491f823630743d48bab145e29845fc86ef022a1ea45358b751cc636fc4b58cfd123e331a763ca3d146233f270ace15114137661028aad15460a5c6054b4b971a27045b64e1595aa25fc08d8b8d17262fe402a8c1d171638547188c1906be2d545a58d6510de2d444c48dd89c6730647198b6c9bb32d545bf862b0dee1a3c5cc8dd91ad92d2e52f893103fa38f26b3c9e917222e2a6ecc8f11be9385608a8a3511e633dc695860319a125764ae8cd9171a38c271fc9c512bf25744af8e3e9a770efc4568d3a926724cc13f8a671b392ea65d48e151406376471849418d0628dc5d04c1f95aa270459e8c1f143630624dac3bf19d6277c09c8c9c91fb30345944d47915a09f46a34f2394963c8a64ac8ed192937463238dd09bc725746f14c29842630a26a8c7190e863542602c1fb18093b06538816d1d813b6e4968eda930723dc51789829d6b2a7c75a49a5948226926e2c8fd1b8936fe47e8dbe9b7326646dc4993932626d2569c94115a52db65d48b6d1acd30665b685049adf35bc60c4dcb91da372a482c92f120939c64968e709d7724ac75d4f0f955e3c3a6a6ca311a993c1654a8f04944f0fdc5134ead8c063ab249dc93b169526ee28089ba91e323c47634e7791e239da6f7c9591bdd37fe4988dfe9c4b24b47124a2b91da28aa73ec6531cf9380e4988e029bf325f46fc4acd896a2f9a622c261052e2a8c20889e90e1a16ec26e8c4518fe2b3453e8efb130a31f2699c64b197d3ae675c8c7a9c8f391c50c4ee7975e3b9c60f4a11975e141457c8b6c933b24045cb8b6517952ea65d48ad592fe2b524c0c4a51b1926de5318153164532de3c28593196d38d65498e34980708dc6754e2d932a38b25f2c147132a15ec78c4bff94c636626c6c8851b193d3651f8f4c9c93366404c8bf292b72eec35a865312b53d964ab8f64938b27147248bfe9c6327145ff4b5f938a167c5af8e311ac9307e4e28c1e983b2f9460e4ca5938a3292658c9c5196132d64e28cb4996727146594ceb938a33aa653c9c5194d26864e289a0975f27145d74b8b971630726e3ca5f126236724cfc139176d2d0660e8e6517152e1e13f8b3c938b25fc4e24eb391aa3aca4ddc8ed14c22e924e2c9c509ee2e5c5a389bb170e37d45a0899f17c60dd44508ad11b8d267e4dd89c509ee2e5c5a38b871bea267c45088ed18062a044db8981133a2a645088d33138a13dc5cb8b47170e26ec6fa89b715aa1414608864b0dee3592699cd330a3e37cc77f8b83161e002c58484451cd530464e284f7172e2d1c5c388a1137637d45688dc69a6726ec4e284f7172e2d1c5c38df50aca22844768d33145628c451e862f182224bc64686cf127a3d5c65f8cc9184a25444b88c9f16960c2c7964a11822e26dc4c08c031532267c4e284f7172e2d1c5c38f5d001626ec6fa88a111da2a046218b0f1cd611145844a138aaa35e24e2c8a11a66271447a8a13136e2b544e288a106422842509ca3519712dbe5c18b6e938b30744e289b7142630844dd8b131142300c28f8df5170e2d1c56a8b8b1a6607844f689eb133a31546b889b7182e2b542828f41183a26dc56a8c0318aa284c61088a10a3e2e2c4f689eb1e723074598828f136e305c4f08ad5180631544dd8b131bea2e2c5d48ae91de20efc6b34ef1970e2d1c6998ef119393ce65ca8f390ad62b445d489b714120efc6b34a0986262ea469989b7142228246b34f418dee35926b8cb251dfe37ec5298a991ae22e547118a3106f6209c6324ef19cca3bc47114ea395422abc7514a13822e305a589cad5136e14145898d650c9630744db8ad514262d1c2828b131aca3d045758b8b1a660c545238e231cca31d44db8ad50a0a2c4c6b2892f1a6618bc47887e118a131d660b8c7514262d1c5238e23136e2b546018505162635944978f4115d6390472e88d31cfd31d650e8a5d022e30842b58a1114e21b5c6434a47925e3d045758d3310ea18bc5358da11b3e291c63a87e9124a2b446254e419a6621d45298a991c4611046d04f41983a34cc43a8ad5136e14145898d6514262d1c7a08e23088224bc4f58b8b13da39046d08a471b3e29ac31780df15ea2bc46f88c1718ea1fa408b82d3124a394c6254f4198062a6472e88d31cd52d2e47682d718a139764db8ad5180631545878b2498eb34cc0738cc911da2282589c8a111da2d6c699862f10de18ac6108ecd1401284e4db8ad50a0a284c589864b0dee3592589c8a115a2371a509c8a11426300c28f89b7182e2b5445089810a0a26742b28df30f922c4c5c1870d18ea39745a54c75980626dc4c0899d0aca37cc54f87c91142) (ReplayFast.packedGroup 6 0x2e4c51a88f31ae62b847248e3d06be30645c58ef11ba625fc5c48b03171a2e4c6b98e49125a228470383751dda39bc5ba8a61166a387c50b4dd39da6374c0fd8b830e1a138c2d58beb17321a3c6b28e3b03fa0fec71b8a17086e2a7c79a8e9705263cea778c97f171a2e4c6b98a19125a38f41af8b551ada3bc41c58dd303f626545878013192d3bc66fa8ef11c0d2d8e5b18b8a943f1b5c65e4e37905238dc50f4e4992fe392478f8f4f1cda38f41af8b551ad62d4472888a111e624b41ba8a0911de22745688c509ca316ac6fa4f4f97123d3c74c4f1f92fe24b45c68e3d06be2d545ad84f7172e2e4c78f8a191ae6371c5b24f1f92fe392478f892d11422e3471e835f16aa2d6c27b8b97172639445c48b511b8e2d9457d8d7311e638745298a6114ae285c5948dd11bea0dd450488ef113a32343f48ef11b3d38764508b8d172635cc70e8e6f1bea26545138ad5125a2e3460c8b8b19fe25fc4508a3511e60e2c71e835f16aa2d6c27b89950c8e325c3038013177e288c79f8ef1165238941518f05145933fe6fa83751412368471d8f17052e359270eca17166638743778d4f19fe25ba728c92d123e3a6452f8d9c9c0b25fc71e835f16aa2d6c27b8b97167e2d9458c8f0316a22e22736c97f171a38f41af8b5516b613dc5cb8b93143226246b98b511e062d926e8c2db05a210dc4ca86471ba238b255bc995144d38764968ef11b4139be45088f3125a0dd450488ef1b2e22747374f058c0632f279fc2d11e7e2a1c7824dc7923e371a6e8cdd10c0e2a1c70e4f1f92fe24b448f8e3d06be2d546b58b891d32371e52f8d9c9c9339246e34f29886e3ca26e3c97f123e38f41af8b551b8e2bec58c8b89022e35aa74dc8a111e63a6a724c97f1c7a0d7c5aa8f4f15f62c645c481171ad53a6e3128d1d1d353d3e4508a3511e6297c496891f14d628f46cd8cbd035625244a68f4e960725fc5c68e3d06be2d545ad84f717263c246fc8d6b167e342c4968b0312fe39244bc897b171a32945c18df9167e228471e835f16aa2d6c27b8b97168e2e4c28f8dd31c6a2cb477f8e15165210fc6f988ed156e3c7a581c99d16063c0c08b8b509e07161c65e4e4992fe24b44bc897b171a32945c18e3d06be2d545c98f0916b613dc5cb8b4711422e2c22f8ae11c921bbc6a78b03133a147c4c98f031dfe2f845a88df306f628c44138e0a9c9325fc496891f1c7a0d7c5aa8b8d17263c246b58ef116b613dc724897f171a38f41af8b5516b613dc6fc8b3f17263c246b5897912f632947788e2516520b6c5c18b97168e2a4c77f8b111be638542808e629c93267452f8e489607247c52f8d9c9c9702043f68a71190d3bbe532892b1b392c565328b151b39394e4f0899f179937c65708b8b08be27844cf8bcd153a2f8472ec27f1979390669e800a98eb2e2c2b68509176d284e4f28aaf1425264e5c687f116d934f64cf89e1171a2cbc64e83bf16d92f3611b8e2b179a327258bce29162e32726a1cd431a7a070429e89929b4b38f41af8b8b08be29c453c8be1020630ca788c9e5141635da781cb8d02ae2db267ac22716d923be51a837511de2e2c67a8f031e2233e474d896b1c763692523cb6d1d1b12d45db4e9b913a17344968a6b183a36846cf8e9b1d1928261518bf1084a3c444504ef195aa2e3460c8b8b1c761bdc6b24f399716117c5708c4b17c2321c5388cbc96c7194c5b1499f9716020c4cf4f41923e371a6b8c437174d31563678d511991391651a81fd1c8927ae4bf89091e362cdc1e58b509dcf27b47734e339c662b524f6cad5143638ca65ecad5171a2d2c60c8b3c9c7b2e3460e8e3096bb25fc483899d1c622d7427b4b1392fe342a6f2cde515a938566fa897d1c8d248659d8a1b175d2d265a48e4692cb25945db8b8a923f2b544bf811b08be2e345c5891f17f21bbc4db8be11242312c4b28bb713be30643d48c1d1ec235945758aad01be24b45c98e151a362c4c4bf8ad50236117c5c68b8b123e2fe437789b717c224846258c190f5230747b08d6515d625945db8aad172638c41af8b5516b613dc5cb8b471aea3854413890f06ea2c245b78e3d163e1a3c6fa4b13985e3a2c5298a49162623bc6618adb1cf636bc2648489193a31b44eb8d451afa22845638cbc962725fc08d8c4b171a3074718835f16aa2d6c27b8b97168e2e4c5b78f2d1c7a23cc4504f2d968e35d458f868f1be9248608d845f1716247c5fc86ef136e2f8406f892d164638946cf8a5314c2312c4bf8ad502362e345c5891f12ca2edc60c81fd1aca08141ba890f12062ab45c98c1d1c620d7c5aa8b5b09ee2e5c5a38d751c2a2dbc71e8b1f166637d459f8b6516522dc459283f7029a183c5c18b010c1a26ac635857916d538f64bf811b171a3074718835f16aa045414b8c6b000e2d3c450843718023ca463e8ed316a229f45e78bf59e0630ca5b7c99d1c8e37cc6fa829716de3ad248fc11b183a38545c587a914d62e445d5891f125a2fd471e8ad50236312c5c68c19122202a44908d64993f2e5c59f8b6516523ad40728b831eaf18345f34c459ae628646fa4e3d95aa2fd4496891f02362e3460e87a917562e2c5c88e1518322fe46ae8a6b1c7a25fc56a811b171a2e4c70a891f183a38c41af8b5516b613dc5cb8bf516122e2c5c88b471aea30640fe83751aca2db41d1868f188a))))) (q (q (q (ReplayFast.packedGroup 6 0x384a72ccb8d172635cc50c88a111e6396456a8e3d06be2d546b58bcf160630e44698a2300160c1c5e88add028e0e2c5c68c191716381c5c889751a7a359479482a7124603e45a88df518462e640f88ecd04e21b6c7094e599c7a0d7c5aa8d6b179e2c0c61c88d314462f4456e84371cb222845c68b93146a23cc6b98a19160630e44698a2317a22b7471e835f085204b45de8df5178e30cc3258ad9052630ec62f4e5996a239644508b8d172623cc6b98a1916062f4456e82df1a9e191c56787191be9396661182891cb23cd45678ad909423cf463e4f35960630e44698a231c7a3cd46a7c8a1171a2e4c4798d7314322c0c5e88add1c7a0d7c5f28d711bea29f4497864b18660a4c6844acf971a2e4c6b98a190c8e37d4497864b18a234a46334e139c262b3a69ecb031716117c3f68be1189634f2703cad516062e3460c8b8b08be27a42088af11aca22d47038be099cf25fc5c68e3d06be2d545ad84f7172626744bf8e3d06be2d546738b891ad62c0c5c68b9316b613dc5cb8b471532147c6a78b8316223bfc6f9897f171a2c0c5628e3d06be2d545ad84f7172e2d1c5c98e471e49353e581899f001639ac5814e079896394a673cb19167e37e26dccdb919cd3bc67818dc69c93149c5b64e6f971a19cc5b64bdd92fe38f41af8b5516b613dc5cb8b651c0a371a522c8a111da24ac312889d1e8e346c67b8a4517b92c0e4bf8ad5114228f45c68b931c7a0d7c5aa8b5b18322e2c22f8b03071639bc4bf8e49125a38f41af8b551de2045c6b58e0707963b4a737cb371a162f8c4e18bcf1ad624f451a8e6f166a0b4416d83471a9e37d44718a951d3622841a382db146a23cc1c58b4b15aa24bc4508b8d18322cf44d8860319ee045444e8e1715f63c0c6d5866b18921c6437b8d649d372d4474d812d15f62d2c5b68b3d04fa3b846518f130fae35245208c891d721b246d28be11266299c6ae8cce91c72b547378b8d166a353c6fa834705a222844848b93167e28d44798e3d06be2d546b58bcf0716238c60c8b8b08be2c847588cbb15f63a6c5a88c1b1e4238d456a8a93114228d44798e3d06be2e3460c860f06262efc7758a891ba62b1c0368cf71ab230cc44e8cc71d9a0a4c5cc862b1ac9374e4f282e71af138d61738e349e432cf43018cf70c6a3c845348dd29c2f1f2470b4e9b95260b6c5c6843f1e4e0c4c7708b6c9a9f38f41af8b551ad62e345c98dd11642353c56a88a1171a28d44798c1916962cf43018cf7022a3a6c4ca8a9318093a6e57d8f031ddd353e2148b509ba32a546e84e6f914228d44798e3d06be2d546b5811716a239bc6a784371c7a0d7c5aa8b511ad62f3c1c5851f0f923bfc1898d151dda37d45a589b09a9f2bec5858603197939be56a88a1171a2e4c59f8a3511e630645908b4b167a180c67b8b0b0cda2bec71b85ab1be926c656a88a11c7a0d7c5c68c1916da2cf404d8603173233dc44e8ecc9ddb265476c4e3794b622845c68b93146a2e2c22f8eb118ca0dec6e9cdd317c13b5e450807d1dad33f621f8b2c9e3b25fc71e835f16aa2d6c27b8b8d1726298452b8f439e86285a704c9e70aaa3822778cad5171a30645c58e3b10de3592724c97f1606392453588a1147a38f41af8b551716117c7788f1d17c23c5c5318cfd1c6e3bb458789b1160639247788f1d19fa2e2c7378ef108be2e2c78e8be11e2e298c53588a1147a26dc08784250dde355c51a899714e232f2737cb9100ae39ba4d8cd6b13622e2458c8b3f146a353c6b389b7021e10943778d57132e29c465e4d4f88be2e2c5f08a631e2e24b45db8d4f13fa2ccc6d04eed960639247788f1d19fa2e2c78b8eed17163c7478b8ef1160639247378a81125a2e2c02b84631d362edc5528cad161e2c945c6822716d933f622f8b8b17c2298c78b8a6b114228f45498a9f19fa043c21286ef1a9e355c6b38a35132e29c465e4cfd92fe117c5c58be114c63c5c4968e3d06be2d545ad84f71c4a36845948b3f1665353e22f8b8b17c22bc45378a631e2e29ac4508a3d021e0a8c21286ef1a9e35546ab8cbd146a321c6398955189a33f42bf8ddf0c0606246df855f122202a464d8c90932f33f463988551b7d39be7248b8b1c6e2e0c17f870d16620c4c28f838b1cde1f2421b89971c3634546478a0d14fa1b446348411005e03845db89e71b6139be5a28bbf08be2e345c58be114c63c5c724851f125a29ac1c588a1147a307465e8b6d14e239bc08782a3084a1bbc6ab88f3146a31cc67e8dbf10aa2e445d5816512aa141c48c89269cdf25fc22f8b8b17c2298c78b892d1c7a0d7c5aa8b5b09ee38944db8da117222ccc59f8b29068e39ba71bcb8d164a089c5b64e6f90823222776c97f125a38f41af8b551ad6381c6028ed29e3b2c0c6e98e48996f32dc5f38c3f18da10445068ab115da326274dc97f135638f41af8b551716015c5db8c0513ce35ac7038ed29ba7264c5508b2506262d1428f838b1716374c4d489df175a2eda6e9cb6313262a845928b31051e2e3464e83bf16d93bc64bf8b031c9238f41af8b55171a2e2c22f8ae11de22cfc58c8b891ad62d444f08a1f17c237ec598828f16c632741df8b6c9de32b5471e835f16aa2e3460c8b931ae63bc46b58b511ba622844798a19125a2e2c71d81fd1d3616ac78e8df49ba71bdc6b24ef192fe2b544508b03171a) (q (ReplayFast.packedGroup 6 0x24f44798ed700fa35345188cc7052630740548cd51a562cd473f88d3184e0b6c5488a65028e24ac51e8c29185a290468d8b8d1716117c0408be10d922db268dcc650fde19b468d8f231a4934ae5328a31125628f46068b0b04da04546ae8d2b19da14946d38c9b18ca254c4a881b907523b1c665855f04f6311a76fcb03028e306c36288a1171a38f41af8b550c8e10dc61c8be51ae22f1c78c830717d629f456c88f918660a4c76f8d6d1dc22db260dc97f16b22c0c5c68b8b08be306c72384371e8e299c52c8be11be225fc581845f17162d647a38a6717c2296460d8e47086e051c54d8e3d06be2d545ad84f71cb22cfc7398b289be32e2459a82db18521b245b64f4792fe306c5818e47187238f41af8b55171a2e4c7a389891ad637c40058d671a7a28646b98307086e0e2c7088d5d0f5a38f41af8b551ad62c0c5c5845f1c8239bc6258f3916a215ac5f04e1196b224ac55f8b8d1b3a38145b6812d1dc13d1e5ac892b114237d44768f471c2137c64bf845f171a2e2c5788bb718362c0c7238bd115ba2a6c5ac892b1c7a0d7c5aa8b93131235ac0548df11c0e36745fc86c11ca639bc6258ad116a22f842b58c609c8f25fc5c68e3d06be2d545ad84f7172e2d1c5c98e4718362d644508df51cce2cfc5fd8ad5114223b45ac8b8d1832368c5248a4497f738444bf8b0316b238f41af8b5516b613dc5c5845f14ce29645f08b2b165216d47394e6795aa22844768b59171a2e4c60c8bcb0c96399c6d18a4914893846476892b147a24f451a864b191a314470886cf19ee2fec67c4a459696291459e4c1b92fe2d6471e835f171a2e4c5b9897f16b224ac4508a3d171a2e4c71e835f16aa2d6c27b8b97168e35d460d897f114228c4581814712122d6471e835f16aa2e2c22f88f31a0a01f47698d4d1ad6331c56d80a915e2279c63a8ad511422d64518892b171a30640408b1516962e1a63acbe1153a31d473d8e609837285c58f893d11e628d46b98df5167e192c60d811517f233e467b8055191a31443678bfb9aa22fea60dc97f1606051c5ac8e3d06be2d545ad84f71716117c6068b29068e39cc5f08933197939ce16d8b0315222e3463a8d9511a6309c64486c916d92d664bf8ad5160622845c68e3d06be2d545ad84f7172e30645c58b9308be2d645298a9b15322a745b28be11ae6286450b8a351ce637d47588c1b12fe39cc71e835f16aa2c0c5ac8a9915f62c645c48d6b179e2a6c67381471d3e364c2ff8975060d306e6b280811836319274fce9f171539ce4bf8b0316b238f41af8b5515322bec58c8b890b5635aa5accad5171a30645ac8d651ce601f44bf8ad51ce62e3460c8b591aca384c6738b03172638f41af8b5516b613dc5cb8b471aea285c58f864b1ae62d4c6fa4e7395aa25fc739800b17062e3460c8b591aca384c6738b031142239c5c98e3d06be2d545ad84f7172e2d1c6ba8b8b08be34446e48b25188628144c98be11e3625fc4508e3d06be2d54518808114d2319429288f3183628b47698b510c0632f278dcb2116e22e244798a35125e2d4438c8c51113a33dc3018cbc9a232b544bf8e73060e34444698a25184e002c58385ff1e362e3460c8b591aca384c5818ce7028e38f41af8b5516b613dc5cb8b9316ca2bec6b98a19142e3d246c8897f130e26145c68b1917122f3c4508a35160638f41af8b8b08be306c783897f1c7a0d7c5aa8b5b09ee2e345c5845f14d2296c5f08b2919121b245b64f0798ca2b6404080d717c230cc63a8ab118162db26c8c5ab1be93d2656a8b8d114228d44798be9183235947168df518363d244568b6c9e932b544bf892f171a2c645c48bcf183235945818147071638f41af8b5516b613dc5c5845f1e9229a452d8be1165231d41a38c29195609cc0728add18462edc6c888b113ce3c1c73d8b5115b634227a4cbcf06be2d546328f49193620a46118ab916a21b546514c1b925e28d4479893d147a1fbc292866d17e228b467c8c51191a35443678d229ce72c0c673814715ed3c6e56a897f171a30645ac8d651c262c0c6738147121238f41af8b55172635ac5c48b1916423a6459f8f1b1ce62e0c005899f1b2939ce4508e3d06be2d5403e8a3116062e2c22f8b251886264c6b68be11052306c7394b5992fe384c5818ce7028e0e2c48488a11c7a0d7c5aa8b8d17262d6400585ff11a60c1c5c18d3712462ed45818ce7028e2d640058d4117062e7c18385ff1c260e2c71e835f16aa2e345c58bcf1ad60a9c4ba851f164a363c62189851cf210445db89e707c2112c6d88ab3156a2db455389cf1a86269c59c4bb597122c645908e99176a2cfc28f8b251b1e3c6c4c989851d6239e42088f5118522cd45de8b8d17262c0c4848f1b1d6222845188e3d1e96308c6e58b7f0a4a38da5decd6d183638da4bac97f1c7a2c0c67381470716248c61188a1171a0d7c5aa8b5b09ee2e5c5c98b6515f635cc50c8a1711e628d46fa8eb11e96323c1a38b2914b63d242928bf112093d2e4508b031716117c2088bb713ce0f842258e7b1b962f842928f4a9c2725fc56a8b0319ce051c1c588a1171a38f41af8b5516b613dc5cb8c1917162e4c5e28bd118722d9457d88d3060e35cc58c8a23143223cc5c48d6b1cb235942088b91179e2b741af8b551e520a9c49180f916a237d46118b9903e23b3413886db0212) (ReplayFast.packedGroup 6 0x209c1ba8911121a2a046cc8b231586359c5c88af11d6a2a044868911120624b45358b8b1dbe117c58d8be114de3a4c6e18d31147e32f275acdf91c2a37cc75a89031dbe29bc7498dc31a6228fc65e4eb597c2098414b8eb51c7a0d7c5aa8b5b09ee2afc4c98c9e9d6b267448b8eb514ea32f275ace931b8634c258dc411121a24441ba8e3d06be2d545ad84f716362cfc58c8b2917123ad454b8993179e03941308edf12b238f41af8b55188a31b45f38a55156210645938c3311422d440b888151bdd2c6e5c68b931ae62ccc50c82971bea10dc58d4eb584c210441ba8827158a2e345c98e3d06be2d545ad84f7172e2d1c6ba80e51d6a2cfc5b28b1917122f7471e835f16aa0a5c7788b511c923ca47968be697bb2f7458f8b51017637d275acb8d172635cc5998a19052e1bfc6fa8b1b87ee2c6c6004a81921a24441ba8827120238f41af8b5516b613dc5c68b8b17263b7c22f8a4b14a6298c52f8be11502117c5c58a6317c2297c5298375104e2dba540cbb715e225645938171102a2a046b98bcb1666286420882971bea0fdc60089fd086e1f5c57d8c8f113e2ca2540c261171a38f41af8b5516b613dc5cb8b4717262cfc5b28b191652264c5c480e5150218345c18c451c2a3ad46f94a81979e38f41af8b551dbe31b45f38ab1083230cc4508def16a1311644f80071a3205346224def8616378a622c34719113cb65a7800696df08145568b8d1c7a0d7c5aa8b5b09ee2e5c5a38b9318962dbc796829718d6001c5a78b8518022d946224d9f925a2e2c76f845f1b42367c6f780df1ace2bc274acedf183a21640fe8e949deb181c0098bbf14463cfa52ecaa11c513cde54e8e2a99c7338c5828f36989b3b7c242845f17162ff46b38af114de256450f8c4d19792ff64b289df17fa32f2756cbe316412ff64b28a1f1dbe2e3471e835f16aa2d6c27b8b9718322e2c5c9895711422ff447a8ead15b215ac1bd83eb003e35947448a5d171a30642b58d65003e0fac1bd8ad91c7a0d7c5aa8b5b09ee2e5c5c98ef5150224bc7964a5d94ba2d946b78d73125e28643478df4992323fc607cb31051e3dba52ecb8d1c7a0d7c5aa8b5b09ee2e5c5c98a6714ba2d9457d8d7316322ca450b8b89181e2f3a5fecd67143e2ff476f8a1f0c5a324465e4bfd97fa25cc5388cbc97fb3b7c450848511ea287c65e895717f93dbe11383bf193932464ab8c909abb2a644ef82e7164a2e0c598800b051e365462ec6b1193925ce643897318b935be77a8b8d171630642b58d651d12007c1f5837b15b2277c6b38d6f17ba357476f8e3d06be2d545ad88a11ede3b7c4db8425192232f27b7cd0b17c62bec59a890b0ff23dbc13688550f52290c6808a209deb2e345c58c190ad63594744801f07d60dec56c89df1ace2e4c71e835f16aa2d6c27b8b97168e35d45408a17163e2c845c48bcf1866308c3b48d930bfe189c5c68b931ae62cfc5c58c190ad635947448ad91dbe38f41af8b551cd631fc68584c50d1e26dc77a8df505462fc448a4a8195022e345c58e8913be2e4c54f8a8f179e2e147844a8f954a38f41af8c3318462ad43b48d9314fa36c46d98141151e26644d2803f18f9357671e8c0f179e2e2459b8dc71d31303e54a835f1866308c6c98a7d007e050463e4bdd95962e3471e835f16aa2d6c5c98a17164235cc5ee8be29adf2e345c58c190ad63594744801f07d60dec56c89df1ace38f41af8b5516b613dc5cb8b931ade2a6c5178c0f142e16e46b98d5d12162d926b7cedf171a38f41af8b93181217fc4698a231b2630cc6b78bcf1712228474c8b2111ea121443f8c7d1b3a28ec7b44d93956a1da45b54c0f9dbe2e3471e835f16aa2d6c27b8b9717262a6c5178a17114221546b98b651ede1fe45218c0e945f38f41af8b5516b613dc5c68b9315362a447a14c9194e205b46de4b59927a2d6476f8597197a29c46de8c87132e23545178c9096e729c41908dbc96b328fc65e4e9f9dbe21646294beb9c7a0d7c5aa8a9d1542342c57d4bdf8c1a2e0c5c68bdf16d939265c68e4895ab30d40058b8316493c964bf8f249e1325fc7844af395e62b524e1c97f1385342e4bf8d0a9deb25fc77a4e9192fe3a424c4c97f131134e64bf8d389ebb25fc7ae4d4d92fe3c22769c97f1da52f065e08ad4982f25fc60b4d659aca2b525adc97f16b532be4bf8cae97b725fc5ed4ce992fe33a26a2c97f1a892cf659e8ad4984325fc6104b8992fe2e2259bc97f166d331676f8e3d06be166c0818c1299072b5476f8b8d18322b1c1908c83198a2cf276fcad5171a306476f8d651a9a1bdc5f54b0393ce2daa6a6cad512fe35345818b8d18323b7c6b28e9f16b225ec4bc8e3d06be2e4c5b98c35134217fa5f5cad512fe22846a68b8d172638f41af8b551ad626246fa88ed17122d645f58c191dbe35944958b031b2635b46828d2716423b345ec8bd09b272b544bf8b8d171235345c988a1131237d45818c191dbe359474f8b59028e364c68288d31642288c7944d4d95aa2e3460c8edf0d1e359260dcbd10efe2f1a76fc97f171a2e4c76f8f091c7a0d7c5aa8c1b0b5635aa76bc5ab1ad53b7e4bf8c1b1c7a0d7c5aa8edf171216ac6b54edf9dbe24245ac88a1171a2e4c60e8b21146224f44798ed700fa35346638293015233546958b35068e2c0c5c688a116b22e4c76f8b211212))) (q (ReplayFast.packedGroup 6 0x37d46948ad90bc202046118f33142d2c5e1df8b169d3f2e346b38c191b1635943f68cf3183a39745fe8e3d06be2d545ad84f7172e2e4c76f8a531d3e2a6454d8a9115f62d945948b19114235cc42a8b891cb6285c5e78b51186602045528b3d14e2316c6ab89829d3f2e346b38c191b1635943f68c1d1cba2ff478b8e3d06be2d545c98d0b13862cdc59f8afb16a235cc54f8a17010234a41e58df49a533b7c32587e1122634a474f4d8b983a39745708b8d1ace2ff478b8e3d06be2d545c98d8b15162a347258a8d1516277c5c68e3d06be2d545ad84f7172e2e4c54c8a9b15f62d9458c88a11ae62e2450b8bcf16a228c46414e4b9a162cdc59f8afb179e2d446b98a9f1c96285a6c5cc1d1cba359c5fe8e3d06be2d54648886f16a1307676f8c1d12ae32f2656c769155535ee5978dae954b2acc541899f13be2a947378117103635e46bd8c41099232741e585df1b1632b277ccd7d1af2002c2648ef8983b307476f88a116e632f2725c8a1146239bc4ef8c839dbe23d471e835f186233dc619876906ae320a60ecb8d1ace3c5c71e835f16aa2d6c60c8b93022a18b460e8d651c9630445178d0b17c62c8454a8a9f166a242c57d4c11971a359c3168c19183a3594725889d022a2ff473b892b14ce3672517cb8d1c7a0d7c5aa8b5b09ee2e5c5c98a2f15322a6c4858c109cef2e3478b8e3d06be2d545c98c9116a239dc4cf8d0b13862cfc57d89131bea27ac6fc4e77971a39bc4ef8f17172638f41af8b5516b613dc5cb8b471aea39dc50c89c3163e35cc6c68b649cef32445e78e3d06be39dc76f49139dbe228447a892f0fc2192c6284eef9c7a0d7c73b8ede98bb32445e78e3d06be3b7c73bc3cb00ba37d45cc864b1ced36366c68b831662002c1478c5d1b292b565c68b931d322b545904e4b94d2392c65e4c91971a277c78b8b89166e267c6484c1d822a2e344ef8b8b1d1230745c48eef192204544958a671b39324674c8b6d0e3a089c6484eef971a2e2458c8f17166e2e4c54c8a9b15f63bbc5904c1d9ace2ff471e835f16aa21bc5a849679d422e2a67ccb891d322c945c1800b1cd523de0038bdf173e3cda5efce3d06be2d546858bdf15f5383620c861d1c193a565a88afb17122c6278bcf171d2a3b7c47b885903fa33e451a88a09e2f2e2c78b8b8d183235944b38edf11ee240474a892d1c7a0d7c5aa8b8b183a117c6258913114228d467d8a611b76209c67c853717ea2bc44b08489155a30bc63582a315422d0c57d8b191d862e2267dc8a1146a312c5c68c191aca259c76f88f71d2a2e4c67d88a11d2a2e3460c8d651226247c5c98e3d06be2d545ad84f7172e31f45848c0d1e8531f65e78ddf146a312c4b38edf11ee2e345c98e3d06be2d545ad84f7172e2d1c6ba8c6b000e12245fa8cf906ea1a3c70a8df518fa2c7a67dcb8913122c84746868f091237d45fa837519f13c5e78b8cfa97eb2e2c76f845f15b614dc73e8af098fb2d3c5e78e3d06be2d5421b8f2918fa2d4453e8bf49227228430e84191dbe23dc71e835f146a304c67b4ddf99e233cc71e835f17163b7c22f8ab1155a30cc5788de3801e28e46f14cfb9dbe33ec4ab8cbc99f733ec22f8b8d17162f8460c8d651d2a3b7c6ef896512262ff43778d571aaa043c5318e95197a09fc5388b5918e5244e4898ab3167a228447b8a35064233da489c91312ca2ff476f88f71a3a3a546778cc307c21da44cb4ddf97163b7c60e8d6712c214dc6ef49979c7a0d7c76f8ad110de0de460988a09987277c5c58e891b622dac5a784c9198634b64ef8b8d17163a245b68227077e3272661cedf11ee2e3471e835f16aa2d6c27b8b97172626745b28afb11422c6451a8b8919862d447948b329227244c5388cbc92272e2c744896513be2b6c4508a3d1226037c3778d57054634b40878a631d2a29ac52889971b7e2b8442a8c5b15b22b8c4508edf11ee2e3460c8ab3167a0c845164ae396d6189c2648c9d15c6311c56e8c7e99f7117c5c58be114c63a544968edf183a26dc6d0896112b229bc4888cfa92cf2e2c1308205176d3a365c68e8d16d93d0e71e835f16aa2d6c27b8b8d17262a8c54b8f429d2b10945c68e9512ce2dd45b68375104e2e345c58f17183238ec6b2891f181a331a4b3cb8d17163a5478b8c4b183238ec6b2892d1c7a0d7c5aa8b5b09ee2e5c5c9896717163a5478b8a071c762ba42868425125a247c76f8a5f17462e345c58c191c7635941ba8ed2974730bc6cb8ba312b214dc6cd89171dbe23dc4968a6b10ee22846918a351985259e4b3882706ea2c245b78bb719be2db24b3cb8d17163c5c60c8e3b1aca2bac4b38b6d189629845298b8d1c7a0d7c5aa8b5b09ee2e5c5a38b931e3a2e3471e835f16aa2d6c27b8b93052e3a343068007170634645a78e29133a2bec21b8b2918fa1b240308a8719153c7678e8df3142e0d1c36480611ae62d9447f831317062efc3068c8b151231b24b3cb8b1e2e281c71d8ae91dbe23dc286842514d630bc5d1853712ce33044504cc798962e3471e835f16aa2d6c27b8b9717162e4c5848b6f176e337e66f868f1be93a3614b8b8b1bb23a345f34cc1947a28d46608cc71b7e2942769ce3d06be2d54437868f1da63bc45a84e95920610944968a6b171a38f41af8b5516b613dc5cb8b4718322e2c5c98edf08be389474a8d651b3e) (q (ReplayFast.packedGroup 6 0x38f41af8b551726270c5fe8bcf18323b7c7af8b511ece3bbc4378d6496172fac74c8b25181e2db2795c45f171a2e2c5788bb71e2e25944508a311dbe23d471e835f16aa2d6c5f18bfd179e36d45b18c4b18323cac52d8b0b1ede2e345c58bb714b62c2c22f8af114da22845188edf11ea28f45fe8bcf1b6a240c71e835f16aa30645328f5f16a23af452a8ab1155e377c6198b3d022a23546068a2d199d3af652d8b8d1b6a2d8c6258c6d0c1a2db442f8d469edf3a645928b830c1a2f9c6368ad914aa2ac45578c3316da2cf41db88d517423dbc2a789e11ac22b4475e4b0b9e2e25944508a311dbe23d471e835f16aa2d6c5f18bfd179e2e346da8b63189630645468a9717d62cd47af8b0b16a22b1c007832118662cf426789dd1afa3d5a795cf1712ca22845188edf11ea38f41af8b5516b62f8c5c68db5189630642648f2b151a2a5c5f58b3516162b1c1908b3d13ba35e2795c79b144a0a3c5988f1712ca22845188b8d1c7a0d7c5aa8b5b17c62ff46da8c4b18323b7c5928a471d322b645328f5f1e562d44632841900fa35924b2cdb517162a747508db5153a2e345b18c4b0016234c5978a2512ca277c5568c9d18da275c5b649659b6a2a744698a25148e2b641838b8d15ca2ff45e78b6318962ba478b8e3d06be30645c58edf08be2edc4b28af112b2296c6368a5515622abc6198b6d167a0edc519885f11aa2e8456888151786348459386c108aa31c461f807d15ba318a52dcb8d1b6a12d45b64a47971a36d45b18c4b148e2e2a5fecb8d1b6a2d8c6258f1717162cdc54e8bfd1b6a3c5c59b8a9d17122d8c6258b8b14ca296c6af8e99166a2edc59287dd17c12ff65fe8ad9133e234c5128a46933f36d454e8ea117152ff65c68b93114228c44c48c191dbe2ff44508edf1e56267a5fecd651e5631942b2868f1be9291e6358be7155a291a4fdcdb5153a2d8c6258b8b001618346ca8c6b17ce2ab44fd8bb697c32e0c0058d94933f2284518807d18c936d678b8db5133e117c5c58be117fa2bc44508eaf059a0fcc6298cda933f2e2459b899f1d323a2454c8cf898a738f41af8b55171a306476f8ad118a635944378b51143e12141bd8c5698a73b7c2cc88b5010201f46294cdb979e3abc44e8edf114223d422f8b8d17162f845fe8af114de256478b8b931c7a0d7c5aa8b5b09ee2e5c5a38d751832336c6da8b8d1c7a0d7c5aa8b5b09ee2e5c5c98ead16ca35cc50c8eca99b735942cc88b519b633746b08bc31cb630cc5688c4d16a239bc08b83cb00ba0de45cc8ac7064223c459e8df513ba282c4e18b1f133e2a6c77c4db59d5e045422f8b8b1b6a2f82765cbcf1d5e227476f88a111ea38f41af8eca9d5b3c5c7568b8d1d122f3c757889d1dbe228447a8f171c7a0d7c5aa8b93164a2e0c005896713863b2a756ce3d06be2d545ad8b8d17262a7c54c8eac9d971a3c7658df49d132e3467a4eaf9dbe117c5c68b8b17c22ff45788bb71e2e38f41af8b5516b613dc5cb8c1917263abc6b28e89183a397465e8e5d1dbe117c5c68b8b17c22ff457888a118323abc6b28e3d06be2d5467b8b731dbe117c5c68b8b17c22ff45788c191d5e359471e835f16aa378c4378b509bc739745c68b8b18323b7c22f8be117fa2bc47578d651d123c5c59b8a9919ea33e25b9cafb16322e244378b50997b285c5908d7317c62d945c68b6d044e38aa67bca3111ea121467b4f1180da3c4272ec45f17162f8476f8bfd15e225644508e5d16e632f2678ccf119e6378a60ec8a11dbe117c5c58be117fa2bc44ac8c1d1cba2dcc65e4c1d914228d476f88a111ea38f41af8b55186233dc2428c1d025a1f2474a4c1d971a2e2c60c8edf08be2f845fe8af11d5e359445089591e2e38f41af8b55183a38f41af8abb17163a2478b8aff17122cdc54d8e9905ce2b5260ecb3d16e62b8460e8b8b1d1238f41af8b551536259c67c88d3179e2d445118f54983b2cdc4378b5095ff2d544378b509d5f25647574db59cba299c4958d9c999f36d46674e2b953238ac57f8e2897fb359c5fe8e3d06be2d5460e8e5d1abe2d445a58b8d16da307472e8d5f179e362c44e8ae11e2e38f41af8b5518322e2c5c98b2d1a522e345b68d8b113a307472e8ae11e2e38f41af8b551d3e2e345b689e90c1e2cc414789b5051e2e3478b8e3d06be2d5460c8b931a16270c57d83cb1a5a37d44898d649d3f3a7c5c68b6d1b1618b460e8e5d15c2277c60c899f077e32742648d931aca2d7454c8b8d133e277c58b8b6c96bb2e346b387ed133e277c5b683bf193a0a3c5cf879b18322cf45388e3d06be2d545ad84f7172e2e4c5b28b5d04fa35cc0a38c391a76365450b8ae714a6316a74fcd0b15f610fc74f4d299c7a0d7c60e8e5d1abe2f3c6198b8d18322db46c5889d16aa2d6c27b8b97172634a460e8ae113d22a64592860f16620a3c4da4d2996ca22846b98a19079637d46948a17153631744378d64965b342c4e18afb087e1c745968c0f1d123bbc6b24d29947229a412f866d0aca3192607c9df181d357e78b8b89166e357c6484e9f8e3a2cb262dc08118b5362e60e8e5d171a359c5fe8f171c7a0d7c5aa8c1917263b7c6798d8b1aca1fb474f8c91179e2d446948b8d16da267c74f8c1d15c2277c5c583bf193a0a3c5cf8ea09a53342c4e188a1167e2bec72d8d731eba10fc619870d0796) (ReplayFast.packedGroup 6 0x383453c894097272c7451c8b929bc325f45c68de1164228ac6fa4e8d9c620d7a5c9cedf16aa2c741af8a79175e24fc5d04bed90222e3276fc24b17192fae1e88b8c92cb02fc5c64f1790ea2e326d7c11b1719340e0f08b8c9e1b18bc5c64c35973e30d267ec51f19f936264b88d889aa324f4497862f18a2323465f86cf199235447864ee5947223b47724c4195363022781cb291a16289e1ba8b74969f39a465bc97d147a2e343178d73127a23cc50c8df51d6224bc66486cf19192e9e5ad84f71cd12fa65c6881118722f444698a2318021dfc5688ad915ba2d7c6338c3911a6288c6008ba90b362f441c5800b17d21dfc3238be5192e26ac21b8ba7144a34d45cf830715362bac767890715d6051c5d7838b167638fc0b284b513aa32da633cc67122231824ebcb5f15d622d47678a1094e72f3c5aa8c331bfa35ac539894096072abc5508ea311722c943078b8319ca2dac581860d18d601a4603841918792c0e15d8b0295672de4323843711ea2e341e88aeb1146383c5db892912ae1a3c6b28bc1156627244e68c1915f227a46098aa30796275c55189cd139233845b58c071e1e1ed457649d782820e9c264871b0912300479f8c9d18da01344eb4aed800e2d3c5764bb7976e0de2609cb8d10ea2eec50189b715e9383e5758b7914d62b1c1908ab31c1e3b9c1af4e0f8176121400788f5171a2d547078c1316a230045138b85171205044d58e991b263c0c75d4ab395d62e3443a8d65178230645dd8af913d2278c5598af5136e280c551846b188235f468188831b5e040c61e4bb789a6193a52dcb5b09ed257e4f48af89717257c5c54e3f9c7e2e2a742ce8517152e565ca8b8a9baf375c5c54e5780fa395a4f3caad13ce0f846d74e4d9522347a537c53714de39326bdcd7b19393c0e4ab8af91c652d8e7808b831949312e551810318d536d62678c6a93a7158458149d593aa274c68a4cad896a09845f34f458b6a084c7a28e7e990f2e3408d892b1b3539a659f8b8d02362e5c7344933971a046c4958a671b353d4e5c688f3146a24244be8de11ea62c8447d8ef31b8201f47588af30d1e37d27a9c34705b625f428a8a9117a230e4614800b0bfe234c4fc8b2f184e26d47758ce9151227747a94e6592fa22845908de1171a0c5408d8aeb010604e47408b8b1cca299c7198e3f1eca24cc13f8a7106be37d46438b550c8e2b646b58bc71e1125ae5c68875125a29844138cbf12d636824c7ca9701ca31b2787cf0f0b36040c55549919322263c4d64ca592f225ec652492192422db271ece3d1dce3b045d44db193c606bc6d88d7707c232b25cdc52712422db2485cb97171a046c59f8b6512162ca24ebc9d717352dd65c6887516e92e365c68b8b1b6a312c5b18f03165e296c5db89df193a0efc5b64a5b971a296c78b885f16d93c5e78b896511422cdc7818b2f17d624ac5c68db516c6312c71e835f16aa306476f8c9d13ba2db459e8d4717da2d424b2cf03165e2fac4958965171a36d45b18c4b1c7a0d7c60c8b8b17263b7c22f8a9d15a23a346da8a9d1716262c0038b9f1d41262e6da8a9d171a2d8c6258c191716262c5db8a5b18da2abc59e8d3f148e2fac4958db51c7a0d7c5aa8edf08322d445f688a09a7f2e3460c8d651b6a2a745238f031a7e2cbc5b18c4b17163b7c22f89e914b62bc4636895916da217c64e89a908aa38141c588ad0a0d38165c68c191b6a2abc59e8edf179e38f41af8ab11866235452a8ad917d62afc4b28b5516b613dc5cb8b47172637e46f9859b16a2381461b8dbd05993a365c488a1164223d475088d3144a291c4c58e8d15b233142cd8103176e2bc46b28a5b12b216646368aaf16da2cf442f8bed193a2dfc4f08c3306f227d4713498b93163c0e6da8b8b001618347818a9d1d413c0e5f58965171a36d45b18c4b1e2e38f41af8b5516b630645c98edf17c62cdc4508b21179e2a8c7468a471aca2b64662859b02062d446198f03072230c44c64beb971a36d46258f17172638f41af8b5516b613dc5cb8b8b17d6359c50c89c31ae62d94565800b1d41359e6da8f1717d62e345b18e3d06be2d546b38d3b1716262c0058ea09a77342c69d8afb181e2db26b3cdb51e2e2fac5c58bb71ace3b7c22f8b8d17162bc44ac8f5d15a225946da8f171c7a0d7c5aa8b5b18322e4c56c8a7717163cdc5db4a7797c62cdc4508b21179e2d4447a8485052e040c6b28c330b3229dc6788a39113a2ee448988150a9e37d45938d610b563db26b3ca470c1a2e0c79b8d3a95972e0c592498b971a36d44ef8b6318962cbc64e83bf16d934ee6da8f1717d6312c71e835f16aa342c5928afa9e6f2e346da8f1717d62d8c62582371e6e2f3422a800b11a626a469f8b6d14b634ec456898b0a0d3d765688db51e2e2fac4b28b8d16c638f41af8b5516b613dc5cb8c1917162e4c1e5886f1bea35947ae8acb1b6a3c5c5f5896516c6312c71e835f16aa2d6c6b389df155a324473b8bcf17e2192c1348ad517c625dc4fd8c6b165e001c64e8b9f1a0d2b566da8f1717d625945c68b6318962e4c5908ad50b362f7c6354f5d976e3d746da8b631e2e23da7aeca470b36285c5908d7317c62d9479b8f5d001525de71e835f1dbe2b642678977082e30ca4b2cb8d1b6a2d8c6258f171c7a0d7c5aa8b5b12ca2f8c7958b0b171a3c5c4b288a11462)))) (q (q (ReplayFast.packedGroup 6 0x36bc7014c599b5e303265cccb9171937b66f68b8c9b6f36dc5c64cbf997e2e325c0cb81129530ce6198bce9bff37fc5c64b239e2e2c8a617cf17185d379e6b5894a984b30944a54bcb92fa2f2a657c97d195d33a64be8ce897332e645e74b5196a2252a6b9c97d1ae535d64be8d749c17340c7054beb97d6379a666cccd171933266648b8c9bfb37f44a54e01929638045c64a0f9e2e283a5f9cdaf17e52ee676f8bb89b5336bc6d44da19e2e3682646cf0d191936766d78d9c9b333c5c6cc4d979e2e365a5d0cedf174131966818c6492cb259462c4c519e1a3142706cbeb06f131267868c4892ff25f44bf871293fb27f45b1494397d6250c49f8e0c94df2e345748c1312be008c5374b77971a228451a8cb8976f25f44ee8ce8996b08dc65a4ca3886e1f246514ca193be27ba63ccb8d14e228c430186d718f1239676f8beb147223d44728a7911aa255c20b8e270c9e32845db87e716ee354c56949a79dbe292c5248ba094af179c5094b8997c63a6259bc93717192f3e5e7894a93132e3447a8321146a32e24a5cf1712fa252c5618989166e2e2452b892d1b2e366457589a71d32268c4be894b05a23c224d1cb351e12015c4d18d4d135626544b88b8316622c3c3868cb503f63bf45c28e1b1c323b3c2bc8db29dfb2ccc58c8b3e92e33c045998b19167d269e4be894b1712269c6d78c0c934f2cd41688f089297262459b8b8914ae252c4d389711a9a3a643fc8c869a9b2dd476c8b3316322cfa4b8c8a117122cd44c48b3714ae252c4d3890712e207f46a6897d0d8a3bf44138b210c8e3bd464b49719e2e24b452b8da112e2365a73fca931621295e52b8e7f1669252e5c48b371296300c4a58b89151a10dc5b18b7f1d312a3654689891712252c36289391ab63c0470b831313b23c2a6adcb7f1d3124e649c8d5b1aca262405d8a8d1712252c3628d9b1d323c045b18b851c2e0c4c1638b451a1e323c4d980330a0d300e5ba8b3316322cfa6cdcdaf166e24b43fc8d9a951b36bc59b8b89157a147c74c89311b3538665468e189ab7356c4568b3a9ab73c5c6d7894b166e38945ba8b891ab62bac4c486c5166e300c78b897d13121b145c48b37136e2c6471e8b3f1bee2a843078313170616ac6028ce1168a18344d58507077e2f6c5998f0f1d45300e64c8963004638f46fb860f06262d1460185069ab7303474c4c99993230625bfcdaf1819252e4508b8912722cdc4838d4d12fa3c5c6d7892d166a026477e8b19167e25c46d08b331c3e380c74c4d4d9e2e25f45f588a117122c6459f8b37125a365c6cc8b35131229ac4838d4d146a23cc4888b331ba2387c74c8ad112962e3453589691d75252e6e287270796252c1af8b5516fe2e3456b8f17171a24b46cc8a6b19723aec6ad8e0f1b052dfe5bf8d6d1c1e2acc1bc8b9912ae0774579494b8d1e2d7a637cd0d0bca31ba6e2cdaf171a28f46698cd51b8a33344a58bf3128a06ac4a78cc89297252c4a24971971a039c4968a3d14d623cc6648a3501be25a466a8dc5199a253c6ad49399e2e2e344508b89147a2cdc5358907125a3b6c59a8e7f1dba037c0738a3511e639140fe8939199232fc6d089711ec233546c08dc5129e333273fc97d14c2297c5908e991c3e2d8a76ecf171db92cde4be898911422e2459b8f0912fa36bc6e48e991cfe191c6068b21166a29946ee8ae11ea62c6459f4e7f92fa36bc6e48e991cfe234c6138b07060e24ac1e584e3028e1b147538dc91d3216ac55d8e650c8e2a6c4bd8979171a046c60485ff11a6309c51189a11e7e303459a4ea7964230347538b35157a0d1c5488c8919462d9c3928caa9e33191c78c4d63908226d273fcdaf1cfe303459a498992fa3c3445089891bea24bc6b188ed15a231426b1c97d13122e246b189e7166e27446d7897d1ac622844c48b891bea279c59b8a9b181a2cd47a28b19167e192c16d85b5185239fc00585ff1a8a2c245708f531e11274674c8bc51e1135164be8b2f128e351442089d113692c266d78ddd14ce38cc57982971405279e1ba8df49ac725f478688a117122c844c48df50aca23b44978ad118a132566818b8d125e2fdc51888ed147a29a464a8c6504be358c6a84c559e1a2e3451a88f3197228f449e864b197e24bc6288c55191938f65018c18989f25942428c4e9d1b3a3471e83cb18413a362d58c169a672e344768859146a34ca554cb8d155235aa5c9cf6b171932666ec8bba9b63272c4e689c91cf636c40348c989bb3257c57a4a27963213dc54c8a9317c6289c5944cb1877e27846588c9c969325f45a44cb18ca61ad4658498b9c663064306898b195a37645508b93196137666ec88a098571b246154b93955a08146354dd98c1a32b46ec8205196137666ec860d195a2e4c746835f16aa2d444be8b8d16b613dc3068cb1155a279c6358d6b1caa2e5c5844e8d920e2eba706c8f50642193a5c9cb8d15ae2d445aa835f120e2eba6ecc907171238c474c835f16aa25f43068cad1bb22e3456b8ef311f623d437b8d6c9bb332c46ec8b20931738cc60c88a113162e4c30181891c1a241c7464b9391420a5c30e8ad917263a845c4868f1bc134fe5aa835f120e2eba750c6f71ad5262e5f5861d1c662de44ab832113162f3c56889071c620d7c6f38c3293173b7c5c6897d06420a5c56c8907171238c4590835f1caa) (q (ReplayFast.packedGroup 6 0x3ac603e88a1146a35cc50c8b51105231546328df514a626546024b3398c22d6c5998be31bf235cc75888e7114228d44798cb911422b1c73888a11d92270459d4ec997820c8463c8ec89ce338f47388ea317820c843018ec891cf285c5c28ad9086e0fdc5af835f1142147c7808ed91dda385c70d860f1356379c53e8ce1186637f476f89411c7a1af453c8aab11cd3ac66b98a19114237d475888a1146a23cc65c8de516a2180c5794eb1942e3ac46f08cb7158e24a44a88bc1192a3a8c71e4e71954226ac6024ec99bce10a45a84b3398c22ccc7648b331ae628647388ad916662d7c1af8e0b086e2b644508eed1c36379c53e8edf1bd638f2738cdf51dc20dd445088f316be0d7c7388de514c62d4471e8ee519c53b265c28ee091cf3a8c5e04b3396c63b82705cd73142e22845188b331c1531865ad84f7114237e44798a3518c2239c7648ad9126e2bec7648ad911ce228451a88f31ae632e47798a65114237e44798a35197224dc4738c6116b637444958c591da22cd45f18e0314be3362532ca1714ca319403e8af295f72bec6858cb912be228451a8d7303fa382c5ba8909142d257e5af8d6506be2d6c27b88a11dc237445948e251832257c081859b18660c2c5a849099ba22ca24afc95f1c792e265d08a7915e5336604c8edc926f35cc50c8df511ce228451a88f3197231547688afb1a1624dc6b98d0b06ea239c4508c551aca336450b8ec911e62d6c6c4859b174a2e2471e4ed19de62bca764c8e7114228d44798d7314323b245a88ed118c237e47648b5111ce2d6c4508a3511e624246b98b79156e285c7458be319723a643018af300fa3702768cdf5197231543018af29d93318421488e7114235cc50c8df518aa2d7c1af8c6111e63b2266ccc6111423b4466c48e798c21eac6fc88e71312318445088f316b624f427b8d7314322d444828be31b8e2bec6068b5b1bf224f445088f313122d4463088e7120a2f8c6e38afb1ae628646e88d891be9303678182a71be9371e49688a115ae371c7018a5f073e026475d8d0d1b0225a46cc4905914223cc6b98a191d322b5c62c8b351dce37441af89051be9239e4c488a1146a23cc5ad893d147a239c6b98a17181a35cc50c8989142e33646fa842918c130365a88cb90c063a2c5f18e9914ca30347558ebb19a234346e18d8112da3332745cd73142e2284681892d16660cfc7454cd9914226ec65d8cd8931326246304937926e22824c4c8a10f562e4c5a84c619142379c6308f6b16a137ae4508e4516be0d7c0818c331bd62e32630cde71ae628644508c61142e2fdc6fa80bb1ae6285c72b88a113122bca770cd73142e228451a88f314c22ccc496896b185e3262630c12d1bf210dc1c58c611e521f5c77080bb11522cec6b98a191bea379c4838baf06be23c45cc4c619ae628646308de7114234cc4c48af298c30f2c6fa4cd99a162bea5c4ca6714c62e224daca5d1c56183c598828f1369389e5af8e27163935de4ee83771aed2c467488d849b9325ec4bc8a991b922c445bd8ca69ad7228451a88f31972180c7734bb994720edc5dc4c678746248253fc6530d6a38fa63dc8a11a662d7a787c007035e2abc23589dd1e1e35da605cab10206302c4904ce3820630ca6dccdb916bd345e60f8b0516b6305c47283bf1aa6255c1908943163a345c7068a1114fa1e8456d8ab519c631ec2338c8097173a0409c8083171638c275fc3211d7d35765338daf04fe3b9a4ffc2e713ba36143078b831662272c005828f1b2a32744ff8d5d19d536e662a88a09323089c49049cb8272020c6754a27942e35cc5138b3e9b6322844768ec89bcb0e2c450843f153e3c0421b8313170631544e4870d1766379269ac8a111da24f451e892f191a1b3c66489511dcd362651a8cb9127a24bc51e8b511a16180c77283751aa232fc646893b06521b3c6c48cc89507228447988a1146a32e24e4c43f1dc1252e5d4895f9826008c4af4e639aea2c7c4138e6295532aa44a549cd939a272454189af153a30242ff88d3173e34d45128c6d18d61ae46d88a9d1392273460488d3144a31ac63689af139625ec54185ff1322040c60389a117a227e467585671cf536c66d88ceb131e36e42768a7e9aa335445c64ee59dca2e325f6cbed18cd29ce4a58b8d14fa22844838811049629cc1af8b5f1ad62d7c4088cd910b228446308aeb1d9d35ae6b58b1d0526275c6304edf92963b7c5394f179e2e2ffa72bce57171936be6d78ddc933b25f44ce4e259e2e389247ecdaf11f9308e6118bce92833b7c4a049359b5e24d24dbcf17136d39167228b8c9e9b3d345c64ed79dae252a47dc8fb1719389e76f8e2695af2b5c5c64ebf9d7e2e327b2cf6517193ace7598b8c9d833b045c64f6b9ed62e325ebcdaf17ad3c964be8f249de73bcc5c64937926e2e3249dcf0d127526ee4dd8b8c964325f45904e9192fa3a42482cbcf1e1a241276dcf171db53a966d78ea49a07340c4b74eb192fa3ac269cc97d1a713b367868ecc91e33c344784ec9979e3c347644dc19b822e326f9c97d1be528ae5158b8c9da33b445c64bf797ee2e32738ce7117192e965d28b8c981b36bc6064e8b9e2e3a2a755cdaf1d553a7674e8b8c9d773aec5c64ea99d522e3272ace551719324e76f8c929c5f38bc5c64d5399b22e3272fce5f1719398e78b8e629c07) (ReplayFast.packedGroup 6 0x248472b8c7b04fa2a7c68b4e759c62256c5d48e8516be25745d78c9917163a366dc89b71b52388c5b24c7b9aea2c7c63d8e8d1be9395e72b8b5e9b53299c4958ee704fe36a2742ce851cea38c26bbcaaf13822cc46bb860f170618346748bb7155e35e46038cb500d231aa58bc991124229fc58b4a1d9db628724c7c5db131e2a5c2e78a8918552c8e3938b2299cb3b7406f8c98996b183c5988b0f1cfa0a3c65a4ba19472062453c8ba09cf7142454e81471b2a234c51285ff1cf633945568c6b1afa01a44e684191c1230f24e6c5091399308e1af8b8315322c94570859310a2308c5cc801f03e22b444b24ca792f225ec6534a5b94b635d2617ca61104e30ba6b9ca990fc63c9a52dca5b168d2cfe59f8db894b7296c5cb4db9914236e46b98a1918c231546fa4c619b722b7c6308a17153622843238ad11bf20fdc5f28d7117a2272c78c8b0d178e29f456e89ab173e2b645398be906be38024e5c14718c136e650b8c611b7206344e58b07188136e66dc8ecd16be0d7c6b28a170c8e318454d88a1183616ac5688df91ae22f445868bc7192e29f456e8b9f15b226ac6fe8a7312ae2d0471e8f0f1781306e6dc8c61142e191c64b8df9132a306c6f38b5f16ad3b3650b864718c2306c6fc4db99ae628646fa8db91bf12ee60078bb89b7336e450b8c6117a222844768efb1ad63b34301835f173203e45794db99b72285c6308c3911a6288c00588a111da3bec56384371dca062479488a111da3bec0c48ee69e530d7c5aa8b51025a3ca45e48bc113ba1cb46be4db9942e31845e889071b723adc4b189c506bd36e650b8c611872234c51185ff120e3adc1af8db9142228ac79489df1b2631424e2c9c51b71314658e8b509d6f285c6308b5518662d440968eb6942f22846b98a19142e23cc6288d731462285a628cdf50aca24bc5688c50939723644e58c609463228451883cb0b562aa45aa835f1ad6309447a8cb906423b9a6fecb551bce30cc6fe8bea9457112c1be8cea938b10444e24c4995a22b6c2818e0c9d472a8475189ab180931866308b5506be31245158c6116aa0d7c770868f16bd28ae5158ee69dc3241c6308b5506be2ebc6248ee11ae6286456f8db91bea2d8c74c8be30b56305a74ccc6116aa0d7c74c8d73143231845aa835f15be36e46fa8b6311d222847738ad70b56309274cce991dce2d8c6b98a1918c22d541af8adf1b7237d44508c49142e28c44748907175e31e46308b5506be35cc50c8adf1b7216ac6fa4c79984a31e43018e3d19722a8447c8c0496c731845aa835f189235cc50b88a111ea23ec1908ee6935b26b42ef8c9c992f1b1464b4c4998c22d541af8ee71892228419088f5146a32e277dca35197131264748c611ae628644508c49184a305c77d8b631bea23b45768ad70c063a6465c8be314920dd45d24aed98c22d54773835e96c71a3c6fc890718c22d541af88e9189230945af86471df6305c5d78e31086e2d8c4508a3511e60c2c65c4b63963a2d8c53e8aa312b62bb46054b639c7a283c5f18ea51d313bee5aa835f1ae628644838f01153e1f243078b8319ca1c3477d8df516c627f421b8c01138a386c53e8af5052e3a1a57acd7314322a7c3e48f0117061c3477d8df516c6300456c84371c362b445aa835f120e38c45dd89fd15ea2cc41898baf1c7a328434784e316be28043538a729d0f30f473e4efb96aa0d7c4508ee51b723bec58e4c4998c22d541af8d73143231246b98a191d0e318445088f318293a1e1538df4989336e42d58df4982b24bc5688715182a3122474cc6116aa0d7c6b98a191dce248413e83cb1bea22b46dc8a2b025a1b946fc8437071623a47434a2b9ae628646fa88a1142e28ac4a88cb69c4f2d541af8ad90832133c7134c619ae628646308b331d62379c55d8b511766285c5fb8df50176395c6b24d3394e23afa5d9cd7314322ecc6b28d33120237d255dcb9311413ac66308b3316b635cc7588d651576285c6d88b511052382c5f185ab1bc12aee6b288a11ae628647768c551be93ac6630890716662ebc1af8d73143222846d88b511bf23ac44508db116a22d6c55d8e551d162f8c1538de09d63285c77684371bea386c7728a7d186536c66b98a19085237d44838b33175e0d7c6d84b3398c235cc5998eb117023ac45998b5b157635447588d73143222842148df50aca28ac69a835f1b6135465a88ee117c60a9c6f04b81942e2e043728b851bf12e064508d7314323bb46fa88ed0f922a7c5a88ee51e022e0c3868a351df632e46198b811dce0d7a6f0c8a11caa28c455d8a3d1ae628646fa8de111da1594772893b0c0632fc6a88cb71b0e0642758cb3318c235cc50c8eb10d1e37d2758cde7114235cc5fb8a1717662e4c5a84bb39e022e0c38687c9153e37e421b8bb297ef2fdc4504b3398c235cc50c8b331d62379c4738d331bea2406362851f1ae6240472b8bcb142e10dc5c286bd1c2d34ce69988a091cf22846f38d7314322d445548a1711ce3c04598828f0c1e33945bd8b0f114212141c888f50a3e1b145b184371db22e1465188591c3626ac56c8ac91c1a29f4627895712b230f45708c9909c63b9c1af8b991dbe1a9c71e8bed1cfa2bac65a48e798aa37d265accb519393ac65998c611ae628644508eb11dda31546fa4eb198c235cc50c88a1142e3ac42148c551be9))) (q (ReplayFast.packedGroup 6 0x36547798b769b2b2d546dc8147153a36544698c27157e2e7a4d6cb5f1de62dda5cfcb9f174d29ee00585ff165e29ec4d6497f96aa2cfc5ad84f7168225fc5aa8abf11422d6c27b890b153a2a4454d8b5f12922d3a485cb551b72051c55f8b5b09ee36544698c2712162d5408b8de692172d442c38b5f173e39a24bfcca7160e23f672688fc973f0b6c1a38b9f191136165d48ae11b0a36e45aa8ba915c22d6c27b8147172e2d9454c8b251706002c57b4d8596aa2d6c27b8ca5133a2e0c6c24daf8d9201846444ba997522d046d7897f194e2c1c604497f92562afc45081471b2a25fc485892511d62e326d7ca531b5d25fe0a38abf114236544858ef316ed242e5aa8db911a6309c0a38b5b09ee242c16d834719122d7c5cfcb9f060e002c36480e512fe32cc650846b1cf52d7e5018e3297532ea46dc8b5516b613dc5af8dc9172e2d925afcb7916822d545628b5b09ee2d7c7928a99028e36540058b111706280c67a8d849e4b32945c18f011e4a2e5c5a34ba996aa379c5d48b411ed538ae0058e6a97532d546dc8b5b09ee2e5c5b24f6b9ed6329c5838e6a96bf2d546dc8b5b09ee2e5c5b24f6b96aa147c54c88a1028e36540058b831e4e3dac5a849ff953227fa610cca5133a2e0c7804f2596aa2ebc5ad84f716923c946f94b11801617fc5c18b1096ab2d545d7c35f1ad736e46b58baf184213dc5cb8b5f175238ac6ae8b6495df051c5774baf822e2eba4e9cab513a52d7e59f8d6b16be2c644f08be31842045c5d749e19b722ebc4f08b8b153a319c5e68e2b1ad6264461084f7124238fc5568afd1cd1264608b8bae96bf2d7c37b8bae96bf2d7c4c88dd5120e38c24c8cb5f132207f44968da0932336e47158baf1ad6297c5b28b9709ee045c6104b179c3e283e5bd8ca69c5738ac37b8bae9c5735ac7158c21022e2eba715cb3f16be38ac5d78b1909ee2f8c76d8b291526283c5d489e1162d283e59f8b5f1c562c645078be29c5724844c88e2a975f2ebc4504e2b971638ac54c8e3f181e38a25d7cd6b175e2d7c6128ee706422a0a612c86f18492ebe5d78ee7147e248460f8ba9171635ac4f48b47172e13dc6108c1712ae23d46a98943142238c4607894a93d327a459f8adf175e2b346998ee71242307c5d48b8b1632255c49f8d531286395c5088c7b181e36145f149e9920e2ebc6998921183e2e2c71889e91c7e38ac73a494b929635cc71149e9967e305c6b58c25175e34cc49083bf183e2e2c58c89e913be304c64e8be3051e2cc46b94baf9b722ebc6998921077e3b9c60f8ba917162d945cb84f716b6305c4ab88e51b722ebc5b28b9709ee35ac4378c2091cb2d7c6a988a111ca23d41908943163a284455a89df193a13246248b6a92972ea4535892d129633240738f16975f307c6ae8ba8959b36e46998921077e3b9c60f8ba917162b345af8baf182e13dc5cb8a67167e2ebc60b8da91a662b345af8921077e307c5d48b8b16322604598828f193a277c71f8e2b141e2f8a533cb6511422cfc27b8a71163224ac5338bf317ae09fc7798099165236dc76e8a9512522f8c68f8c9c975f34cc5668b5f12420efc7738c1f17522e2c6a98957175e2b345af8c1f1752354c6d4892117162604607890714212ebe4508943175e284464c89df1d1a327461a828e9b5336e46998acd16be248460f8ba9171635ac6108c2509ee354c5cb8da916ca26d46078907142134ce7738921183e2ea46b58ae10ce6309469988a0959b21bc7738d6b184a22841908a82936b2a7c7144c1f9ad6307c61084f716a22d5461289b516be319c5748b8b12423b9c566828f09921e6c5978d19166228944c58a5d142a286c5b08e7d1b72263c7344e7d9c7e277c73e8d9315b62c7453c88d517421c8451b8c92959b35ac60f8c251dce255c5a889b516be2b44566861d163a23545f54acd9b722cfc4908b8b077e319c64e89df1c7e12d44da8b5f1ad6307c61084f7172e2b346568b6502e6352c61f8411194d30fe61f85cf11f92e865d088a0983f26d44378b5e936b248459f89b518ce2e2c58c8d6b183e0efc5ce8de9167e307c4da8b191ad624fc5f18d0b1842389c5cd4de9984a379c60b8be31db62ca43648de915b2133c58e8d7b114137a66f48d470c1924fe72288a09c4f389c4504b9d877e307c4da8d6b09ee2e745ad8c21182e2e6c4968ad9099e2c7453c893f11aa38bc4d38ce51a7d26d66b58ee7136a13dc5ad8c21182e2e6c56c84cf163a29e446a8940936b36e459f8b8b18ce24844da8a9d172e30ac5b24d1f851e2e7c68f4c2b98b239a459585db1a3e2bf44698a89184e30aa57eca9d0d92347c57e8c6c9af72e8449fcc6717162b6c49f86e31422277c5568d7a973735ac6108b9b171624841df8be71b7224841df89e317362e2c4ef8aad193a1e6c5128c6b1bd2294c54e886f16be28745b2892b1cd2321c66c8b9c97cf38fc25a8be71a8e18324f1cb9b17162b364908aa1162e38a44ef8b831c7e18345664a1d943a388a581c9e316052e2e4838b8a97e709fc5f94b8b97163a145af8e3112b6257473a8ba91ad633f408b8c2099fb2cfc58c8a0f17c539d659f8ba91632305c5078be292bb2cfc718895b17522ebc7428b5f17162c644ae8c9915a239d45bc89b71c462f8c5a38d6b184226445d48b5f114233f421f851f11ea183c1898b830e1a) (q (ReplayFast.packedGroup 6 0x37125d4cba91a1538f671e8a9f1d2232bc362851f03f62ea45508d0b140625ec4bc8aeb16b613dc5bc8e2516522a4c73f860f06262c144d08bbf1a260b441a389f719123bac68a8b951942276c6d68a89150e33d44f88ce90daa211c3f58c81180d2a7e71e8aeb17522d6c27b8de7153e37ec4ca8d0b1c4a2ca45498c049bf737ec5018cf51bf62d6c27b8aeb1752342c7128b291526147c6f388a112f625e4592860f062626845df82d1068e32244f98b951c3e295c6ba8e091bb52a7e5ad84f7172e2d92657c51f17522a8468588a112f625e45758b5b09ee38946578b29153e1f2478085b50c1e0c4c5c189a1177e344c386838b05a2385c75c8c8913e6276c71049f793e627dc6444aa1954237dc675860e9543342c4bc897b15423c9c30789a117061c341898bbf0a3e2bac5ad84f71cc61f2421b8b371c4a2ca2731c8a115d6398a59bc2d119121ebc75c4e6396b613dc5cb8b47166e398a675c6530d6a33aa793c51f11423c9c5c98b509d232d6c27b8b9716c937ee4508aeb16b62ea427b8d0b1bf61ddc5cb8e91168e183c7808d889bf72bac5d48b5b1a1638946f3897b12f213dc6fd860f134237ec1898bbf1662183c55088a116520b441a38daf13ca33a258bcd89162e3c026c4cd891cc7398c6fa4e3d9c7a25344e04d759752342c5ad84f7172e2d1c4508d75137637d24a6c94d114228d45c449c1938231dc71e8ae117522d146708c77168a37dc05d8e2d1bce2e0c3068e3d11422ea46858bc115422b844508aaf18d636d456c8baf177238cc5818af8978339145e04ce1914238b46f38df71a1639145c1860d0c1e33847518b3b0d1e2f024e0ca031c652cee4e08b3a9c5b37dc587801312f225ec30789a103f638b263bcc77175238f44a3896b1bce25e44bd8ae11bf6183c4d089ed11422d6c27b8f3114c131de5018e32995f2ea46858d75166e37d252bcba91a1635d46c48df492d725e44bd8ae11bf6183c4d08b830c1a2cc44508b5b09ee2de44b58a571a1631dc657496b96a225ac6258baf14720c2c4798cb892d7342c4968b5513ca362459e8df5146a2c7c479896b185e326271ece3d120e2d6c27b8a2712f625e45ad8ba909ee32944d48c211e02183c72789a098432d6c27b8b9716c932965ad84f7194a30845ad8ba909ee35dc5d4843707162d6c27b8b971a162d9428f8f011c2e284c3078b83166232c47808b830c1a0c4c6878aa313822abc45c8c6b009a0b4c4d94cb19d220a3c6588cae9aef3cc46f34ca591422ea45ad84f7194a22845d48d7716f222845ad84f7172e342c5aa8b6514262d446c48df5163e340c4138b749aef29846f34a27972e289c5b24e3d91422ea449e8e3d114225ec4bc8b5b175224f45a28df70c1e2e0c4d0860d1aee37dc4bc897b0c1e26845bd851f0d8a22847768b851946379c56c859b15922b446278b509aef35dc5558de711ea255c75983211d7e2ebc5258a551b6a2aa45908be3125a3d340738d9712222b447064d779bee2c3c009897912f6183c4d081fb154222847168de71a160f2c7488e450d1e35dc5e04e3d9c7a342c4968b5f0b56379c47a8ebf1e9a292c0738edd0d1e35926dacaa10eee36d2555cdf7161e004c0fd8e2c9d472a8459e8d65155e31ac751861d15552d165ad84f7172e2d92513c51f12f225ec5138f010c1e26845bd838b194610dc598828f06262d143e48a0316da27544ec8c9c944f2ea46858b5b09ee2e5c5a38a03114235d46fa8b6d13762cdc6f349bb9a16147c4508b5b09ee2de44dd8d89144e37cc7938f0307160c4c1a389c89aeb24b45ad84f7172e2d1c6ba8a35163e30bc479896b1bad251e5ad84f7172e2d92727c8a10f923c045c1870d086e18347278b510c06147c189838b1a2a2cc4147860f1e623a446f3860d1546251c6258baf1bda25545568cb116d92ab657c8ce9155a276c63649a9914224f46858b55125a26a4450811716a2180c51a8b889353379c47a8ebf166e3d345258df501ce365c4138b1e993b32744d48bad19412e264798cb89e6310dc5518b971a162d943e48f0117061c343068e4f1e6222845a8848514721a0c7228b8515b20a5c5c44f31975e040c7984e4f9546166c3bb8e4e994b32945a4899d16262e0c6fa8aa10a3e3c9c59b8d8894c323d451e8ba9127a342c5aa892d166e37d451a8b1f12d62984617882719ae33545ba8e5f1b8635fc5284d8991da36224f2caaf13ca3c446bc8baf158e28e44798cb89427147c55087771e4e183c5988a13195e31de28f8aa11e4e2cc41de87770c1e284c189843f071609f44e48c77068e10645948edb17812d565aa8a5a9b132d546c48b3e9e072cfc5aa8f029b7336e45aa8ba695532d545544e699cd236e2589cb3f16aa2c4a685cb551a162cfa5b8c90316e1370e4818dc2975f2ebc6194de796aa379a5adcb5516b52d965b28db896a32d545a84b2996522cfa595cb2b167d2d065aa8db916b613dc5cb8b649b0b30646b24ba9975236145aa8b4111422d6c27b897f194e25fc5aa88a118822d544508aef15ae0f2c5a84aef96aa36e45778a9d11a6309c0a38abf173d31065af8ad707962d42653cca7160e310447d8ca7160e2a7460448fb972e2d1c6f98b5f1de623ec47a8ed692ff25fc6538b0716aa2cfc5ad84f7168223f2625cab1189525fe450897f11ea2d044d688a111ea) (ReplayFast.packedGroup 5 0x22844db8b511bfe2b947b28a6e95cb228457289b716a229ac6ff8f4104fe23cc4984b519bfe26dc5a883cb1bcd2d467528b509bcf379c6858b5b09ee26dc6ff892b135e22847528b511eca25ec4bc8abf16f238cc740893318b23b147348abd16562a44726800b0bfe234c59789a1184e0d1c6448eeb1ac62a145db8a7a9bcf379c4db8dff1d4a045c5a849b7936e37fc52f8b4107de2eec7608d8496832d044db8a5f1bfe2ba45628b4114be26547124ae99bce24b45744ac594be37fc4db8ac517760fbc6c28ec18dee379c760886f16a12ba67608b50958b26dc6ff8ac51d822d445a0892d14bd2b165a08a5f15d22b124dbca5f136e2d6c27b8b9716c92eee0118153177526de4db8a6f162d38960fd8b5b09ee38945948a93029a2c046c783f7141d2c5e2d58de6936f29bc5748dff136e379c56283ef00462eec37b8d84958b22845628b5b09ee38945cb8b29168e2c5a537cdff14de38ca574cdff136e24b41f78023177621bc6c2492d8a3e10fc4bd8979125a37fc5748b5b09ee3c5c7128ac316522a4c6e6860f06262c3c4d08bbf1a260e2c1a38c891392345465489f90daa36b252fca5f1682342c6ff8a71114234e45a886d70c0636dc4928efb11412eee6ec8bba94bf342c52f8b5b09ee2e5c5b28a9912f625e4793860f17062684005814715ed3c9e54c8f2694bf342c52f8aeb16b613dc5cb8b551cd62d1c5b28e2b1706310c51a8b5094bf297c5ad84f7172e342c5b289ff167a3a0460c4a35914223cc51a893d147a37fc65f8c651b923b94497893b18aa33226e4cdc91bea38545e28b1e98cb29a46324d3992f625e4621860f1342051c69c4a5f94be39ae450897b12f237fc5ad84f7172e342c5b28e6b1c56147c2ff8307160e2e0c4d08c431b9e051c1c58b51130a32ac4878de706162ebc6b58c22975f2ebc4e989ee921f243c4868cb894bf22846ff8b5b09ee2e5c6858b5516ca38ac28f8b831b9e310c5a88a5f114224ec7548b7094bf297c4978b71146a29a46324a5f914237fc52f8a4914d22dc44768ee518aa323465f8f2f0d9e3a7252fcdff114228f449e8a3511e632e465f830b18ca2dc462a8cc9991a3cbc3678cc898cb0dec63249319262297c70180991a1a36626ffcdff114238f45d489311b0223d452f8b93164631bc7798a3519712c8e52f8b23033e24d44a289ed19a537fe5d48dff1c7931be6378d9c9b0338f45d48abf127a36044838db9114223cc5608dc51d763bcc5bb4d819c7a2ea44988a5f1b3202647014ebb94be34366868ebb12d236026e2ca3511e624c452f8b23033e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6040000020000040180011000008000040440000000040400800420000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6040000020000040180011000008000040440000000040400800420000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  exact peel_all [8,29,34,47,58,66,102,106,114,135,156,160,175,176,186,209,234,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b33,b51,b53,b57,b67,b78,b80,b87,b88,b93,b104,b117,b120,b121]) rfl
