import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 461630923525)) (leaf 48934106603603)) (.fork (leaf 130303739125805) (leaf 4243789))) (.fork (.fork (leaf 25840603766799) (leaf 54122937)) (.fork (leaf 58399683) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 53762445)) (leaf 436126442177)) (.fork (leaf 1079557465668652625655670014100) (leaf 41743278143))) (.fork (.fork (leaf 4440523) (leaf 1168690358751333830316596461656)) (.fork (leaf 80823433846787) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 72018481422339)) (leaf 693292364427837485998026178568)) (.fork (leaf 4473239) (leaf 4243813))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 72018749874179)) (.fork (leaf 47830836371463) (leaf 713101823203226734181090525200)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4260113)) (leaf 99513654485013)) (.fork (leaf 4588017) (leaf 59930430972003))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 693292364427729395758477246472)) (.fork (leaf 1010224360840251973481320841240) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 649)) (leaf 66526426865737)) (.fork (leaf 1010214688548219814063071363096) (leaf 66526963769431))) (.fork (.fork (leaf 4227393) (leaf 67626341195803)) (.fork (leaf 56908557) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 836910939368709853920291733522)) (leaf 931005867666333555936184696888)) (.fork (leaf 124805644050563) (leaf 66527500509225))) (.fork (.fork (leaf 4391269) (leaf 69825498701855)) (.fork (leaf 1119166712108040132263515553860) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 46173003905)) (leaf 4260161)) (.fork (leaf 464852542219) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 140204578889951) (leaf 673482905652448238364382052360)) (.fork (leaf 473846227747) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 473711993635)) (leaf 452368769771)) (.fork (leaf 95117218521101) (leaf 53328528793617))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4473289)) (.fork (leaf 53778831) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 58219437)) (leaf 134702322458677)) (.fork (leaf 4571573) (leaf 133))) (.fork (.fork (leaf 67626072629275) (leaf 25839664226311)) (.fork (leaf 112711552868493) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 140203907735783)) (leaf 4473241)) (.fork (leaf 131403384741935) (leaf 56335047))) (.fork (.fork (leaf 58384741) (leaf 55024167)) (.fork (leaf 792339658304644129070137081888) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 53332287234073)) (leaf 114912455172233)) (.fork (leaf 57662313) (leaf 58384765))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 35736342700049)) (.fork (leaf 105015105871919) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 458677773053)) (leaf 1148876064014398190837610709072)) (.fork (leaf 4358441) (leaf 124808731320451))) (.fork (.fork (leaf 42682916941) (leaf 4424073)) (.fork (leaf 4301323) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(endC h 49 true (by decide)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4407755)) (leaf 1143928535060736335292688089166)) (.fork (leaf 100617059377319) (leaf 35738221977645))) (.fork (.fork (leaf 4325757) (leaf 46440415236)) (.fork (leaf 4497955) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 1228113899115955198962762645616)) (leaf 55958169)) (.fork (leaf 53823291506) (leaf 66528440148023))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4342113)) (.fork (leaf 822053845287203943693542785036) (leaf 76424849481731))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4555261)) (leaf 4358525)) (.fork (leaf 44) (leaf 132506252353743))) (.fork (.fork (leaf 43756789853) (leaf 4325657)) (.fork (leaf 635) (leaf 4473305)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4276581)) (leaf 53332287332425)) (.fork (leaf 4506031) (leaf 460154348287))) (.fork (.fork (leaf 4374801) (leaf 141304224768245)) (.fork (leaf 4497955) (leaf 53328528744465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 445120127705)) (leaf 95111849811981)) (.fork (leaf 51407077454) (leaf 4276553))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 139105067180253)) (.fork (leaf 16079734143533146123) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 99509896421429)) (leaf 469282267927)) (.fork (leaf 53330676293663) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 55530505183301) (leaf 1109271653573446052925511303232)) (.fork (leaf 86322065793051) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4440501)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4571529) (leaf 451160662759))) (.fork (.fork (leaf 141304224686273) (leaf 55433817)) (.fork (leaf 4506001) (leaf 4227401)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 931005867666333557036501762104)) (leaf 30238650343447)) (.fork (leaf 29138736029701) (leaf 4211027))) (.fork (.fork (leaf 69827243728991) (leaf 55777923)) (.fork (leaf 4407759) (leaf 1138976170440675999679115264076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4571571)) (leaf 4260193)) (.fork (leaf 70927023349823) (leaf 55990941))) (.fork (.fork (leaf 132505178579145) (leaf 139104127393965)) (.fork (leaf 46734143692805) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 633)) (leaf 4399639)) (.fork (leaf 96214716899371) (leaf 4473271))) (.fork (.fork (leaf 40132468775) (leaf 66526963769417)) (.fork (leaf 615) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 140204310323383)) (leaf 4391289)) (.fork (leaf 990414902064898750246514917392) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4374809) (leaf 70926621024313)) (.fork (leaf 69827243729007) (leaf 99517816152117)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 138003542139035)) (leaf 18144022437905)) (.fork (leaf 437334549187) (leaf 48933972287513))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4358465)) (.fork (leaf 57645927) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 28] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 4342041)) (leaf 4522397)) (.fork (leaf 469013799703) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 132506789224649) (leaf 53582199)) (.fork (leaf 583) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 125909316690019)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4325729) (leaf 125906229502117))) (.fork (.fork (leaf 95111044505613) (leaf 117110136316053)) (.fork (leaf 72019286728707) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 68726792429613)) (leaf 53332555767885)) (.fork (leaf 4530727) (leaf 64328208916533))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 35737416605713)) (.fork (leaf 101716973658265) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 4587999)) (leaf 95115071070253)) (.fork (leaf 130303739076653) (leaf 134702322327605))) (.fork (.fork (leaf 4227361) (leaf 68725987057741)) (.fork (leaf 4407703) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 46734412161093)) (leaf 4440573)) (.fork (leaf 96214716899367) (leaf 39192829977))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 54680061)) (.fork (leaf 4555177) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 99517815234611)) (leaf 111610833232003)) (.fork (leaf 641) (leaf 4505987))) (.fork (.fork (leaf 44964896879) (leaf 475322802985)) (.fork (leaf 35737416605737) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 43433863536647)) (leaf 866625127531766708720460546126)) (.fork (leaf 117111747322053) (leaf 4243757))) (.fork (.fork (leaf 25841275035655) (leaf 43488321625)) (.fork (leaf 437603017411) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 140204577906811)) (leaf 132506789159081)) (.fork (leaf 1188499817268455153417153937504) (leaf 54155709))) (.fork (.fork (leaf 54663675) (leaf 4325687)) (.fork (leaf 464718308107) (leaf 141304224686305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 140200686117047)) (leaf 58384717)) (.fork (leaf 4243837) (leaf 757673105447744466510940487698))) (.fork (.fork (leaf 35737953542185) (leaf 473980461859)) (.fork (leaf 53332287348809) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 69827109511223)) (leaf 822024830477183337389646970892)) (.fork (leaf 139103322218653) (leaf 53188935))) (.fork (.fork (leaf 59930162520133) (leaf 52228882915351)) (.fork (leaf 4391241) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 125908377215173)) (leaf 4407783)) (.fork (leaf 647) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 57285435) (leaf 4268551)) (.fork (leaf 4358501) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 54499815)) (leaf 52231030431771)) (.fork (leaf 4432411) (leaf 54893079))) (.fork (.fork (leaf 96210421899303) (leaf 57731139051561)) (.fork (leaf 5014110) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 30239724216359)) (leaf 70926620958785)) (.fork (leaf 673482905652448238364382035976) (leaf 4407751))) (.fork (.fork (leaf 54696447) (leaf 89620063739907)) (.fork (leaf 4424129) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 1158785629363652716749034913876)) (leaf 127005875314855)) (.fork (leaf 4235779) (leaf 132506789404873))) (.fork (.fork (leaf 4538769) (leaf 65424633258007)) (.fork (leaf 24740152582149) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 443777786579)) (leaf 4276521)) (.fork (leaf 64328477483107) (leaf 4342033))) (.fork (.fork (leaf 118211661586583) (leaf 54335955)) (.fork (leaf 61026049810471) (leaf 30239321546759)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4243805)) (leaf 4358453)) (.fork (leaf 631) (leaf 467671458581))) (.fork (.fork (leaf 123709622493337) (leaf 46732801155093)) (.fork (leaf 4506061) (leaf 43435608825863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 96211495673871)) (leaf 52822711)) (.fork (leaf 53205321) (leaf 54483429))) (.fork (.fork (leaf 99509627953203) (leaf 31339772813337)) (.fork (leaf 4211023) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 47380054034)) (leaf 673482905652376172523805573128)) (.fork (leaf 35737416622125) (leaf 54319569))) (.fork (.fork (leaf 4571561) (leaf 742796666782183246296282071052)) (.fork (leaf 831958574674898568059919368208) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 86322064891931)) (leaf 1138976170883411369896697167948)) (.fork (leaf 575) (leaf 70925010083873))) (.fork (.fork (leaf 57728185999399) (leaf 57269049)) (.fork (leaf 85214231748619) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 871577492225609516479219892256)) (leaf 250)) (.fork (leaf 4309329) (leaf 116008879808643))) (.fork (.fork (leaf 140202833862871) (leaf 4424141)) (.fork (leaf 4227353) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 4325653)) (leaf 58006419)) (.fork (leaf 4334095) (leaf 4440565))) (.fork (.fork (leaf 55450203) (leaf 4522465)) (.fork (leaf 58384761) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4571567)) (leaf 53332287299617)) (.fork (leaf 1005271995260933923337441165334) (leaf 38521659407))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 66528440295513)) (.fork (leaf 66526426767385) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 693292363247137775041065943048)) (leaf 47833655336967)) (.fork (leaf 95115071037453) (leaf 58384657))) (.fork (.fork (leaf 94018647187587) (leaf 4522391)) (.fork (leaf 123710025162959) (leaf 4506059)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4456849)) (leaf 70926889394241)) (.fork (leaf 4260169) (leaf 679))) (.fork (.fork (leaf 7194383321030331514884) (leaf 47834057990151)) (.fork (leaf 42336231399437) (leaf 469148033815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 53331750395921)) (leaf 124808194449539)) (.fork (leaf 453979579121) (leaf 56498907))) (.fork (.fork (leaf 4506097) (leaf 69827243728959)) (.fork (leaf 655) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 18144022454287)) (leaf 141304224555201)) (.fork (leaf 57105189) (leaf 26941055115281))) (.fork (.fork (leaf 4342099) (leaf 127008828055651)) (.fork (leaf 4309265) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 121510330736797)) (leaf 639)) (.fork (leaf 55528894341157) (leaf 139105066262651))) (.fork (.fork (leaf 4456857) (leaf 767577834835439091427274276886)) (.fork (leaf 138003407855771) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 1262776220732490710621275799678)) (leaf 42336097181701)) (.fork (leaf 4325697) (leaf 226))) (.fork (.fork (leaf 55614063) (leaf 43085619283)) (.fork (leaf 99517413531813) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4563499)) (leaf 69823350956063)) (.fork (leaf 44535388905489) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 4489723) (leaf 14844816416771)) (.fork (leaf 141303419248849) (leaf 58384687)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 437468783299)) (leaf 85214231765019)) (.fork (leaf 693292364427837485998026178580) (leaf 29140078338053))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 1010224360840251973481186525208)) (.fork (leaf 139103053652125) (leaf 35738356146207))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 58039191)) (leaf 4522491)) (.fork (leaf 1049843277800734667185862017064) (leaf 4505999))) (.fork (.fork (leaf 106115288719541) (leaf 96218744414255)) (.fork (leaf 131407143526567) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 47832447000599)) (leaf 4227333)) (.fork (leaf 1228113899115946189564484649072) (leaf 85218258280459))) (.fork (.fork (leaf 120407060602907) (leaf 132505178579089)) (.fork (leaf 99509627953173) (leaf 767577834835439091427274276902))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 48933166964805)) (leaf 4309253)) (.fork (leaf 812149115309177476872504115208) (leaf 478410187567))) (.fork (.fork (leaf 28039358603267) (leaf 4456945)) (.fork (leaf 4522457) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 132506252353737)) (leaf 445254361817)) (.fork (leaf 1143928535577249675705230868558) (leaf 96210421866511))) (.fork (.fork (leaf 4292987) (leaf 14844413698051)) (.fork (leaf 940910596906454227163330347068) (leaf 4440477))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 106115557138605)) (leaf 45631544647683)) (.fork (leaf 1134023806189555049689116655690) (leaf 89619526868995))) (.fork (.fork (leaf 131404458746027) (leaf 4506089)) (.fork (leaf 665) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 30239724199943)) (leaf 4555235)) (.fork (leaf 70927023825015) (leaf 123709890863261))) (.fork (.fork (leaf 4424177) (leaf 4440451)) (.fork (leaf 645) (leaf 123709085556937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 55040553)) (leaf 4587989)) (.fork (leaf 1124119076801860423673539772486) (leaf 466194883345))) (.fork (.fork (leaf 435992208065) (leaf 132505178595473)) (.fork (leaf 140204713140347) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 87421711769627)) (leaf 53332689952847)) (.fork (leaf 128106594902153) (leaf 140203907735759))) (.fork (.fork (leaf 44535523156041) (leaf 4522493)) (.fork (leaf 68726792233005) (leaf 43431850270727))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 66524279119897)) (leaf 4210999)) (.fork (leaf 99516339658901) (leaf 55417431))) (.fork (.fork (leaf 4571523) (leaf 827006209390692394298373619726)) (.fork (leaf 1228113899115955198964373258352) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4473257)) (leaf 871577492225609516479488393296)) (.fork (leaf 931005867408065628105368862776) (leaf 4465183))) (.fork (.fork (leaf 4276601) (leaf 53401953)) (.fork (leaf 54876693) (leaf 53332287299657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(monoC true 12 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 673482905652448238364382052364)) (leaf 128104447402121)) (.fork (leaf 1252872095844639916863203786938) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 42817151055) (leaf 53331750412365)) (.fork (leaf 96218744217647) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4440525)) (leaf 53330676293649)) (.fork (leaf 53332689936415) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 17044108140551) (leaf 4538755)) (.fork (leaf 1129071441495703231432567619656) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 68727732084829)) (leaf 127008023060679)) (.fork (leaf 457201197817) (leaf 55530236715013))) (.fork (.fork (leaf 132507057856721) (leaf 4407803)) (.fork (leaf 4555201) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 1188490447982663666200514658400)) (leaf 4596271)) (.fork (leaf 99509359501333) (leaf 47782756376))) (.fork (.fork (leaf 4424109) (leaf 127008023109831)) (.fork (leaf 139100905971885) (leaf 970595771292620742025836265480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 85221748859011)) (leaf 123710025179351)) (.fork (leaf 461496689413) (leaf 140204578693311))) (.fork (.fork (leaf 4563499) (leaf 4358451)) (.fork (leaf 30238247673863) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 58384705)) (leaf 4407799)) (.fork (leaf 58022805) (leaf 54628696190))) (.fork (.fork (leaf 49796268086) (leaf 5021748)) (.fork (leaf 55401045) (leaf 131403384938543))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 69823216607263)) (leaf 4588001)) (.fork (leaf 99515801968661) (leaf 463107498759))) (.fork (.fork (leaf 96214717030447) (leaf 5218911)) (.fork (leaf 1059748007188411278803332268172) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 103916265447477)) (leaf 599)) (.fork (leaf 135801968418967) (leaf 4538781))) (.fork (.fork (leaf 4325683) (leaf 56711925)) (.fork (leaf 29140078370853) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 140204578889967)) (leaf 40669405231)) (.fork (leaf 623) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 4424193) (leaf 1084509830362490931463398277174)) (.fork (leaf 53959077) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 464584073995)) (leaf 461765157637)) (.fork (leaf 66526426865689) (leaf 5014111))) (.fork (.fork (leaf 122) (leaf 172)) (.fork (leaf 54532587) (leaf 134702859460661))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 141304358904033)) (leaf 439079592649)) (.fork (leaf 4473267) (leaf 437737251523))) (.fork (.fork (leaf 54352341) (leaf 121510062301261)) (.fork (leaf 4432411) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 106115288703129)) (leaf 1049843277800734667185996464168)) (.fork (leaf 123709085556881) (leaf 50467438656))) (.fork (.fork (leaf 31339772813353) (leaf 53746059)) (.fork (leaf 141304358985975) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 56875785)) (leaf 53331750412361)) (.fork (leaf 58203051) (leaf 112711552966797))) (.fork (.fork (leaf 51809779796) (leaf 792339655980340863884071403552)) (.fork (leaf 4424105) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4309255)) (leaf 101717107974313)) (.fork (leaf 4473319) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 66526426882073) (leaf 123709890961617)) (.fork (leaf 132507192074449) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 135804250415303)) (leaf 51944013910)) (.fork (leaf 140204578660475) (leaf 4260217))) (.fork (.fork (leaf 4407775) (leaf 15976151900248694787)) (.fork (leaf 35737953558581) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 55531042086981)) (leaf 4210991)) (.fork (leaf 123709622509721) (leaf 4292961))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 1158778375661147563935220793428)) (.fork (leaf 52229017165851) (leaf 822053844696854088489839919116))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4538831)) (leaf 4440531)) (.fork (leaf 47834058006599) (leaf 4571545))) (.fork (.fork (leaf 52232104534087) (leaf 4473301)) (.fork (leaf 458543538941) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4465183)) (leaf 39035280089091)) (.fork (leaf 4571549) (leaf 57252663))) (.fork (.fork (leaf 450892194535) (leaf 57731139264581)) (.fork (leaf 56531679) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 5021876)) (leaf 53332690018385)) (.fork (leaf 53795217) (leaf 95110776053773))) (.fork (.fork (leaf 16079800114231795843) (leaf 41877512257)) (.fork (leaf 101716973494325) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 7129)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4243811) (leaf 58384719))) (.fork (.fork (leaf 53017886822) (leaf 106115691389111)) (.fork (leaf 53331750395977) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 577)) (leaf 45501833335)) (.fork (leaf 444985893593) (leaf 106115288703145))) (.fork (.fork (leaf 58384681) (leaf 463241732871)) (.fork (leaf 55073325) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 110512261243017)) (leaf 105015105904687)) (.fork (leaf 4211071) (leaf 43354087511))) (.fork (.fork (leaf 138003407790235) (leaf 26941189365777)) (.fork (leaf 767577834835439090877182820374) (leaf 45099130993))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 124806046703747)) (leaf 58384685)) (.fork (leaf 137997233119323) (leaf 4456929))) (.fork (.fork (leaf 128108608430249) (leaf 476799378221)) (.fork (leaf 52883652708) (leaf 861672761804897222335639683100)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 56924943)) (leaf 4424093)) (.fork (leaf 68727597867061) (leaf 26941189365801))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4374825)) (.fork (leaf 68725718556749) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 15971647750865510403)) (leaf 57088803)) (.fork (leaf 123709622509781) (leaf 127005875364007))) (.fork (.fork (leaf 69826438094895) (leaf 1138976170883411369896696709196)) (.fork (leaf 101716972740661) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 54843921)) (leaf 985462536780692576485103419406)) (.fork (leaf 443643552467) (leaf 141304358985967))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 452771472107)) (.fork (leaf 134705007239381) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 812149115899509319876720754696)) (leaf 955748349207967563039883952259)) (.fork (leaf 34636696870935) (leaf 470624609051))) (.fork (.fork (leaf 476933612333) (leaf 812149115899509319876720771140)) (.fork (leaf 871577492225609516479488393248) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 53975463)) (leaf 4596271)) (.fork (leaf 4588027) (leaf 69825498701903))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 99513654485043)) (.fork (leaf 457066963705) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 990414902064898750246649167888)) (leaf 61026049810447)) (.fork (leaf 4276505) (leaf 134702322065461))) (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 732911280207620468745741565960)) (.fork (leaf 841863304062539150880236142612) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4309321)) (leaf 53942691)) (.fork (leaf 31339638497305) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 35738356211743) (leaf 4243715)) (.fork (leaf 128106595147913) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 643)) (leaf 629)) (.fork (leaf 50601672770) (leaf 51272843340))) (.fork (.fork (leaf 139104664330421) (leaf 85221614641283)) (.fork (leaf 68727329169461) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 841863304062557166928214392852)) (leaf 56138415)) (.fork (leaf 132505178595533) (leaf 4571565))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 110512261177481)) (.fork (leaf 46732801122309) (leaf 16084304263614980227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 2163392811492445440261135065858036871672676356)) (leaf 98)) (.fork (leaf 1119166711812874212685653246020) (leaf 128107668906121))) (.fork (.fork (leaf 53598585) (leaf 4440493)) (.fork (leaf 70927023611969) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 57629541)) (leaf 141303419347153)) (.fork (leaf 53008689) (leaf 4334095))) (.fork (.fork (leaf 48453926946) (leaf 132507191861423)) (.fork (leaf 132507057627309) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 117110136348821)) (leaf 43432789811215)) (.fork (leaf 1183538385630951721292142985310) (leaf 4424081))) (.fork (.fork (leaf 4407727) (leaf 4506085)) (.fork (leaf 55530505150469) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 732911281978543932467369508872)) (leaf 56892171)) (.fork (leaf 464449839883) (leaf 132506252353681))) (.fork (.fork (leaf 4440533) (leaf 4506087)) (.fork (leaf 54303183) (leaf 4292897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 139104664461493)) (leaf 56171187)) (.fork (leaf 106115691372719) (leaf 57730333745223))) (.fork (.fork (leaf 4260137) (leaf 1129071441495734758279361364040)) (.fork (leaf 48856629288) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 70927023824991)) (leaf 58383297)) (.fork (leaf 4489725) (leaf 55810695))) (.fork (.fork (leaf 134702591025205) (leaf 467805692693)) (.fork (leaf 4522421) (leaf 4522495))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 53331750412305)) (leaf 114912724066449)) (.fork (leaf 127008828317795) (leaf 734096635537178628))) (.fork (.fork (leaf 70927023808577) (leaf 4506063)) (.fork (leaf 4424149) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 585)) (leaf 123709890928845)) (.fork (leaf 110511187435657) (leaf 131404458745903))) (.fork (.fork (leaf 107211712913411) (leaf 47245819920)) (.fork (leaf 827006209981051255601953816590) (leaf 454113813233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 70927023808609)) (leaf 35736342749201)) (.fork (leaf 822053845287203943693542834188) (leaf 114912858316945))) (.fork (.fork (leaf 107213323526147) (leaf 970605442699177659059233914888)) (.fork (leaf 4424181) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4374849)) (leaf 140200686117039)) (.fork (leaf 56187573) (leaf 4456911))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 18144022437911)) (.fork (leaf 58384647) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 128107668906183)) (leaf 4530727)) (.fork (leaf 99509896388629) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 4587983) (leaf 1064700371882249584611865968782)) (.fork (leaf 458812007165) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 657)) (leaf 841863303177095435342177665044)) (.fork (leaf 58384693) (leaf 452637237995))) (.fork (.fork (leaf 53565813) (leaf 69827109511255)) (.fork (leaf 54494462076) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1109271653573455062323789299776)) (leaf 4555181)) (.fork (leaf 141304358985951) (leaf 57826173))) (.fork (.fork (leaf 42145980485) (leaf 4571535)) (.fork (leaf 130) (leaf 4211039)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 141303419248833)) (leaf 653)) (.fork (leaf 25840603750407) (leaf 99513654517813))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 124805778268291)) (.fork (leaf 141304358772929) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 119311441272983)) (leaf 454248047345)) (.fork (leaf 70926889607261) (leaf 95119232573485))) (.fork (.fork (leaf 53926305) (leaf 55827081)) (.fork (leaf 970605443289509498214958530568) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 4506065)) (leaf 85218258313243)) (.fork (leaf 4538777) (leaf 34638307647519))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 42414448713)) (.fork (leaf 132507192058031) (leaf 21442020302851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 127005338443943)) (leaf 98416693764227)) (.fork (leaf 42334217707533) (leaf 4227345))) (.fork (.fork (leaf 470893077275) (leaf 455590388467)) (.fork (leaf 4522463) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4506057)) (leaf 123709622509769)) (.fork (leaf 4374789) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 990414902064898750246649135120)) (.fork (leaf 80814775779332) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 53025075)) (leaf 35737953542169)) (.fork (leaf 4587981) (leaf 4456873))) (.fork (.fork (leaf 56367819) (leaf 435857973953)) (.fork (leaf 121506572230797) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 70926889590881)) (leaf 55056939)) (.fork (leaf 114908697059465) (leaf 4243797))) (.fork (.fork (leaf 17043571204103) (leaf 66524279119913)) (.fork (leaf 58186665) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 34636696870927)) (leaf 443509318355)) (.fork (leaf 1242966761957119472988094644342) (leaf 44025258081))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 125909315919971)) (.fork (leaf 935920755438411884356153589818) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 66528305913909)) (leaf 48933703852103)) (.fork (leaf 66527500738601) (leaf 4538829))) (.fork (.fork (leaf 57056031) (leaf 460288582399)) (.fork (leaf 434515632827) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4268551)) (leaf 1158785629363639204299945443412)) (.fork (leaf 58384725) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 70925010280529) (leaf 141304358985919)) (.fork (leaf 455456154355) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 4489665)) (leaf 96218475782191)) (.fork (leaf 4210951) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 56548065) (leaf 58384695)) (.fork (leaf 1168690358493065901385463300184) (leaf 53221707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(endC h 26 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 457335431929)) (leaf 105015105675311)) (.fork (leaf 4473321) (leaf 131403384971311))) (.fork (.fork (leaf 141304358510783) (leaf 470758843163)) (.fork (leaf 4210975) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 137997098901595)) (leaf 114912858317001)) (.fork (leaf 44535523123217) (leaf 4260121))) (.fork (.fork (leaf 4571585) (leaf 4424117)) (.fork (leaf 4210967) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4366867)) (leaf 46843117578)) (.fork (leaf 140203907735727) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 48934106603593) (leaf 56351433)) (.fork (leaf 35738356211759) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4473333)) (leaf 4571537)) (.fork (leaf 52212482138) (leaf 432904823479))) (.fork (.fork (leaf 67626206978075) (leaf 18144022454295)) (.fork (leaf 4505993) (leaf 58384671))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 58384737)) (leaf 69827243532351)) (.fork (leaf 132506789404841) (leaf 4456897))) (.fork (.fork (leaf 53330676293657) (leaf 4301323)) (.fork (leaf 4243835) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 56515293)) (leaf 134705544077493)) (.fork (leaf 439213826761) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 4588021) (leaf 4235779)) (.fork (leaf 812149115899509316028228730888) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4456841)) (leaf 4424157)) (.fork (leaf 14844279480323) (leaf 69825364353055))) (.fork (.fork (leaf 52228882915343) (leaf 38655893521)) (.fork (leaf 123709622493385) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 58384767)) (leaf 671)) (.fork (leaf 4473335) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 58384665) (leaf 66528306044981)) (.fork (leaf 132505178546321) (leaf 4555241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc343b04b0b896e05c2584c8210af12c1e12286aa960b0f740554b0390f61732580c2b90e152bfe226810295fb0dc40224afb915217da57cc2e50e712bde23d813695eb1fac2a54af384261a02578c3a900e92bbe06b879495db138c0d44aeb91ce18e2574c3190ed92b9e415857e95cb095435a4ae3897e28ba570c17b145d2b7e4138a2e95bb18441034adb8c220e8256cca2f0786164a56bca2f0112164a4efc9df145d2b561ac8a2e95a7234c5174ad18c5628ba567c75f145d2b362598a2e959705b45174ac9850228ba563ca2f0db228c2562ca2f082228c2561ca2f0f2628c2560ca2f034e28c255fca2f069628c255eca2f002628c255dca2f11c628c255cca2f0ed228c255bca2f0d32164a55aca2f079a164a559c847145d2ac62cc8a2e955f09f45174aad8c221f0a555c6110a2d2aa63088376954f184422d8336954b19645184aa386f628c2550c04914612a7e4578a30953b17fc5184a9b85d628c254cca31006209c254bca310c6209c254ac87d14612a4e2e78a3095230aec5184a8f8e1a28c2546c44f14612a2e0828a3095131efc5184a878a2a28c2542c1d314612a0e1b98a30950328bc31d8a3094ff28bc18d8a3094fb1dbc5184a7b946213045174a799462095c5174a7794621adc5174a75945e0fb45184a73946222245174a719462176c5174a6f94620b0c5174a6d946222e45174a6b946209341384a6994621ab4138494d929a28c2533ca3104c628ba532c3fb1461298e2f28a3094c30b245184a5f8c2206c252ec5c9096213ec34882230f5204cc3ae87cf07b601ba52dca37020d2966382827a94af0e741eb4a558022294e1988490944f289c28282b0949f12ec4408519115a28b2528c7b90bc6131c524851f07d2294451389f7148e0b7c1fc82b10642141420d8251021e293a528c2a306c20ac2527c489039529263cf89f7149129364fc8a4b8f3e29263fa81ca948f288c4658987130a08cc0ad861d1451240e415857f04d1241e42789071202240c3eb845f00f21052483ca210f32036c36f80790fae241c22f4a45925e12ec4408519145a22b410a8079138a117a51fc5d303ae290e39f8215109e29045218903120e28fa521ca43050e1a1439f82e9042a225403c89a108bd290e06d84150f32288448087d6948324144848a3f94421f5c51ec6df0f3128ee151836107d128e60fb86d2946f0f8418980ef0d2a231429c80c3107a03543c84a338f3e15543fa86e5146528d61d7845e94670dac4f881ca945f212c5174a318b4628be34983c4945b24b44e1889494570f5c4c186a294530f5c50286a2944f21b4512c8111447232c1804a218c2214c250fc62309a928763ac84d49437058426a4a199026135250bc56f09a9285611b84d494271a6c26a4a1187a61352507c50909a928362f884d49417080c26a4a0989aa09cc0c94a0789aa1e340c94a0589aa0cf40c94a038a52164a500c3870b2527fe029859293fb0db436649fb8c8a1b324fcc6cd0b1a101a4fbc6cd04ce101a4fac6cd0182101a4f9c6cd1132101a4f8c6cd0e46101a4f7c4d5035603224f6c4d5069a03224f5c4d5002e03224f4c4d511d203224f3c6cd0da20cda4f2c6cd081a0cda4f1c6cd01a20cda4f0c6cd0f1e0cda4efc85d0b2527761b1859293b7164c01b827093b3164c16c827093af164c100827093ab164c33b827093a70cdc04a86cc93a30cdc43586cc939f0cdc2db86cc939b0cdc15086cc93970d3c06449c9803603224e3c0c903da1e224e2c0c907121e224e1c0c900aa1e224e0c0c9117a1e224dfc0c90daa0cda4dec0c9081e0cda4ddc0c901a60cda4dcc6330b2526de1888592936b1d8c2c949b3866e12e406449b1866e05d406449af866e208c06449ad866e15ec06449ab866e045c00049a9866e1f4400049a7866e149400049a5866e079c00049a3866e197400049a1866e0e04000499f887e064a4cec50d0325266e0e4819293330da40c949978076064a4cac8a70325264e16e81929323210c0c9498f84ee064a4c6c19311f213524c5c1930c9a13524c4c32f0325261e0c9826b09a926160c9889f09a9260e0c9872b09a926061de827092ff0204138497d90b209c24bdc185080d25e62c5840692ef099420349758d82101a4b9c4070a5e1b324b8c1f3080d25be0c981110f1125b60c987cd0f1125ae0c985210f1125a60c981df0f11259e2ac827092cb1a341384963877209c24b0c5ab04e1257e14a827092bb1bac138495b84e201ac2c949598b2a09c24abc27104ea164a4aac2710812164a4a9c27109b2164a4a8c2710332164a4a7c2710c96164a4a6c3e304e1252e2628788929305fc3c44947905e1e224a2c5850f11250e12d878892830fcc3c4493f816e1e2249ec88d0f1124ee2ef878892731e2403f80c8926f1e2442a80c8926b1e2437680c892671e2407280c892631e2427b80c8925f1e241aa80c8925b1e2401380c892571e2425680c892531e2422e8000924f1e2408e8000924b1e243ea800092471e242968000924309c41708592923f1fa4138491d841e09c248dc3a504e12466000859d0f11245e000827f0f112456245800092271fdc0004911803e0002487c0010f620cda486c1c10001242e000872f066d242600087e1066d241e0008541066d24160008399066d240e0008069066d24060008841066d) (q (ReplayFast.packedGroup 6 0x2dce051869116e5315657f89e313ca0a72629c44114ea170261bcaef186d2cde5008b3698a3011c240813d146a0de444a4a498aaa106c19080bb03de053c14b802b0aee1eec38286a704f618a45248c4f884e131c2af85e30715313606d84150f321f5c4808a2096432c84625ca3b1645292e4d589f917de09ec19080ff0d4e18a4213855f0716178c1fc84c705be27b45254c498d0e0e32623c50f041928a64b98aef14d2231c093886f0f42190452f8a7b0efd291e21a896912da26144c38a47145216e4137809f153e065a562cac50ac92f061588bc1149131164ef8af50ef92c965238b250561310e0e6854898832d7c0c34c3f80ca29dc3a84a2b9412281c511c23314462c745154c3d95ce0404370874c98772ddc3c84c3988ae0d22597cb2f0f0d30de39e8a40986b2bbc39e8c2698532bd454b8c2898671c042cb80f89863002c12c810d185930be4dc8ad7126e1b84274803f0d861b7455781ac985b2c54500825f00fa22c2615cb151402097c42988b098531e6c5468532984f2ad43c38b2f1205309660d8b3112052d2e1a18b4b1205308e57389610a220542610c7e70da5307e11985b8983b277c2c4811f0ef9306e4f089e303d130660a98864982f2bd44ef88ef0f96132c37388b097332bd44ef877c94b30b7c5d081ef029e0a5c01585770f7629643538a51173128ee50283d714760ac260ac38d0d0e0b325a8caf513be22dc5a88be298272bd44ef849700fa097c26588b118232dac00549bf8f9e2ac4199864f00060ce4162888b04b220b406581c70e9602e45c5808503d22c0c0b289be93db1ee428f89ed07d12e8e1fe8ba3064d303e35380fe981b0d4c05349ed941227b2605cab10f9e16b24f6c9ed13061a8c1588b1d18130d8411982a2980f2a8c47d4c03894e300a602c435079e300e2b5875514552ffe3dc89f717fe06ba600cafd03d52de63fa8b7897ff0ac447081cb110e2ff632d821897f710c41044bf98d22039a519ca33098d2fde152800713112fd63cf84c697e727844f1865e97ab018c5ea4bf1960a0cea5f7c9f908362dfc0e54bed960a23ea5f5c4c3033d2fa623b86d297ab2ad42c384f917aa01325f3ca49098d2f962af86f104112e9e5d387b897c722dc24c4b5196a216225f0c7910dae133a5efc09f07ae288c2dc4b8f8abe109c314824300de028c468867b0eba1ea44008b8f0266142c13c83f101622f5a5eeca4d098d2f6e21a86a30eaa0f3a5ecc4a704660a8c1b082b09787106c5e18554977f2c842aa841b0642178c1fc84c705be1e7c5df868a97af11544ed810896ef13845bb4b7583162dd25cfcb9f0039293e1158a4e97432e841304a27944e169a5bfcb7f09112f565a9826c9453129c5144bd3910e23841584bd184f62f3e287867c979b0cc42854bcb95aa16b43c38bc98e962f1e22b8002978b2c3c3168995036d2f0e15887b917830d845d34bbf940e0f5c15887b90ad6196c21a88e1110d2ef63ae83da94bb29743614bbb81722ee60918338976f2c0c4df4bb58826158c0e84bb3866217825d8c43514530f3c2b5875514512ebe57e866096432c8415849ed93da0ac25d6c493084d2e4e3148b92975709644474ba98cb61a2a5d3c3e90a3d2d5e527822b118a14e45ab80c296ab2d5441e4ba595b21ed2520cab514812e8e0928061101128c65788a30945f224c45f499f9336267c518c3ab0d0628c408a8a2e974323ac5cfc28d144f05145bfcb7f144e09425c7c0a30eba2e3c3d44b9d8c521a9a5cdc3e106260a6c5c3cb870ac92e66314838b172f157c2134b6d96da17825caca4b0ef200fa5c9c24300dd28961b08a25013d2e464168714971f157c4008427026618a45c5824304f201ba5c6c4c30c152e2e4528ac70be52e263628724970f01843c881250dae133c1fe4ac587fa049403049ed940e0f5c51dc7b9144628ec28f49bf937e279c4f6819a95872b0c56289dc970b03844194b838d2a030c29c88c497031b942634b7f821e1ee25bec14706a60c925bdc1c313b92de6070836a96ef16445bac89b03f218541e38a4e96e71ea43ae4b71898606525b7cb350c7d2db619887ca96d7115c0864b69956a063a5b3c22716cb1e440d186d70f092d7e5af89010fae1054522842f0d2a231429c80c3107a03543c84b6393160e725b0c151127a08925afca210f32036c522842f0d2a231429c80c3107a03543c84b5d947e22525adcab303592d6634a8791118a035429c883d01852d5e41e8b5581aa1e42597cb2f11f92d4e5a487ca96a30d0c09187d8969f2c543fc85871161290656a8786946b242c51a8a40969b26944834b4b905a06925a4c33111f92d1e4db89e513c220ec59d87c8968b1bf44414b43821a115c29a4b41835a1e74445866b09312cfe1a983c8967b20b41a14b3b91061bf447a4b398986137a59bc5ed0e252cd637e81c6966719ac3ec888b105a1e741a181ad157e1622598c5e1165f0cc40084b2d91fa0cc44774b2b9102146251fc8ad0429293e2808a4f0f5e05dc51f4a4f949e061c10a8b299346241a593c3d70562288c592c2a306c12c8e58e86a2964308cc151836107d2147c3dc4b1f886a15ac1eb4b1d91961872511ca2302b52896512809694871f145214b1b8c22201a58cc08d10c12c5e37a842a962b03ac3d54b1389fe06e2588c35d005d2c3e46b862e961b) (ReplayFast.packedGroup 6 0x172425884fb010e183463b82df058e20cc5ff8435144616e41518bc1098e224c45f86910f521d7405181cd0fce1de401f8c8518fe28e44e58b0b0a920f3c1998c4d148a2d3410a89a9134a29744d580a3039a15246268a45169a08544d489a5094e2c74451883f0d461e440c3842f1736041c6288a2d115a114c5ad4a5d8ad60f5c4c186a30f221d5436b81ff1146061c2178b9b0d2a041c4628c51145a14e445680c308a61e1452e8af5158620dc56985cb0d86068c04f80dd099201ec6294a5d8f222a64369828914ba179c4af85490dae1a54462853901861e1402e8c69151a2a0c36181a3046230da52ec28912ce1eb41c84b5b8b422d6c5618ad30d86027c06e807b06b52d6e2d089ab1882028c0e687e70cfa010c1ed86d3152e0a24216839106b600b4334896716121ff45808c690bce01bc2fd8c2495872bd42c44a399472233c04f4a3987ae15ac58e86a3102e027a63fcc7f1356310433e80430b9212c427d80870c1a271c63b82df058e1ee451182a317821de401f883317fe16e451c8bff086a2c742b583d7119e027a51cc6a3102e027a63fc9ab188219f402185c9096213ec043860d138e31dc16f82c70f72288c1518bc10ef200fc2638893117e1a443d4875d01460c2c111883317fe10d45058543058a0d9c2ea84eb18fa31fc51c89ab039a15245ff843515ae24dc5a68215135226944c183d70ad6129c41f81871736041c62885a1145a320445685e708a626d40d68ac312562d6a561caaf02661b0c06e80e306b528e63518b1d14ae15ac4c083d6966f27944f08b3694af0f3c4f389e1163a1d542b5865107ae2a645b18a81154604cc559846e990b2c644d58c410cfa010c2e484b109f6021c30689c718ee0b7c16387b914460a8c5e08779007e131c44988bf0d221ea43ae80a3039a15241ed830b044620cc5ff85b9086a282c2a182c506ce175438e84eb15ae24dc5a68215135226946428b191356310433e80430b9212c427d80870c1a271c63b82df058e1ee451182a317821de401f84c7112622fc34887a90eba0f6c051822310662ffc2dc8435079e282c2a182c508fe175438e864713ca278458589cb14ae27244e58b0b163226ac620867d0086172425884fb010e18344e38c7705be0b1c3dc8a2305462f043bc803f098e224c45f86910f521d7405181cd0a920c2c073883317fe16e421a8a0b0fc6222c34b8543058a044c1b38325038631345228b4d042a279c4f289e313c22c14426867b14720f5c2b584a7163a20fc47f86a3030e10bc5cd8695118a218c2d08a2d0a7222b4061845315862c2427e835b0796037452e4ac38e662b040f0809f188a12ac373841f16ce2b0c44284870dfe046c5fd4a57826604ec5008a5714022c2c58c81cd0a922ffc21a8b4d042a27944f089ab135226944c183d70ad6129c41f81871736041c62885a1145a22b42298c7b16162c642a98c79161213f41ad83cb101a037403785e70d861c3c4814c7b8f922c040948c7b09f9295e3518b1d0eaa15ac41f865107ae2a645518a5713021f24580812900de13c427e89410c59321663e8c7f190a26ac620867d0086172425884fb010e18344e38c7705be0b1c41987b914460a8c5ff8435163a15ac1eb81871782131c44988bf0d221ea43ae80a3039a15245a68215145a22b45cd8453134a26a40838c5115320f3c3aa865111462c643f387790b72282c2a182c50baa13ac4f289e1147226e450081db0e2626042f68b5714ae179c3698a77185e259c02e4c858d46260c1eb856b094e20fc0c38b9b020e31442d08a2d115a114c64085e7136a321406e8c82990b2c644f389e1005a0d6c5808b0918f22e2c0994c83835a2abc3614c818dc220340164c7f9356310433e80430b9212c427d80870c1a271c63b82df058e1ee451182a317821de401f84c7112622fc34887a90eba028c0e68549044620cc5ff84351416150c162836709d62b5c49b8b4d13ce27844d489a50bb21d0c22c83d7026615ac5c58ab3094e2c74584883f0d46061c5cd810718a2168446a86e1035a26d42f34c7d93ca278433d89b91402076a63dc4f100dd31e658c8c790f4a027a63cc9e313c213f41ad83cb101a037403781e90bce0b9c3614a399356310433e80430b92271c63b82df0f72288c1518bc1098e224c45f86910f520c2c33d8b190eba028c0e687e7096213ec043860d058e1de44198bff0b7210d41e78983153226043518b1d0eaa15ac451865116ae295c3698a7712be28e449f805c98ef26ac4c283d7188219f402185c9096213ec043860d130e1a8c63b8b1d106615ac21a8bfe98ef271c163893105bd2cbe5778ab515ce2cbc3c14b5796322a6445b809f007e2a6c2ec8b62946f268c4838215134e225445689cf146e2d5c229832714821b0a63acae700221f2c2c78291009931ce2cd832a98e3261c4c28b2098df2bc43f64c6d95d60882632c97314d229dc6324c4f952e03b44af81f6949726ac13d8a4b01fe26144c386a7189e2c845264c4f989e18a25bac0d516e931ae5c881a498d31a544628539018620f406a85490fce1b5c36984cf15162e8a633c8ad0a9d31963bf8a750342297c254828e98c721bc33c895898c311941e8872103ee24fc02e4c5f8a7e119262ecaf10a99316e34887a898b325340fd4c5795262a3c19386d30fce2d5a512ca250561))) (q (ReplayFast.packedGroup 6 0x367e26d82111591367626d86fb13b9366e26d817d154d366626d85369b2f136c1244d9589b622d2651c3530046328a6c9c3530a86282a6c8c353088a03ea6c7c353094536361a981729b170d4c4184d8986a618926c3c35307b132b62df82ab195936162df871f12e132d62df831f1969360e2df82ef0e8936062df87369aff16fc18a4d7d8b7e1f4a6bdc5bf073d35e62df86c89aef16fc23e4d758b7e13ca4c4c545067e26226b9c545059625c26b8c545002a29f26b7c5450b7624326b6c545040a2d8a6b5c5450f42297a6b4c54511c9359e2a286ce9acb15143004d638d86092c15f4d618d860f842294a438d8622045214c4d912a179c1bc813c98cf22542f38c671899357e37e87e31415357637e88491591356e37e850713b9356637e85dd154d355e37e873a9aab1bf42054d538dfa06026a8c73516c5353e0988b629a9b19445b14d4b819a26226a4c19d1311351e16b8a7c92b311ac4ac4d45803232d26a1c7df196935061cb87449a7f13b452f4d3d80ce297a69dc7a7194534e60968a0a9a6f0b6c5054d3588da282a699c59f159134c61d38ac89a5f1ecc4ee4d2d8b062a9a695c1af106534a63ae80a29a4f03bc1894d2587c2041a527c8c5149d28862408a2098cb1fbc510c3af144131d658a8c74984b2bec6124a2998ca28a25eacaef17a9305e58a8c16992b2bbc64a4c81961e32025f1cb0f17c52d1e5738b4698672bac6194b6195ce2d82605caeb1815301e5828c069a472c140024d2196120fba68fcb151161347658a86029a372c541be4d19961e017a68bcb0f05f1345657f829c9a272bfc2184d1195d621d2687cae710753436573858e9a172b9c3c14d0994ce1afa683cb0107293416573874c95e32bc42894d0395d61c02680cb0508dd33fe56b81ac99fb2c143994cfb960a04ba67ccb0f0c2533de587874e99eb2bac1e04cf395d60212678cb0f093133be58788c299db2bec1c14ceb95f607a2674caeb0b59339e57d852699cb274c0594ce395e204e2670cb090b01337e58788d499bb2bac07c4cdb95d60ab266ccb0f036d335e58784fc99ab2c3c1ad4cd3960a065a668cafb0105333e57d83be999b2bec42d4ccb95f60872664ca810ecd331e57f83e6998b2c3c3164cc3961e00b2660cae7044932fe58084d0997b2bec2ad4cbb95f61a3a65cc9730efd32de5738802996b24e43b94cb395ce1252658cae70ac132be5738150995b263437f4cab95fe15f2654caff0d652ade55b8070994f2bec32f4ca5962a0132651c98d1199323654b8c8c9587277c5614c4f95ea313a62bca4b18ad291e5828a4698b32bbc62c4bf395f62fca60dcafb1835307657a8c1c933f2bc44cf4a4195de29025c5cb051715297e5348a5e96c72a645b14c5395d6314a650cb050f1629ec26b4c0398060e3a64fcafb0796062442d4c9d93be2b4c5614c9b962a0bb264ccb11118d325e57f88790fca06f42be4c95929a2a444634c93826620043d44c9188ae159a647c8390761323657a805d045214ca59dcb3b17ad322e58886ee99132bc43844c878bda26dc4814c8395e21122617cae707660a442c74a4d94021f225f7cbef0642178c1fc84c705be27b45264b5791de31e619886a898f70d5c1214bfb8f5a257c6144c6988e61ea4331869096b7270c4e28903184a28b63238c51954e0d4c38d4b7995fe03c2626c2871899306636287250726306252bc02b121f0a5c515c14f178707bc5d0cba101760c845e182a31456106c487855496ef2ddc3c84c7f86420fe263ec60d163b021c5cdc4fb14b312c461dc5c9147f28fc1d18c3a949304d45e7cbcf149231c452c490f98e20b7a5e7c9ed149128fe021867d06de28fa5afcb5f0cfa143c4d4827a948b29145e74b5f96be2f3e4d38186947f310413d49a5934a2f3c51f49a5934a09ea51eca3d148b31342178a44947f2d7c51ec9a3030d288651e8a20990b321451f890f120d32164858c03112931064d58c409807300c64280c90ff60cda642cc850f121d6c0644c858002206c19b4c03980632140008573066d32163c483090191300e064814b066d2ffe2b882350e4e31de4ae8aef129a2094542853a97832c4438c86ee946b2d3410a89a9134a17f445687ef146a2252511c7b914460a8c5e084c71356310433e80430b9212c427d80870c1a271c5058543058a31dc16f82c710662ffc21a8893117e1a443d4875d0146300c6428b9b025607342a487910dae133c1fe812500c229744048695118a14e4061878515ea0c9456b88b7158620dc53f8ad1064e089c0d1894d12ba209429d4b9b990a26ac620867d0086172425884fb010e18344e38c7705be0b1c4198bff086a300c328833511461ee451182a31782131c44988bf0d221ea43ae80a3039a1f9c1ed830b044616e45058543058a0d9c2ea86d3173626ac62081cd0fce1b4c5ff84350f722c742b583d705620d841f4851f18fa009404f4c7d97fe10d458e856b07ae2a5c63e86dd18fe260433d4c7d97fe10d458e856b07ae27dc4f989e713c231f44c08a5713220fac0998b8b013e2c241bf8a8f094201bc0e5870316f12e6e3518b9b135631043f386d302ce027a5cdcc4f151e027a52ecc4d148a26ac217818694732a7c14984a098ff2c2c06c8b63154604ca601cc03079d321656b89c71416150c16283250f7226ac620867d0086) (q (ReplayFast.packedGroup 6 0x39a45e989cd139e274420b8dd51ad2129c4978957129e248448e891b187631943d681011d263a0c7478d75140a280c5ed8d2f1ab62d2428e8b13122623746c28cb516ea2a744cd8acd1d322322589c1b502362c4c17d8bf896272c4c4cc8d85153a3a5c6524e8f963e399454d8b0b1d1e35845578a371c5e193a51bcad5139e28dc6f788ab162232c45de84a10ea610847054e9f859a31240808d049d3b1eb420b8e029d372a2c6ff49bf84f226fa74ccb111bdd3a5e58888c89d2b2d545c18b2b1bd224c463e8e6917a6129c60f4e9382f237fa748cdcb1c453a3e6b48101125a3a346588d0514c2298c48e8c651c16060c0548c529d1b24b46828d111236060c6324e8b939e21fc3278df31bde0af45554e87972e34a46f28e871cfe324a744c8a302562a2c6fe809d1bfd3a1e5cb8d291bca003c6494e8582f2350255bc90512122ada63ec9c718f93a0e5aa8a4e9d032a947154e7f923e299469e4bef8bc62fbc6388bdc997734a462d838b1bce2e5c6498be51bca2e4c41c81bd041632ea73ec08f1a1d30162538c049cf7378c5c24e799ce203746b04e7793f239d65bf8de09a47348c6038401160539ce5d38b5517b2293c0958c769ce3349c737cb55170539466428e51120a242455b4e6d979e27e46f14e6b94762e9c0128a249cd334ac4fc8bfc9ccf24c463e4e659146129c6d58b1f183e009454d8d509cc7004452986471b0e398655789c11cbf31b470b8e5a9cbb2ea4724ce4917a52b8e571806d09ce33ea726c96f12d239346f24e5b955e33a24d0c9a1164d2e1e2a48b869cb3261c4c28e57983e2f7c4d0ca05164539464d38e5098cf319c4d085e70bfa04f24d0c9a1120d3956525854917c1394e55789b9148230d432785531c5d39465ae8b289c9f2b446f94e1790ee385a726c14112ae1fca725cad10462089c6f98b2d188939264c38985094e2ec2723c9c513862d744834b05936e185c48149bf95f62c144df4b41926e2b5c5a04a2180b6117c3eb88950bce092c388865314412f2e5778ab517952cce57a89df16652c6e02d8b1a985315445738967185230543a64c2795de309a5a8cb0f16a1319602d845f0fae22541bc8c649c8b016c22f87d70bce011c5104c3595aa30d2721ca9715ea0d7c2994c13962a304a5a7c9ff169d32e65358687001a32e2720ca6b0a7e23c465c4ba59316048c4388ba49c7f0cc446f8cc89c7b29ac42f8345197138ee536885f0a46181271cc4db1052339267fc93709b60a2c67f4e3794da16fc02786049c6b29ac2a28641197138ce4c586fd08722e92718c6fd0c6a3322717c9370dfa1e7467f4e2d94d6068465c4e2b94d6064465c4e2994da078c3024d09924620d46844e2793160a9c5d24e259316026c5d24e23931616f45d24e21837e332270fc0351991387649b86e319fd386e49b80df19fd386649b841919fd28e654a8a3898571ca461549bb93762ba415a4e1793762ba407e4e15962e08ba709cb1702b1384657c89e30479383e4a68aef0cdd38364a68aef118d27ae58689eb01592ebe4b78bae980325bc6004e0b92d22c2c3b54e09961a25ac23c492595d224940674e07952e2bd43344e05952e2bd402e4e03952e2bd41c84e01929a2bbc4634dff929a2bbc29d4dfd952e2bd40fb4dfb952e2bd42994df995ea277c2654df795ea277c41b4df5961a27ac12349af95ca26bc24d4df3956a2bbc3c34b6995de2da26f8caef156a09b26f7caef156a134a4f7cb0b13d204ea57ec9e515fa27bc35d4ded93ca2bf44f7825c96072c0c49488a0956f016c22f87d70bfa319256dcaf713c22b6a56ecaf713c22b724b9c97308ae151c55b4a498f22068c524859b0c912dd63c88b75034531ce3c88a4918e52e261938b8907261272527c327149e030c29c4c199832061a6f5c18705360c4a6f4c187085e12ea604cc09056131fe1b5803f0dca1de2513c36b05be289c63f4b7786d600fc513863c97032e041b54b85970a0daa58ec2df08e62c744498056973f0b7c01f8b9f07f1303e16f841b18fd28be51782de98fb31f416382de975b04cc1048a591002039a5cdcb9b044604ca5e1c13317862eb2515ca2b0b5e08225fcc20917f22962487c27b0cf6243c1ab8c0e94af09ec0378a57103e03fa623c27b0da6311c5bb4b9d84f62e7407f4c1f983e027a5d0cba10a5611ca6f3c66308e531ee33d806f121e31ea51fc67b00de28fc46883da9bcb19ec46880a2987730ec185867a977b01bc5de8a3e97fb1ee45fe81ca97532ea43dc4de38fea072a5bfcb7f0395378601f841b0c792f3e01f879f0ef12fa65e78be89bbf1a1c459874494bf1a1c20e8a5e9bbb1a1c16a4ddb8d0e012a6ecc6871175375e3438726921b14fc04c890c9bab14fc0fe4dd38a7e18226e8c53f0475282e0918731141527ee09184dd13f52776091843713b9373e09187fe9b9b115c2e380fa9b97115c07a89dc954f115c35c8aa69b93115c2ae4dc788ae23da6e2c4570ee9370e22b803c9b83115c1784dbf88ae19b26dec45707bd36ee22b83e49b730cc415980fa95930cc40398ac89b6f0cc405a8aa69b6b0cc417f4db38662087a6d8c3310ee136be19882409b5b0cc40574dab817e225a6d4c0bf0bd5369e05f81689b4b02fc0f8497190be02f44b84a7d90be139453e4b6390be11c45b14da390be17a26d0c85f05a1) (ReplayFast.packedGroup 6 0x2e946f281cd0a9230847ab8f5b958637dc5688b671eb331dc5d14f5798762c245758b9700162fac7628463147e33c43748f5581b2324a7a9cba717b219d448e8f50974b1b744dc8a011da2093c3578cff17222b1c6158ba514453d464b08f03820234127a6ccf719e21f041428a229e9f2b4c55789c11e9e3d3461d810112c22abc4f68a5107162e5c5d38bd90cea22ac76d8d05147e248414f8e1d17ca0a142c38f029e9f396c6368e4b1c2d3c0e7818c549e9b25845d38bd90cea2c0476d4f4b97ce24745d38bd90cea25840808d0499db13e438c8cec9e9328d44d58deb1ac22abc4dc86dd19fe093c7704bc9979237c27a3c9c71d7d3d1654d84a0983701f40a48c1a9e5f24bc4968f2f18a63c6e5308f1a9e5b0ffc5688f2c9e4f24bc49681ff1e423c8c0fa4f2d8bf63cb2774cee91e1d250e497892d1e4207d45308e9e9c0f37ac6b04ebf9d7e2fe24a5ca35135637ac6b08a8d12623d0c4a58e051c0e337c4a9842d128603a42d886f317ee37442ec8f2716c53d0e0908da30b62337c66285a10bb22fda659c9e313ca023c659494b946a26ac6f58d6112962a347034f4192be2a347024a4d936e27944f085ed14993c5666f8cc50b423c5279fcf0b10153c76497892d0cea07fc78e8d049e7b28044894f33938e3cca79dc931138e28ba79ccc41184224c40e68d2918b6271c5174f379dfe3c345f04f35935634946f589c7158a3cce4988f0e9e632f942198b929e5f2a4466e4f2d89f22eee5dd8bf297af25845cb8bd90256310452e8c21143a07346948b931bca2f5c5f28a010d5e161c5c88ca5162213e45128ba31e572a4c7004f2997ce24bc4968ba717b207fc77e88db1352314c0c18a2114c23c7a793ca7b19b53c7e78f8cdc9e4b24bc49681ff1dfa236c4d48f2114423c8e530891f1d6d3c860c18c529e3f2a545124f1d98a6246c78dc18303e93c6650e8ac49e2f324c6f38a2514c61dec54a8cda96a734745a98eb09e2b2c8c2ec8a3a9e271dec5318cda9e232a3c6468e051646009451d4f0f945e2f84786cc5b0a9234a40e64f0b9722347a784cb9303992f564558bd49e0f27743574f058cea259c48e81011a093c0e3e08a2297af27944f08bd69e03228c51a89ab1bd62fec6b04eff98e227b45174efd935631cc60c4efb9a5228265178c5a9967161c6894ced93c627845dd8cec996332c44a88cb2940f3ae46958bd91c922e9c5f08be70a9207346948c5b145e281c5048c049df330ac6f24bd797ae379277bc3eb1deb2a8c6a64ef393023532778ca9102563ae44fb89f312ba37fc0bc8de303ea2e14777ca61123e0d1c69e4eed94c207d2775ce0512c62f845d14ee99412281c773cc091dbf3b7c5934c1b97be307c76fc983164532564ae8c949dbb257c3d68e029dc72c8c58f4ee5988228d44d589311bd6358477289311612038c428807b1dc63ae46958c4114ba279c4f08edd18822e9c5ec88a31dbe2e9c5ec88a3025629441c58b9714ba278c4f389e11a522e4c6498b8b0f6e2eac60d84510bf6339c5888c9517462fec50e4c1b87fe306a76fc1cd17f6308276ecbe7145e3b045898bd318b62e2c69487b7039a2eac2a48c2117c22a3476e8edf1622325427c8ba29dcb2f3c73a8ba7145e2f6462d88a31a5207345fd8c209dc73b8c5f38a25174d3b8e4988c41145e316c69481cd12be3082770c9e513c228043894edf93c62784676845119cd3b760958c5f17621c847024edb820232c25ddcbbb1be13b6675c8d2b17a6259c76c81010f5a2ec470182cd189232c25d8c4a709ea0c1c5d84ed98cea259c0808cb09dab3b545f34ed796e6228c4af89c70f5a2f847018549039a34a462d8a2f17ce39d476ac4f5060e2c82769c9c714a20e2c5cb81cd1bca247475d4b73938e2f645d38be117ce15245178b7303993b464f289e114021ca43894b4d93522d34767cc4d120a24244858e449d9b2474497892d0cea32cc0e781f51d97298475b4ec99bd62f845624ec796fe2e0273ac9f71ce93b165d58dbd13c6278460d8ce7057a2ab2761cbe7179e24c44e38a35135628bc62d8d29039a15245f08ac51bd634946b0807b169a24b44d48c4d1d7234ac5e98c1f094e19d475e4ec197363afe4988a2e9d7b25840808cb09d7725840808cb6979f3ae44fb8de3179d3ae64988c7c9a03279c4f08ae11a013ade2668d3c97fb38bc47a8d0a9a5734ac4fb8bfc9d6b3444759cdd10e413ac61188dee9d5f27c45c04ead94c6340a755ca3b0aa93aa663885549d4f016c6018d9a9d4b23746714ea3892e37e2750c9c513862a9a723cd611c8d382e4078dee946f29fc5698acf143a29244af8e9786be37f250ecbe917c1284e5098a1d1a2d285e50f8a171a2d291656a873d13b6240c61382311cc53396536833104a6339251eca5d147a29146ac4a2d9706293c52e8a3d148a2b5439e8c271206273c5164999953e186274cc5871949244e2c38d1e96272ef462d89c7145d296652c84fb0d22088c073813304121e9422c86db09f93a764d28bd1125e311c74e8ab716be2d744834d759be62f246364e8f97a62ea26b4caa31a453a562d08cd49d3f2a3466e4e9d938e2d7c5958e9d11462f645aa8b83126237a45d38bdd145e24dc20b8e9f1146048423082cd1bae31243908dd11d2a2a3c5aa8b831656349c4968ad718b6296c6f4893118fa)))) (q (q (ReplayFast.packedGroup 6 0x2c31f8c391c5e240c5598607197532f65f38ba717b2228c604895f1e22289278dcd1d1ddf0a446874f7985ce2d6a7becf7d1cea3d2c363892f125a2f9c5d38bd9114607fc6208bfb1ef207346108eef1612289454a8c531e363372777c9c115d61b1c497892d136a2b5c4d489f31e2e0a144e480d91446097c24b8df7001618fc4778beb18722dac6de8daf18f2118c4818d0f1a3e33dc7778aa909de27640ea8a1b15a226ec5788e311ef53df673a8f4b0d8e26ac5628deb136a2f9c4f68a5107162e5c51a8f491ac23dd47628a37039a34a45c98be713da29441c589b51cea1b1c7b78be518b62e9c5ec80c713ee27cc0de8f7d16120bcc0f28a251bce324c10588391e4a32f27becbe713da29441c589b51cea1b1c7b78be5037a2abc497892d174e2f6420280c713ee27cc5a08b0b050a03645938c93130220e41d8891f03ea1f947be84211ed53df65f38a25174d3dee6728ac89e2f2ccc6784f79925e24b44da8e7517ce27b4528838b172e2e9c5ec81ff1a52316c7bc8b931dde309478b89b513562bec24780c516b53c5e584837f1e2d3bbe5f38ba717b204ac52e89f713e617ec5d18a9112ba37fc0bc8b7f03ea3bbc5c04f7993da29441c58ba717b23c9c58486e91eef324c7a9cab301b22d0251bc9b51d8a1b1c62089f713e6308464e800b18722dac6e489031a1e1cf41488c8b1a393b1636387191edb0b9c6124f6b997a3c963818ec69edf32cc04781571672343a7bacbe7174e2f644518c0912be3c445124f4b9cea3d2c7ba8e751ede3c047a58f25123a2bac5f38be10a92073469489ed14a20e2c5cb8ba717b207fc33a89611ed63ca45c98f6d01e62f947628b0906fe28946498a9514c633727b6c96117ce2e9c5ec867519813dbe7b78e751dfa236c7b68f5f169a2abc6b14f6f9ede39d47a58f011eda2f9c5d389ed14a20e2c5f08549039a34a477a8bd911463bf446d8b4d1ac628dc76e8a1d132e2c0464e8beb08c623bc529863f166a2abc6948be713da29441c58b97113a19c45c98be5125e24b46948c5b13da29441c58f5316120bcc0f28de71ed2324a7a9ccf515d20294497892d13da29441c58ba717b23bf446d89a913ce278467c8b8b161a3a1c6a18a21013a3d4a7bacbe7174e2f644518f7516323d8476e8a1c9eeb2f9c4f68a5107162e5c5f08549039a2e946f24f4d9e9a30225b6cb6d19cd3dce5f58cff157e2b0a7b8cbe713da29441c58b9717c215240e68de5155e3d7a7a6c3b7091a3b7a762cec50a6a3d32794c91d045a3302792caeb17ce2f842a481cd13da29441c58b97174e2f644518bfb143a3c945c9889d1ece2c247944f679d8a3d9a792cbe7174e2f6479283b51449265e5578c9d0c7e38bc4ed8beb08c60c946c6800b16d627045f18d171826347c179858713d53bd65ec8b0b050a03645938c9313023bd27a9c7e51a8126565ec8957124238bc585828501b22c9c77a8c929edf39d47a58f6d1dfa236c5a68d63155e3d7c77e892f125a2c645f38be10a9207346948c5b13da29441c58b97174e2f6406388db13523dbc4af8be7174e2f644518c091e2228927b7ca1d193a002c5b58f6f1a522f9c4f68a51071619c44ca80a517c926566948be713da29441c5867117ca2e5c44e8b931602316c5d38bd9018e265458482f303ca379c78e8c92932b2c6464e88ef14a618fc5698d2917ce27b4528838b0ce22f945cb889d17262c0477e892f125a2abc5d38bd9018e302446d89a919ea2ba44ca8b2314763d3c4c0898f1ea603646498e871072265c5104f6f97c62c2438c82f303ca2e4c6f38c9310723a1c4eb8a21037a11d45f28ccf0b0e2c4468e4f6d923a2f9c5d38bd90cea3d427b5c961160219c465b870717c93da641c89d69ebf26e436e8ed11eaf36ec70c49d7974e2f6406389ed14a20e2c77e88db13523a1c665847514412f8e64e8beb08c623bc529800b1b8236fc5698efd138224bc4968aaf1a52316c4f68a5107162e9c5ec88db13522f8c67a8cf7050a03645748a231d0e097c24b8c130f82075451089d717ca26bc6f382b70aae17d45768d409e3b082c41c8cca932f1f946654995932a265c6a14f4f96022f9c4f68a5107162e9c51d8981131e3d4c06c8c93084228927a9cb35174e2f6420289ed14a20e2c4f389e11c5e2e2c4908c8f19253d2e5f38ba717b2228c33a89ab158a37ac6928b4d1e963d4c76e896102023d3c75e8f1d16023c047ab4f4f93562b146f58d25169a2f9c7a58f53174e2f644518a351dba35844d58ac51bd634945a68961125e24b45f389ed14a20e2c5cb8ba717b204ac33a8c4114ba3c045d28de5039a308464e800b11de2cf46488daf14a63d3c5d18a251ea22a4c48d8f5f1bfd3d9e00585351ec233c47b2cdf7050a3d8e24b8a229ec30edc2468a229ebf05e40fa4f018ff2214c5114f4b958a26ac6f58d25169a2f9c5d38bd90cea2c647a58aeb1e023d4c75e896102022c047ab8f1c9e9726ac5628deb1a4a2d347a58a351ac23d7c3948f489ebf26ac5628deb1a4a2d340808961163224bc4968be713da29441c58b97174e2f640958675188229746f281cd1ebe2f9c5d38bd9114630247888a249ebf308464e800b11de2cf46488daf14a63d3c5d18d05123607d40bc8e0f1bfe15a45124f5d95a22b0a7abc9ed14a20e2c5cb8ba717b204ac52e8b831882) (q (ReplayFast.packedGroup 6 0x3cc46944f978b0e34724a4cf9116023b5c7a58be713da29441c58b97174e2f644518c09188226ac4f289e1144a3c7c6108a1d039a2b146948de51bd634945a6886717ca28042c38d1f0a3a2d144dc87c8997b2e5c51a89ab1bca32f403d89491ac20bdc59e8c9c9f2b294c72d4bc597ce2e9c5ec8675135628745628deb1a4a3af45a64f919dae3e445f389ed14a20e2c5cb8f0b1bca07347c589ab0a922f845628deb18763d2c5d38bd9107e30244da8a25178a28d4584807b0b52358451f82e707fe30925e2cbc516163dcc0ab8c4b19be0a0c7c78be4971f27fc593494998762e5c03d85a90f4a358451f8c9315a60b9c6054f8f8a7a32ca625c8cf102e312a785ca010bda29345a386af05223c2a7c8ced71f222f9c5d389e513c23e3c50089b9144a25245858f73049e076a4a4cf4b17ce2e9c5ec883f0cea27b4528838b181226ac5e28b090e8e16a43d28cc312922e5c4f389e51a522e4c6498129109a2e3a4a4c1cd0a922f845628deb1a4a25246588b4c978b2f146628b23119e28ea7c7ced717ce27b4528838b172e2e9c5ec8675135637940e6854917c22b146f58d251d7a2d327c8cbe7174e2f6433a89ab1daa28745628deb1a4a2d344b08eda9dab3d2c5f38ba717b2228c76a8edc9f173d2c5f38ba717b2228c6208c211daa3b7276bcbe71e963b5c4f68a5107162e9c6048bd9136a3e2c58087430796140c5128b3314762c8c7bc8f6f17c93e2e7c58ed7136a2f9c7a58ba717b228945998b2713fe3e3c7c84f799e96205c4da8be7174e2f6441f8a35135634a45de81cd0a922f845628deb1d2a2c2403d8f789f1f2c2c7c78f731c4a18fc7c9cac115853e467a58be7174e30245ec8b3314762c8c40b883f0b42330a618c5ed166e30c47694f8f961617647178b27158e27fc7194f8d808231dc5b24f899c5e2acc6494f8b96de310461081cd1a523b5c4da8be71e9627b4528838b1f162c042818f889f1726ac51a8be718822dbc50e8ac51bd630840e68ed7136a3d2c4f68a5107162e5c5d38bd9107e30245128b3314762c8c40b8f149f133dbc5f24f159e2a2c2403d85a91ac22e4c17383ff16b53de67bc8d6096df3d2c5f38ba718122f644af8ed516de3e240768a77164628ec2ec8ef29daf2ed46038f4b17ce2e9c5ec883f18123b5c5848a25166628ec59188171f161d0c74a4f8b96122f9c7a58ba717b220fc78a8c089f133d2c5f38ba717b2228c4af8ed51c093e1e59e8e1c9f0b1c1c65b4f81937228044f189e513c20bec68987130d7a3b4e1d68a2296df3d2c5f38ba717b2228c76a8e029daf2f9c5628c71143a2f842a481cd1a523d2c5d38bd90cea289476b8be7174e2f645628c71143a2f842a481cd1a5219d45808b6f169a24744b08cc09daf3b5c5a6880d1da53b5e7a58be7174e30245ec8b3314762c8c40b8b2713fe20fc4f68a5107163bf446d8b6f0e86140c74a8be500f6161c6b18d1f182232725b7cf4b17ce2e9c6048bd9166628ec5918817107e27b4528838b1dfa236c4f389e10b423c54661807b0f4a2c2c6b18c93193a2dbc5c54b338bb226044678b3298e33d2c5878be718e23b5a603cf4b17ce2e9c5ec8675135637ac6928b4d123a203475d4b339536353265dcac51c0d3c7e4af8f109f073e0c6044cbd839a2e1c6f54f7d9a52310e6218be09eb33d645b24f4b926e3d2a7bac2c102ae2f9c4f68587169e31543e08d369e973d2c73a8f751cea3c045f38f7d17c215240e68d291e9626d473a89ed14a20e2c5cb8ba717b209bc06386c7174a32f47b78f1f161232ec50e8b3316160a1406c8a23164e324c12f849714c6301c6fb883900162e4c61c8b6b1206181c68e4f1f9e9626d473a86c717ce2e9465e8f7d17c215240e68d2918b62e9c5ec81ff13da29441c58f1f17ce2e9c5ec88a31812257c7888a249e3f287478b828501b2288c649849714c637dc5f5846319ee07546f387571e3d3dd67808f749f071fe44298ede9ed729544814a3793b6347a7bacbe713da29441c58b97174e2f640ff8a35188226ac5d28de5187607342a48be1158a37ac496892f1eea28dc6108d611ed62c247908a2503ea2a545308cdc9ed71b1c4da8be7174e2f640ff89ed14a20e2c78b80d91926298c5128a950526337265dcbe7174e2f644518c0912be3c445124cbd9cea3d2c3638be71efa2f842a481cd1a5226d44f68a5107162e5c5d38bd9018e28d44d58f6f17ca32f45f38be10a92073469489ed14a20e2c4da8e750d8e3dbc5f28c5b172e2e9c5ec80c713ee27cc7628b93037a32ec58482f303ca28946f38c93041620e47b54cbb97ce2f842a481cd1a5227b4528838b136a39d43638f6f17ca2e5c7628b93037a2abc5d38bd9080a031c5a08b0b050a03645118b271926097c4c088390762254465d8be7174e2f644518c091e22289265dca1d193a002c5f58b6b08c6347467b8b1103aa32ea65ecd611bd632f450e8f8316122ccc14280d91446324c12f84971bee002c61c8b6b120634743038b111f013e0e6948be713da29441c589b50d8e3dbc5f280a5125e24b462d8ba717b2031c6398f17050a0364511825f092e37dc0058beb16d6118c68e8cf7162207547438de7197607d479685f506823a145c44f81972606f47bfc83919992cce36389b513823dcc59988d90582345c21189eb04be125c68e8df71622) (ReplayFast.packedGroup 6 0x2d343e488670d5e3afc5c88912980f3ae46958bd31dae271c50489b9180e3d5c58c8ed9094e307c76e8da30b6231c42f68e4d1ede3b0475f87a51f393d5e6038eb91a562f4c76b89c714123cd47ab8ed7138e282478588a30cea301c75c8d2b17a63b5c4af8f35169a3db4701881519613d5e5d88f0b169a3b741668c491d793e761418cde98e33b741668c491dae3cd475e8b4c9db3228c76e4f6d860e13d42128e56980f257c7888ed7138e282476a8bd91e16301a788cf01179e2e9c6ba8bd91812228c7884ed5974e2e945e74c078cea3b5c79a8b4d12be3b6a504cc3b1262282278fcf1f180e3b5c79a880d169a271c2818ed51d7d301e78f8c071dae3ce47b68ed89dab26d45808f6e9aeb28945d34f6d936a3ae46958bd316323b5c51a89ab1eda2c644518edc9edb129c7248b73158a37ac60f8edd1e862c2403d85a91ac22ff46ba8f6c9db33b6478fcc071dae3ce47808bcf1e3e2e9a729c73d1ca533ae38c8cea980f271c76b8c07174e3b544dc8c71179e3b642f68f9d0a063dbc75f4f9d9d7234ac6038ed518e22e9c5e78ed917a63b5c79c8f9d0bda26e44e38ed7155e2cdc58583ad109a3b047ab84a717622c7c4c08aa316c616c4661828312d53e767ce8e4916e62ec45628ee512953e7676b8bcf1f3a3e647998ac49c9b2acc4268b369f3320fc2f689b9138e3b5c7728f9919b13e764e38ed71616116459b8ab31d813b9651a89ab1bd635844e38ed71dca038c4268ec09eaf20fc4e38ed7155e2cdc4268ec1075a288c58585ed140226e47b7825f1d7e347c14182c119b22ce42788c8705ce2ff259bc9b91eae2cda76cced71e6a3ce45a6880d1db131c65d28ed59d7234ac6038ba717a6271c76b8f39146a26ac76a89b518e22c047b78ebf0a0606f45e78bfd1d8a3e742538e4916e62b146f58e4d1ac21c845468dd1183e3e4474f4c719daa26d475c8d2b180e2e9c5e989c71dae3ce451a89ab18e22f5c4da8eb91a562f4c4e38ed7155e3c4c2538e4917623b747a18da30b6235d47b78ebf0506330c58585d908b233fc58f8ec1087a34025ebcbd71dae228c7268f3315892f5e7248b7317622b145eb894b1bd639345858d611b4621442d88b1319860ffc7cc4c71938e3b5c75c8d2b146a26ac5e786c718e2129c7248b73158a37ac4a189c71dae3ae46958c711c9228bc62d8d29039a15245b984a7136a1b1c7b78ebf155e3b1465e8b13059a37647c88b41161207941798ec1163a20e41058cca928739346b08721151a374460f8f9112863a7c5894f9d9dae228c7268f3315892ff64988b129f330a0c4b5cf6f1d7d35d676b83ff162616a460f4f13936a271c76b8f130d9610144e38ed70bc60e2c5cb853d07fe3afc4b58d749e273dbc75f8d750a9207346948f3b18b535d64518aaf12be29745c18be10f5a02941418dfb1a8629fc5418a8b15d22d945d182310e7a35d274fce9f16120dfc2478ec11e262c7274fc9b5138e3b5c7a98b411d82299c1498e9e92870ed44a14f9196160a1458f8f0593023992638ced7114631c436584051dae271c4da86c71ede3afc2f1838b172e3b144b58f0498e339347998ac49c9b28d44d58deb17f635824b5c549039a34a45c98c5b145e25ac499893512de393464b84cd03e93c164518be1197b26d44af8a5d17061eb46fd8a8315162d9465e8ba29dab3ae46958bd31dae3cd479c8b4d123a3b5476b8f351e0a2d3276ac4a70f5a257c60f8a8f1bf60b346248f5099db22ac6764c079dae301c79c4a15936a30d25ebcb0f138e3b5c79c8ee512952686604830709ea2682603cbd91146257c3d68dfb151e289278aceb914ba27dc4f982e70e7a2c4c5d18963151638047a5cb7f0b8a31fa78fcbd91146302478f8a249daf2f9c5d38ed71dbe3d2a7bccabd13b93b7e604814900fa3b7a5b7c22718892f162d48a249f17052403e8a229e972f9c4f68a5107162e5c7a58f8b039a37945e289b515ae2e9c5ec88a30256302452e8a4d140217b412786af144a2d1c5c88f1f05220c0c50e8ca51b3a2c4455a8ba312ba3caa7a5cbc5136a3d2c5f389ed14a20e2c5d38c0917b22dbc58087430796140c5128b3314762c8c7bc8f6f17c92dbe5e289b51dae2c647a58be713da29441c58b97174e2f6441f8c09146a26ac7c58b6f039a28745628a251bd63c525e2cbc516022f9c4f68a5107162e5c6038f8b039a37944dc8d291dae3d2c5d38bd9114630244d589e313ca278450087c9144a175478f8b3f143a2b146f58d25169a1d4c4338bd717ca0eb42c38a23142a34525e2ced51789301e6038ac518e22872618c00b1b7626dc6184cbd846230d24a4c8391cfd3b5e76b89491e1626ac5f389ed14a20e2c5cb8ed71bca07342a48be1158a37ac7a58949174e28947c58cbd187630246258f9116022f6441f81ff146a29744da8f991ede2f9421984bd147e33547968b0b17463dcc79782c11ac2347c55782e705222ff2777cc9b1a3a276c77749499dae25245f38f4b1f222e9c5128b011f3a26e47cd4f9d974e30246258b0113da29441c58b971356278c4f28de5187607342a48be1158a37ac6928b4d10ce2f942c38f991a3e0b040ee8beb167e37dc20f8d129f3727944f08a010f92093c3578beb172237dc3738d1e9f332f644ad89db13fe288c5938497153637dc6a6863f16161c5c7c44f31972e))) (q (ReplayFast.packedGroup 6 0x3b5c79a8b4d1d7a3b5c79a8f631d7234ac5e98c7112d631c476b8f35169a3c7c7c58f9c92d7129c5ec8a07174e2d3478f8ed714ba278c4f08a011f1625ac3328da11b4a2ff40948ee5174625947958c9b05821f2c5f58d97176632745568ca69d7b3b5c75c8d2b1d7a19d44b08eda9d7b392475e8f1d125e183c6be8c0111823b5c50489b91e3e3c446bf8101125e24b44b08283195232ac154811b0fca36145fb81f514d625f454c891b18c53c467a38f8b05f63b3278ecbfd1d873b5c50489b91e3e3e2c0948ecc9dcb2b4427c8ee5158536966d2808b00b2374c6e888c11aca183c6be892f1372271c4d58ac51bd624745878ed71d8601646e888c1138e3b5c51a8ab3155e3b0478e8d609d873b0c58583ad109a2c7c7608981107213c42428ccb19b2042c5d74ec393562b146f58f1f146a2974717863f158632745688d611d863cbc5d1496b9e3e3e2c4e38a5d12d63c445d18ad11dc13e4609484f919353e767ce891d0cea31cc76b8f911db231cc33a8f1f1e5226e44e38ed70aa60bec75f8ed7158a24cc6398675123a3c7c6608cb112ca24643de8b8903ea2b442668ac31f3234f2794cee115a22e244b28f289db33b647704f9d938e19d476b8a5d135637ac799896b1f3a2e8a76cc12917f93e4678f8ad1171225946604ee194023c7c4dc8ac31826002c5118dbb075a3b827ccc63f14ce38ba638cf1f1f163b5c79a8b4d123a3ae46958bd318e219d43078665118236942538e49140e36846b2808b169a271c76b8a2f18b634a40e685491f32002c5b58961123a3d8c75c8d2b17a63e444e38ed7145e24747b18b0f1d7234ac5e989e713c218fc59a8ed900c63afc1418a590506176464088cf183d29665fb8c1f102e320466f8a5916162dca76cc00b1b8e24bc6be8f63161e3ae46958bd31dae2ff465f8aff175e33b45fb85a11db2307a7c8cf911d7234ac5e98f8117ee168476c8c1e9f232ff47958c9b1a3a27fc12f8a229f333c7c7ad8a5c98e325846604f2b94ba2c4427c8ba31e56307a7c0c5d913020ec40c48d849db316a440b8cde99db17644c082169eb73d6c5c14933938e24ca7b1cf63179e2e9c5ec8ced1db23c7c76f8f809ec733b478f8f611ec533b676b8f35169a3b64504891d19da3c7c45b8c7099db2f3c5d38ced1ea1252e2468d5e99330edc2468c049db33b5c79a8b4d12c23b6464c8f1f1ec23d8a76ccbcf174e2f6433a8eda99333b5c79a8b4d1412247464c8f1f116e3b5c79a8eb91a562f4c76c84a71c92281c4a54c99979e2e9c5ec86751d753b966088c9a946f05e47074f819dae3cd45a68b0113723b3448e86751ea13b367cd8f1e9f3b3c7c56889b90cea3b5c4f289e114023c44561800b1b762dac3e48c9b1f3a3c7c33a8ed7146a3b346b08cb1193a2b94223800b1d7e36ec6488f809f3b13e45fe496b92ca3b6a788ced705f63c42661cf8719393c4675f844719613d8e78f8ed193721b747b9824f1da131c675c8d2b17a63b5c79a8b4d141208b45fe8b0112c23c7c75c8d2b146a26ac638867516023b5c5048f35169a03cc4e38ebf1dae2584504891d1ec62b946824c71894e39245038ac518e237ac3328059138e36846e88f1099db19d45ec494b969a3b5c504891d1d7601646e886651b42271c4d58ac51bd6258478f8a35129633b44a58ed71412247475d80591ba637444608d651892183c08089c71e3e28d457d8aa3198625ac6b08aaf193a3e74005863f1d7e2dac51b8e2e99db2ff4788cf111e3e29744f189e115a6327438c8ced00162e8c5d5894d19ce3b9464c4f119ece3584584848f1e213b965498c1e946f161c51b496b9dae279c4f08f1d12d63b024a5ced71412247475d80591ba637444608d651892183c08089c7146a279c4f08671113a3afc5fe8aa31f3a358478e8ec1198625ae5c58b0904363c467888c5299873c7c4fb89f30f6e10f45b58dc917d63dcc5618df713b62b443738c8b1a353c76497892d1072298c3748d6b1e4207d27cec9c71dae2abc7ce8b0903ca0bcc7608f1d16393e7678f8ad3193a23bc5298cf515d22fac231863f166a35fc497892d1dae279c4f08f9d171633e47608b0d14ca35140fa809d1ed93e7678f8c9d11de294c5698cf515d22fac231863f166a24bc4968ed713ce27845c58cf91d822c3441c8d451ad6058c7ce81f49547271c5048b0b050a036458f8ec11302323a7b6c7e51b053e763f28cc698e33b5c504891d1ea13b6633a8ed714123cd45a6891d1d753d8e78f89e313ca161c689815710162fac5c88df7169e3d8a504c9c7141139365478c1e9aa326046a84b7396122e2a635cf6f0b0e32cc79fc9db1e7d31d639e8a4518ea31ac6f94f5790a61fe46024c0790a61fe47714ceb93c627846754ee9964a3ba25c6cb8d087924ce4998f0e93d7108c4f54c2f95aa33b2635c7a309de347c6358d0c98eb2dc45a482c1002231d46178d1e9e3f3b5c79c8f1f180d3c463bd8b1c980f3b5c4e38a091372257c79a8eb91a5627944f08bd3180e2c047888a011eae1f2458c86af17223b7445182cd0e42129c7248b731bae375460f8a8f1c9a2c0452e875310ce2ff475f8e99162213e47008ba29c9b2d347268b471d820a443d28a9f194a2c442504f1192be3c4476b89c71412257c76a8bd911461eb46fd8a8f14493d5e5808ed7141227944f08f0b1402) (q (ReplayFast.packedGroup 6 0x3b5e75c89f713e627a62e28e7a955b2e9c3638bce9ec73d8c55689e91dae28244db8f1f13be29347668a010d5e36ec0a48b4716760c0c7bc49e99dae2ab450485ed1ec52cee0058ed7141226dc78f89e513c23074622841f1a6a343c4f48b3a955b3b5c5568bc10a063d1c7b189b516023dba5e0cf63136a2ab45808f1f17823b5c79d8f3315893cee7b18aad16023b5c4d58deb1e76316c69481cd0a923cbc76b8b01037a3d1c7b189b51edd2f065ec8ba7179e3d845e08b4b1f3924d64e389351e1d2f065808ed717fa06f47a38bc113b13cbe76b8bfd1e6604ac0ff89b51e3e28d452e89ab13c627847c58f2d17462d2c6b08f2f16122d6c75e800b1756339c5888964969732741738b4a97833c7c7b089b5193a002c61c8e7c955b3ae46958bd3146a26ac5568a07158a37ac496892f1782350c5e08f631d7234ac5e98aad140e2b144d58a351bd639242538ed71dda2f045568f1f15a62abc7b189b51d7234ac5e98a07094e3b5c52e85ed0a7a0ffc6388f4717fa002c31f88ef0506029461c8bc7166a355c7178a5312d62c2c5d1895d15e62c2466c85b11b423b0c60f4af392ba2c2c78f8ad3155e271c25389e713c233d45748af300ee33f460f8b1f1502233c76189811e4d2bce5858b0f1dae3b044f784f1140a33645ed8d2301d13bb66b08eed10a224b44978ed7138e28bc62d8d29039a15247b189b51d7234ac5e985ed0a7a3d1c14180a515e618fc6ed8459107233640748299085235e46ec8d671a42332a6edcec1156638bc585807719b22c7c07482990de6376c6e88f811e42247c0fa4af39e3e3e2c52e8b831bee3af45798b670fb6132465a4eed87fe2ff26a1cd431ac23bb451a89ab1d7234ac5e98a07158a37ac6a18d611dae2ff44288f63136a2f645d384a71e3e3e2c78e800b18722dac68782911a3a347c60f8b1112b627fc6728b1f00a2176454d88cf16c53c764288bd9174e3ae46958bd3140e129c78f8a5d18e22b4460f8ba30d423cbc78e8ce49ddb3d8c4da89ab1d7234ac5e98a07158a37ac2538f1f1f163bb40058c3916d6240c68782911a3a347c588895b13fe259460f8b1f1ada049a776ceb91a56392476b89c7145e316c69481cd0a922f4c50384a71e3e29745c18c711596307c5b2807b1dda20646d08ebc9adb176454d88cf1ad93c766ec85709a873c7c5698f63136a3ae46958bd313ee27cc7c58c71001630e45e38b6b1b92240c687896b05ce3e361488c8b1a39339675c89f713e6327c6f18b849a4332841058b029c632b4c4da841f044e398c6854f279bae353a691c86319692f0675c8d2b17a62ab45038bd9174e39242538bcf17821b1c7b14bc19f3a3c7c5d38bcf1ec23d8c4da8a5d193a002c61c89030e7a2e8c7b189b51e3e3d8464e800b1872343c557863f1c5e0a444ae8ed712060b9c5fe8b6b178234743a4805105ea2c446bc8da11ace348a578c28513d53e7651a89ab1d7234ac5e98a07158a37ac6b08f1f17b22e9c5e78f611ec626d44e384a71dae29747ce800b18722dac4818d0f0522347458889d91e5a25943038ba31b423d4c60f88191d820a4c79749d99f3a002c5b58f1f1ec226d461c8d0f0522347c4ff8a2313b2107c277890317d6118c4778db11b7a0c9431f89df135227cc5548ad115e23c9c4e480d9006638c46908ca31592024c6724af1944631e46d78f1f1ec2277c4d489f319e23d4c67b89c91c62075450d8ac913762bc2793cd171c5e33760ea8ab31a412bc65788ce49a47380453a8a77138e3ae46958bd316160a1406c8b1f1d8220e46914b3794c235aa514c5c514513b964f289e1075a280c3894b6f95962dba556caad1ec63b9476b8f329da73b4c59b4eed98a62a1c1918eed19b93b9678f8f8b136a04ac76b8a35135627dc4f98ac51bd63cec62d8d29039a152475e800b18722dac6e48ee51e3e04ac56289ab1bd63b5c79d8c5b1a5207342a48ebd11de294c0058bc7187218fc49889b5138e20fc52e8b83146a14f41ff8f4717fa0a0c7938d61155e2b4c4b58e2f17462c2c66c8b09060a33d47c68b1c9dcb343c48182911a3a2c444b28bfd1e4e35845698c7519153c9e4288f2693d733c44f58d16955b2ab456289c71dca07342a48be097831b1c7ce800b16d63c7c7b089b51872343c1488d1f13fe288c68e8b1117d6118c6e48bc7138e3b5c4fb89f312d63b145e08bfd1ea633dc76081d510722c740af8ccc9dcb3b5c6948c5b126228ba7cecf1f1ec21b1c4da8df71586125c20f8ac11446343c4ff82851872388a556ced7135637ac79d8c5b1a5207342a48f1f1f163b5c7998f63136a271c0958a351d7a002c4778beb18722f1c5b58dc914a6118c5568ed71ec628d41ff86c717fa2f3c5d38f9d1dca3582556cd0f12060a4468e8b1112ca2ff45568a351f3a3b946b04aad974e2f3c5568b11136a3c7c6878ae51dae3ccc0958a5d13ee27cc5578ad312d6350a556cd611e4e2c243748d979ea63b024b2ca3514ba3cb41738ba3192a35826a1cba31782257467a8cf71c1e2ba4586809d1a853b9676b8f3314ba3d8c4da896b1746257409589b514ba2894761896b17453696052867f0236331a7cecf27076a28924b5c73d186e13bc6854ec395261a847004ebd9e3e3e2c7ad8a5c9ec73d8c75e8ed71e6a2d3440687531d862ff2638cac3183a05246024ebd9ec6) (ReplayFast.packedGroup 6 0x37ac5628be10a92073477a8be713562d346928deb158a2f842a481cd1a52316c5d38bd9066a27b4528838b18123de41e581bd1cea2f947c18f750b0e2fac64e8a1d1a86276c4e58d1f0a3a07745b58b35167e14d45e08c5519e2324c1ba87c11612379c5918a250bae2a3c0b389989ef32f9c4d58b4d1a4a37ac5628be10a9207346948aaf1ec625045d38bd9018e27b4528838b1ef23c3c5f389ab169a34946f58ac517c215240e68d29174e2f6420289ed14a20e2c7c18be312be2f9c4d58b4d1a4a37ac5628be10a920734694892f125a2e9c5ec812b18e627dc4f98b3b17ce26ac5a68d251bd62b145f08549039a2e9c7c18d2918b627b4528838b0b0e350c4ed89cb1a3e14740ee8b6b166a2cfc29a8bc118aa33c46498375161220e44eb8de696772cec5c48a8b1ed238025f1ca1d15a62f8c4cb81e5050a2e346494f799cea0a2450e8ad31dbe2b0c005863f16d62cd47bc8b2713fe276464d8d01162201dc5ad8c929deb2e4c5f389ab169a34946f58ac51ec62e9c6398ef51cea0a2450e8ad31dbe2b0c0058b6b17762e244ae894f17ce2e9c7ce8b8f1935253e5ec812b162238045498a24977713e44558bba9deb2f9c4d58b4d1a4a37ac5628be10a9207346948aaf174e2f640958c73161e1c647c18be3143a257c77a8b4119e2276c29a8b6b19362c4427c8a2517122a3c7004ef597ce2e9c4f68a5107160a1477a8b27004a28925c6cb47164d3da62e28ec69e1f2f9c4d58b4d1a4a37ac5628be10a92073469489ed14a20e2c5d38f631e1e3bf446d8b4d1a4a24bc4d4892d123e28844908be7135637ac5628be10a9207346948c5b13da29441c58ba71f063da45f38ac517c215240e68d291ec624ec49e89ed14a20e2c6398ba717b2350c5f28b3b171a2e227b4ca1d17c62c240f282f319263da46f34f0f9cea0a2450e8ad31dbe2b0c005863f16d63c3c77e88db1ec624f449f892f125a2f9c5d38bd90d961cb460489a912a2253c48f8a211f3a28ec5918da5023624540da4f0f9e1e161c5f24d4397ce2e9c55789ed14a20e2c7ba8cff050a3bd4593802514493bb651a89ab1dda2f9c4f68a5107162e5c7b18efd11b628d44d58d431e12350c55c891d12c22f9c5d38bd90cea2c045b04ab997ce27b4528838b172e2e9c5ec86cb18e630245808f6313562d346928deb158a24b4497894117c2152456b8aaf039a34a45c98119113a018c73a8be505122fa476f8ad3193a002c31f88ef178e2dac59a8c791f3a28ec5938b2313fe27646d28d1b0dce187c3d18def171234044e580771b962ae45f389ab169a34946f58ac517c215240e68d2918b62e9c5ec812b13da29441c58efd11b626a463b8e87149228846418c890bea02846f34f099ac635845a68deb158a1b845f08e751e121522776cf35169a32fc7768bfd12c224746e34cbf9ac237ac7998ac49b8f3d8c370893d160222745e78ba717b219d46574eed92c224745808f631d7234ac370841716c23ce433a860f11822b4c2538bd91aca2e9c5e78bd3116e31c431f8b35138e2abc5518bc11c5e3b044ed8839168e2c7c7198c1f150236144bf87031c693c2644e8f089a032cd45f38ba717b220fc4f68a51071630246808a251926312c3d28cd69a872f9c5d38bd90cea2c0477e88db1a862f9c5808ba717b219d44ea8ac517c215240e68d2915f6031c4f68a5107163bb476f8c9d001618fc5b58dc7166a2abc65f8be7174e3b7c64e800b16d62b145f08549039a34a45ec867513da29441c58b01123a2584657870717ca19c40488e751ef22c9c4ff8d1b162228945f38ba717b2031c4fb89f30b52327c7634cbf997e3d8c4a0892f125a24dc5f38ba71dbe327431f8b3515ea2f6420289ed14a20e2c5808b0f0e82076475e8be713da29441c5867117ca2abc5d38edf193a18fc5ec86cb018e2c0477e88db1352248448f89951c5e288414285b30fca325c5118f4f07ea332a75ecbc1192620e45a38b27050a27fc7198a2515023cbc6c24cbf9cea32fc0488f79164e27fc68d8b111d793bb65f38ba717b227b4528838b18e62c047b18efd11b626ac4d489f713e63bb46f58ac5125a24bc49e893b17c228742a48a970512105c4af81cd1cea34a43388be516762e245458b8d1442247c5268b7f12fe2e02776cd25169a2c047314d439ac62d3448e896116c13af65ad8c9300ee34025adc83909e233324eccb0b08b234046494f0f9cea2abc5f38ba717b2031c4f68a51071624847178f9d164e27fc03b8d1b19262c4441c84f119993e7673a8be7174e2f645998a249e5f1c0c79dc97f1c552f064f389e101b207945c54f7997ce2e9c5ec8b33144927564d58deb1a4a2d3448e896116c12e363f28e8496772f9c7b18417051239d44af893b127a24fc4a0892f125a2e9c5ec88a318122cec56a8aaf17ce27b4528838b17ca2e9c7c189e713c2262c511825f171a2f9c5d38bd90d96101477e88db13522d1c48f8a210fca331c11c8d40971b324c06c81e5171a2e2c3db843d166a2dac6df8dc119fe19ac4d789d513b633e468d8a1f0806155a59dca3b1646289454781671bf92d1e41c8ecd93020fac1d84e6392c224745f38ba717b219d45b04b8d93ce27840f28ce9171a2e2a725cad3136a1cf47188e4b188a398c0058bc712d529364a6812b12b207146ff4f6393823d8a78fc97f1d01))))) (q (q (q (ReplayFast.packedGroup 6 0x2dac6158c1f1f37059c5ed4c419cd22f645d38e6d17622f4a77eca831c853b566d48468969b299c5588d3d06522e6a5f6cbd904de2fb454f8a249cd72e9c6048a251cd6059c5914f4b93f227d47368ba717b204ac7a58e009dd337ec768c6551bf93cd62e28d84997f2adc5ae4c67956e319a661cc3b18b6271c4988a2e9d733d8c75c8cc3197e2b1479a8cc3197e2b1475c89c714a20e2c5cb8be10a9207346f28f630f36037450e8e751ec23b4279acf3514123cdc7748b4d0fe215445e78f391ec23b52661ceb919863d8c77e88db135624b44978c411f36310475c8f191dfa236c4d58d251ac637ac7b88ac49e333c645a64f9b9cea1b841448b4d1a4a358c6f58ac5143a2f9c4d58b4d1a4a37ac5628be10a9207346948eb9155e26e44f68a5107162e5c5d38bd9018e3bf446d89a914023e2c7cd8c9d16020bec094800b0c7e2f945c98b6b1c5e2f141d6884d1446324c12f8d1b1622333466883291441330e79a8b4d1ec628d44d5892d125e250449e893b1e66105c3708ac51e7237ac6b08f8b1412330c5e78ba717b226e4365867512c228247cd8b0105f604a46578f4717fa246c4ea81f499872abc4dc86dd1ec2330a620cf6317ce27b4528838b172e2e9c75c8c41146a29744d58c3b1bca07342a48be1158a37ac6928d61169a258420b86e1184239d45698f4d1586002c4778bab14a63bd47b186e11cea2f9c5d38f4d15a62b0c5f58bd913da29441c58f751ec624ec49e8941125e24b433a829f1dda32bc48d81f49eeb3dd45f24ef5947e1c6472d88ab17462f9c5d389e313c222744a78ce69eeb19c47ba4eb99ec63ae477a8cbf158a3d2477a8cbf1d722b145f38f630f36037450e8c2d1ce93d2679a8f37169a1fc42a88bcf1e723d847684c2d974e3d347684f7f8dd23dfa77aceb91dea3cd45a68c2d1dea3d2475c4c2d9ec628d44d584170dc23ce45e78eff18b634a40e6854917c22b146f58d61155e2b4c6164e7f801e39fa616c9b91ec6105c79c8f8b1586002c31f8b6b1c5e154c1d68c2d14453d263948f491e662b1277acf631dea24d477a8f191d7124d63708e749ebf2c3c38c8aaf16813c6678c8be7174e3e0c7684f198e523d8c20b8f191e913bd675c8f631dfa236c4d58b4d1a4a358c6f58ac5155e3bd475c8aaf1ebd3bd673a8289143a2b4c5f389b9174e2f6476f8ac30c7e38bc1d68b2716662892510c7e514413ae67b18eb91a563bd465f8ac5126a3bd465f8ac518aa2f9c7b18551143a2e9c3f88e751e9a258448e8be10a9207346948c5b13da29441c58b9717b207fc33a8aeb1a863d9c5f38ba71e9a27b4528838b13c62794572870717ca3dd42c38d131e7e3d927b3ccaf045a03cc5c98be51ece3dd4584837f091e2fac6498de7144a2b0c5318a951596340c4768a4898ab3bd465f8be7158a3d8c3cd8a1d01ba39d449d893d128224bc4968be10a92073469489ed14a20e2c5cb8ba717b207fc5758c5512662f9c5d38bd913da29441c58ac517c215240e68c551ec234a477e88db13523b2c5f389ed14a20e2c5d38bd91dfa236c4d48921123e28847b28f2a9d973b2c5108aa317ce2e9c5ec812b18e62b445c48a2512ba3b0a551cac317d63caa499cb931ece2c241bf8c93144a298c54a8d02926b3cd45e98f37169a281c3f88551123a19d45e78f39126a24cc7b08c731de22e245688ac300162f1c5b58aa317fa246427c8d1d0f4637ba551c675123a08b47658c2303e924664b08b010ce232bc3838f469a87258458086711a853cae7ba8be5037a3bb27b2cf6117d63d947b94c559a522e5c77e88db13522c0444e867117262f947768a21123e3b2a776c6cb13ab1f946a08239198d32fe7b189ab1bd634942748b4c9deb28d44d58ef5197e3bd44ea8bfd1e6a2d344b08eed1e663cd45a68f63082e3ce47c58c9d001632445d58b6b14ba2b4c5dd8ba30dc224f448e8eb91a562f4c62a8f630dc2278c4f086750cca129c5ec8da11e562e9c6738719179d315665780f31e8e161c62a8d1f1a3a27fc4a78a23174e1f045e749d59dea3cd45a6822d12c224747768eb91a56278c4f289d5158a2f4c5038675195e308c57289190e0e3d1c2c38d1302ae1a5c5f58b3515463ae46958bd3140e3cdc7b18483179e2f044e389331d8225240fa4aa39e723e2c64e49d59dea3cd45a6822d123a3bb47b18eb91a5627544e38aaf0dc2105c33a88c100b23ce42538bd91aca374c5698f8b174e2b0c5e7800b0c7e2f4c5b58b3515462f045a88e2f1d822c244ed883919362c446664ef59dda3d8c51a89ab17ce27b45d38a5117b231cc1c5867502563bd448e896113323bd47768f0f1dea08b47314f0f9ec63c3c4b0891d17ce27b4528838b174e2f6433a8f831f2e2b4c5618beb1eea30bc5f08549039a34a45f280f30e0e32ba617cf8315a62b0c0058bab123a2f6433a8a5d13c627845b080f317ca2ef438c8c2f19ce253c5d14f9797ce27b4528838b174e3d8c7cb841714393e5e7c1891d172e2f6433a8f63188229744f189e1082e30840e68d2917261c646178ba3129e2d8467380f301722f945c88f969e1f1b8473a49999ac237ac56286e1082e2f8473a8a1d0a923d840e68d2916c203cc5f28f7517d62b0c5688acb171231dc5244d4397ca3de63838cae9deb2f9c4f68a5107162e5c7768efd11b626ac5a68d251ac6) (q (ReplayFast.packedGroup 6 0x3bd64e78bc717fe3bd2768c35f1da2390a7cac9b90dba2abc7ca8e1a997f32fc4858b5c9a2725747004e7392ba3b0a586c9c7126228ba7c3c9c5138632fc4834b998dba2e645598f86926724c44e38a2e9237258448d810109d23412781c96112363c0a759c9371d6533fe54383231a21330e4778c449deb273c5e38dbd1556393a5ffcad117fd3d9e5ec8ba69d672f444e08eb31ece3bd47a4892f16be24b46328cc31372273c4e38931145e2bac5aa82b7030633fc4998b0d1ca224cc0c18cc3126231f47348aeb12ba05e46ff812b0fb6368462f84a71aee20643908bfb188e2f4c6d78b750dee338c5378c2d186639e47398b13076a307a586ca4f161a24fc3cd8c4715a2344c6d78c9916262dd45cd88dd14c61ba475683d50d3e35dc6bc8d831ace338c23a8a71160635cc3c08bf0961b24cc0c182b7198624c44e38a2f161a060c15b89b9139e24c45178aeb15a2344c6d78c9916262dd45cd86f711ba298c3748c2d07aa1a7c6bb8d791b02360c65a8d6719c611d43f2899f14e22c0c7048bf70e2e334a586cc4712be2fec3d688a302421c842538bd9196a37445d38c7d1cd22f4c5868eb518a6298c5848b9b109a33bc03d8c1e99df39b41698cef1eea19aa67fcaeb19fe2a345438c471b5e2dd267fcb55198624bc49889c7145e24b45af8c65134a241c6268cff149e13a44b082b71d3a19d40ff88a31d1a2fec5318c4717362b4464c4e9d89d225840c189b9126231f47348bd31d3a26e456b89cd13a22bac5688e8b1402356a74ecc471d3a1eb46208eb50dba299c78c8e189a9f25745488e929d4b2a1c1918ea497ff2ffc7274cff89d225840c182b713722b5c4e689d118fa271c5af8a911d2604ac6d08c5f1bae2f6433288190e422e9c7a88cb11d1a314c5fd8957160229ec5338a631612311c5cd884d19fe02a4225816f1a9e35144318d4899ff39b467f89bf1ea60edc69b4eb393823d9c77a8f491d6532e66f98bff857a37ba5e2cb090dd23d4c5cd4d1388ce344a759ce51120a269448389c7126228bc63e8aeb16be330c5aa8eb314c224c463e8e6912c2246c08084e918523414623867500b2129c6e88c2d16ea2f4c1138bc5152a307a5e2cacb13a6273c6888ae9191230341928b989d6731344998eb31cf21e6c6238daf16ea2f145308e72978b2c4c5308e69139e2f4c5e28a6118ee2ffc0958c33094e0ed460f4bc5949e2b4464c8b9b0dd230cc0ff857117b22e9c73682d30d3e0ca45688bc512ae35cc5528cb916221c0c6f78b491402379a759ccc314c224c463e8e691d6626e453089cf08ce315453089cf15d636bc5ba8d131cce3a0a62acc47152e257c5fd87ad02420b342308dd71c8a2d545308a69120a2dd471b8d7118aa293c2fd8acd184d3ace5898eb316aa2984534893118fa39a44e78aeb1b5e2dd42648c2d1cce0f5440c85710d3e369c5278ad117a631745388d730c8635ac4ab8cb916221c0c6f78b49140217b46f34c5d9aee1bdc6718c5d0d3a32d46b9899b1a962a645508a7c9d67311c5fd8eb311460ed42538c1f17a532664dc8ad7139a2744559884d1dfa33fc4df8c1d1a6d39ce4dc893118fa39a44e784671a263a0c7398c771cda04ac6d08bd30dba20646198b0919323c5a499caeb151a2a1c6238daf16e9379e60d8c169e7f273c6134d1395a217ec6134daf93a6273c1138acb16de23bc6d78c791377320c64480a113753d9e4978b5f134a275465f890698ab38044bb8d729683195c0ed849f15f930b654384c91a2130a608087ad18513dd64dc8ab3109a38ba733ca9118ee13246d088191a2139163cd84c91d693ace5468bfb1d6630ca75aca8d1d6a37ea49ac12b1c013bd67378ef516be26947a4892f126a241c7228bd11262271c73389cd13a2330c56b8aaf1a7226fc6238f7514fe2b545678e83185a257c7348f3516ea0d7c63b8dfd02562f4c2538908985b2c4c1738ad7137230b447a8a011ab53dd64af8ad713a2273455789bf137224c473389d313ea3dd4173873d16263a0c54587ad1e6a37ec6fe828916323d2c16986dd1682386c67f81e51c422b227bacad713a2273455789bf1eea321a49acbd1125e2d7c4d289d5197e241a484cb1f004a307a79aca8b12be04841668dd71e6a3802722cc4d120a24247224c2d88ce240a7bac9b9155e2b5c4e989cd13ea23d40088e2f1eea3572737cbd11cde39447388d609cdf39bc5214ef5938e330c77a8d3917a224bc5af89a513aa32fc4834d3993a627344e889f515a6277c55789b91dfa30744df8d371a7233fc7ba8d9e937f26e41d68a031c3f277470e4efd9372274c4e689d113ea277c005863f11de372c7178d5d14063dd64268e3e9e9334945e88e709deb3bd45e88c4712c2330c74e893116262c644978b5f134a241c65f89d51e9226e45578ad713a627344e789d113ea24c463e8961082e310433a88a31eea3bf45808b75159e1eb46fd8a8b1d0622ac520864f178e356c6ae8a031c3e21344df4f9194023e427a4c9b90dba1f747af4ef5938e330c4988a2f17a224c463e8b5f125e26944838cbf188e258474e89d51dea2abc4dc86dd1c322b5c4e689d11402372a77acb19188219d420b8f7513722b5c4e689d11dea28046ad851c9eeb258476d4ef596020a7c79e8bf893ab2cac737ce6f1bd128864558e4e978b0ca46b54f19894e) (ReplayFast.packedGroup 6 0x2dac64d4a29953e0bf259bce2d166e2c4c6778eb3138e28bc62d8d291cde24b44978a2902563c8c6a78666945324b44978c7d1cd2129c5148bd29c5b3a0c4e38efb17a128a651486671a9e1f6c6d48d8512fe17140c48e2d153a307a59bcb371a52316c4e38a2e966f31f46778eb3138e2f447378a2f1d062cdc6778bd1146204ac63b8daf16e928c678c8cef17a239a47b38bd3094e2a444da8daf16ea1bdc63b84c9104a1f6c6d08d77103228c46718a6f1cce340c06e8e6d018a307c5848293110a2e6c5ed83b71ea52cde6238b371d052fde2d08bf6966f258c548892d125e2fec09082cd08c2375c7008d4f1b0a199c4bc891f166d2a0e3278b4911de252a74bca831d2d3c664988f1896f337b45bc4a8596d6347a646ca8f191a38140128bf69d3b2a1474e4f49925a24bc3334f199e3233bc4d18907134e3acc4e38a2f18b634a45e88f49125e24b47678667123a30a433a8e7115422abc33a891d138e28bc63e89cf12c214447bc8c231a0a2fe4580880d045a2c4c5e58ba70b0e273c76f8c9d00162f1c5b58bff1a3a253c7414bcb9cda2f2c4e38d3897972f2c741893b0e322b4c557812b13a627e44e789f518ee05e47428b751c1e2be45b782271622002c4778beb1b862eac5298c791b6a118c6738cf519062b6c02080d91c260edc6784aa19542311a738cc29114619d47598cef1346241c4d389c7145e316c6948f491d9e24747378e71188e2a344a34aa192ce105c5504bcb8e322bac4558bca98533acc67789a3120e269c4e38a2f18b634a47a48ecf123a3c645e8892f125a199c0e78c291b462b4c5578c7d1cd23d9c5e9891d15ae274c4e689f512c230f456981cf18fa39a47b38bd3123a24bc4e389d3139a273c4fa860f0cca230402c8da11aca374c69c8d7d12c2129c7498a93183d35f67418d7d094e24744e38a2f1aaa2b4c55789c7145e2b5c2468c1f193a002c31f8bc71aba37bc5108ae116222c4c5cd822d199935566028b1f1b020edc005863f17d62f1c6e18d55166a118c5108b1315ba08b45a38b9b01b207945c58bb719f135f6736880d1afa274c4e78ae900122dd41138b569afb1b846be8d2317b62fdc6c08ced00162ebc5e38cb5144202747b68b12987b2d8461e8b01045a39b4589871918a9368e6238967082e34143328da318fa39a45e984a71d1a2a3c60f4c2999de268c48389a7138e28bc62d8d291e923b3c759891d1cde39c46148c469a4716846914bb783aa2eda666c83908423332738ceb31e3233bc63e89c7145e316c6948bd1125e24b473886671c8e24744b085111ea219d42748d049ea339a42538f6717a613a40c18f510cca01646d08dd11a9e314c7418ef515a2002c745894b1cda01ec60f4e9d8eca37fa550c1cf1a09252e4e3894a9e333c646948c5b138e28ba78cccef1e32268c48389a7154233bc5e88e6f1d3a271c7598ecb12c228bc4e78f0315a62abc56b8961145e247c4e989cd1346273c73d8675025639fc7bc899f16c231dc5cd8bf916262c045ba8b6f044e002c31f88ef16d637146488d5d14a631e46f68ae11816320c6af8a191436284468a83bb1a3939ee5698aaf15ae258448f8c7d1cd2274c4e689f51ece2f4c73d899f16c230f45898b011cda1c6462a4f039d063c0c33a8e7f17363e544cf8b129e072abc4b0891f18fa273c7b38f0318fa39a45e984a715a62abc56b891f13a627344e7860f118201645328b9b1f2a2c4c2668d6b14f631c4005863f178e35746f78ae116222c7c4c08e411b093c0e4cf8c3d162639b4455871917953b2e6238ecb0cea3c0a765cc7d1cd2129c5e98f030cca368c7468a8f183d251e4b38417128d2f5656a8bd496fb2df42ab4d9f95ae274c4e68ae1029201dc6cf8e249f2b2b4c51088ab178e1d2c6054c5596a231c414280d90c7e23bc71f8d5c9cf739a47b38bd3094e27e44fa86651b42307c5498e7b1c013a764e38cef17a23acc69c8c471d3a3a0c56a896118fa105c78187ad0cea199462a8da31626380c4558f9518813c6678c8d2918b6271c5174f1999de268c48389a7154229847598f1912352a867a48ece9da32a0c7684de796aa293a6a5cd4b148535a61f58d6898ab133448f8c550cca23046d18de71ad53e4e5f58f931c653c6648f860f11823c646b54a7d8e52326a6a5cb591bd133be5868c5b1a5226945af890719de32fa663c20b198d315648f8c5498bb257454587ad1bf5369e5b28b8298ab08b46604de794ea37ea7c2c96101e63e1269fccbf120d35166a28c7694531334530891f12ba28a469f4d49997e241a75aca61123e3ad265ac0a5050632d26a2cd6b024d3c661a38d84996f203465b4a299b0a133448f897f1451299648f800f14ca35aa7bcc96101e63de27cac7191f293c0e20b8f029d1b25843d684171bf53a7654589610f5a105c6fd8c151e0533be5e889d49d6b133452f4e0997a227524cfc91d045a2d826c0cad31839251e68289471bf52fc60f28f529ae718dc5d34c999cf62d72485c90b1a3d39ee1578e7a96bb2a145ae49e982f227a47074c07930e26146034e1f95ae2abc4dc8e1e921730446fc4b5d904a31624ddca0107ee3292759ceb31a522c3462d4f079e0e146a606cd87181a26ea721c9cd13a22b645018d5a958f2b5c4e689d1140626fc6e58ac71c452d5e5b78b571911252e5618c1d1295))) (q (ReplayFast.packedGroup 6 0x15525becad116fa37e265fc9a516be241c65f8bd113a927b64f68b01037a3dbc75f4ba995a238bc31f8c1c970b31f45fa893313e62e12695cc7d1a5624cc5d48bf49cab236c37c8ac51caa31cc60c4c7d926231f255bcba717bb26ac5ee89329a7f26945af8d3e979b2e5c5e68b97156e2e5c6778d291d662e0c519892f1ee92ade5ce85491d9235846428ab7172e2e742a48dba979b2f345cb8b4116562b8c5cb8d4f16562e5c4998e091bd22e746948b931706152463b4d4f93aa24bc6a787db024e36843328819173a15244e289c3120e2f445c9892d12ba35bc76482b702f2060c6c18d25189a13a476d84af1e41353e4968d4f18062c6a571ca33170637a25e6cb9d0a923b246b08c85156e391a63bca61152226e463b812b0fb6049c6d08f671aee20642aa8c3316121ba44288c931bc22acc4268e1b1c5e2f3431f8ae316de2e045b285c50c8613244128ce31a8a29c44ab8e3498ef26e45308a9112ba25347008c77120a17145b38b6518662b2c374885119262e645bb4b41990a3e1a6ddcbe1158a37ac7234a3396aa2e746104f759eea2a445cb8933125a271c553812b0fb636842538d7710322e742a48ea100162dbc5b284c9104a338c5378a3318652a9e6a78c7700b6300c6328aa71a4a002c6f58b6f14922b127baca91126629847ba812b1b42129c40c8c33138e28ca7bacc77172e2e742a48b6516de3a840054a33937227145848bf517522f4c5198c93156609e44268f751c3a386470d863f1b7637145e68b4119f6280c5608c1d141528ce1498c1e920b24140ff83d50ae21a7c7b38a3312ee25e471b8a5f12aa35c2671c6f719c53ace6f48b2b125e3e1a677cbd1125e27547c34b7796ee378478cc9f116fd24ce498893296f3268c6c58b3f16f139165678b74926724cc5e88d2918b6271c5174ef793023bda499c93318b634a47228c7d1e3233bc4e989cd139e27447598ad7155e26d46058b131a723b0c6238a2d1c5a228c095895f125a26d44978a8b1d123a6c58c8179013a199c6fd8e7f05122e6c7a586c717e138b67168ad5186e1cf46ab8c34945b24cc62d8d2919de3b0c6238f191a72302c5898e45136a2abc56b8c7d13a627344e789d116aa28b43d68e6917a6257c5458f35121237f2516ce2d145a2b5461b873d1aaf193c5e38d571c5e356c6ae874b141e33a41cd85b313dd24262538909183e28147cd4ec39e32302c5898cef1c8a26d45578ad7138e31f44e989cd13f2273c4e889f515a6392c716895d1d8604ac63b8b7516de089c005863f11de2fac5b58dc11b92372c7178d5d14a631e45078c831abe38846458a1914220e6c2ab8d1d059e33a2761ce69094e2f4c7618a93183d3b0e7348bd3094e2b4c5578ad713a627344e889f51d862c6464e800b0c7e2fac6e58e2f1aba283c7108c1f163e03644678f4a9d87129c6388ad713a627344e8800b0c7e372c7178d5d12b6283c5858a81183e2c7c7938ec29a73302c5898cef125a391478c8aaf1266316c69489c7125e31f44e689cf13a23acc69c8c471ca638b44b18e3f159e2dd44df812b1d3a199c73f8b9b109a280470f49bf92c62a2c56b8e69139a27442538bd3183e3b0c0dd8c5f137e1c844848dfc9c7f26d45578ad713a627344e889f5140226fc70f8d2f109a38fc5644c0b9c8a3c644da8cef139e302c1ff8c34981724cc62d8d291c8a31f478c8cef1c5a302c09588a31c62311c52a8acf18ee2dd252aca551516257462e87ad051237f47358e6c94ab0b9c4da8aaf14a9302e4998c5b1a5239146778c7d1cd23c644fc89f5094e3d9c5e98e3112ba311c54587ad18162b3c60f8b7518820b346eb8c98988339a45e984a7136a37f41ff8b19188224241428f5e981731f47348bd305ce26d455789cd13a2302c17389b5155e2b5c1ff890311ea38bc6ad8b0b12b6283c7324c0b9bfa310452ac0c50e32240c52a8ce89aa3307c54f8b1f12120fac6a84e3185ce26d45578ad713a627344e889f515a638c4622800b0c7e23bc6e58e2f1aba294c5078c0b1c7d3a965378a611d4a3d22722c9c11c8939be0de87e519a139167228e6f138e3bea722ce451e322cdc6778eb3138e28bc62d8d2917a239e44da8c7d139e2cbc5898c53150e36bc5ba4c53925a24bc7918667056e060c0ff85ef18a627e44fa8daf16ea1bdc75288dd14e229bc6a08c33103a189c6f18f3b170939e662388a317f52d4e5668b5298a7314c5438daf16e9314e5d38daf16ea1bdc7528a6f18660ed45124e459e322cdc6778c7d1d66129c4e38a2f18b634a45e8892f125a39144e38a2f136a273c5978b1318fa3d9c49684a71b5e2dd462984c90dee2a1c4978e7914de298433382b71d4a23742fc8ddf0fca14f45fc4e7998fa39443638e6d1cf234441ea8cb50a7a2fe2629c4c9150e26d4568892f1ca2314c7348cc317a5314e62984c90dee273c1ea88190ae235dc75a8667056e3a9446e8a711bbe1f945fc8d85011e25fc0c48e3d1a1e2c440088b491bdd314e6298c331cf2299c5318e6d17360364717863f116e2b0a722cc471c8a2c4c3cd8e6917a62fec16687211d6a37443338f21076a307a722c5fb125a24bc4da895f17f61eb40908d7707fe39145378a610cce3a9479f4e45936a391479fcb75159a3cfa661c3b5183d2cbe56885fb17fe2cbc5a4841f19852cde4e08b369463) (q (ReplayFast.packedGroup 6 0x29441c58b9714ba3c6c5d18f6517ce2e9c5f08549039a2e4c7b88a2517ce3d9c06389f713e616a47928f0b193e3b1a7b8ca5107162e5c6b782e714ba3c6c5d18f6517ce2f842a481cd17262e9c7b389f713e639d45128f2516fe2e0454e8ae31ee13b4e1448f629e1729441c58b971e163792792c9f713e63c92778c93d1276350278dcabf1ade0b9c528838b172e3c6c5f38ba71de22e4c0e68ed315d62894707c9f713e60abc7634aeb946a26ac4ea8f6702562bac5738f631aea30847738e0f1b0a0762769cbe714a20e2c5cb8ef11726073451a89ab13aa27dc4f98ed31842383c5bf8b809c1f32740058b6b18723d9c7078b111929383e095895d1c02383c53b8a7502f231f44bd89569ed327dc4f98f689de32f9c7b3812b13ee27cc4ae8b7f170217146a78e0f02f231f6497892d03e93c6e6b782e717fa2afc78d82e717fa2f6463e895d1de131f663e8bd902560b9c5fe89f713e624b449789e9138e2c945178c5b1a5207342a48be1125626d47b18941127624f4497892d17b21b2c09582e717fa242c4b18e9b1e2a2e945048f6f047205e44f68ebf198e07d458e8e7f05e6365a485c9c7155e26d42028aeb15ce3d8c79c874115a632743e3800b0c7e30c461c8c911c5e28246878b0b196627b4148841f1d7e3bb4485890d12b6247c77f49e992ba27a46f181f51a9e2e1278dcba712ba3c6c6308d6f157e32740058dc916d630e455f8d6f05ce27dc4f989b51f1a343a773c92b0e8131865fe8ed71e722a2c7008f3917a6242454b8c609833271c7738c189a57271c60c4ea993d231f25cacb9518f93b064e38ec0973f271c2f18b9f1d523782513c9c7144d31fe63f8c7c9c9339246954e559caa358a639cc731711282e4e38a0a9a6b271c69a4d37938e34da6c9c9c71b25357e4e38d5e981f271c6074bd397a634aa7b0c9c7145d29464e38a509e3725745d38ed70256380453b89f71bc62e145718f0b14113bc6496892f02563bc478d8f631ec22c440aa817903ea3adc48f8a7905123ce464e8a4d1462002a7b0c12b1c0229d475b817903e93bc674d8e0f1e722c4464e800b18722dac64a4f1b9e16282264acd1d1936276c1488d0e9d6f247c75b4d759516258c7004eff899a0ec2514c1791b0a17147074abf9ade0b9c7b18b19157e28a47b38ba7114633f477f89c7146a26ac4ea8ba714a20e2c5cb8f831cea3b4c61081cd17263d9c0958e731ae93bfe79c8a8b12c624fc6fe4ed385123d8a67ecf6314ba2e8c7b28a1d1f060a2473a4a29957e2c646b782e71ec62f9c7b28f3917fa2a2c4b18ed71c02317c390893f1bf92afe6958d6f05ce2afc76f8ba6957f2f9c5e98f6517fa306c55f898d13ce04ac7394abf9a56306c5e98abf025639ca55fc07d17b5279e0a48c04983734ac60d8bd2924f3d9c5f389231e71381e7ad8e069c3328d46b089ab1d913d6e06e8f629adf31cc4e38d6f17ce2e9c52e8f5b174628d44d58b891bd635844918a1d1dbe2f842a481cd1a523d9c19a81ff14a20e2c5cb8e19001618fc6188c3916d636f46f28aa9124e271c59a8923143a3b7c6048a5107163d8c4f389e1157e2b0453f8acb144a2924514825f1a3a181c67e8c931276298c4bb4a29938e2cd4528838b13ce27845918d5f110a27fc64d8b110c0e33f464982931451249e49389c717ce2e9c76f8f6703fe29441c58a3b04be304c68e89db0c0e289454a8b331cea3d4c6498a63052630ca493cd5f1b760a444da8d0e9c332f9c5d38923143a3b7c5618df7157e125c3738e1914462dac6dd4e19938e3d8c24b8d35136a386406e82851ce925de1498d029eb735bc5f38f6702562e9c4fb89f31eb625744bb8edf124e35bc5f38ba71eb625dc76f895d18722dac4a78eee924f002c5618a7f1c02289448bcb7f055e2e024bbc9c712ba253451a89ab17ce3d9c0958a5107162e5c4fb89f312ee25745f38f6702562e9c4fb89f3152238045bf8b81055e28924bbcd611bd62b145f08a1d0a922a5c5458e9b039a38040bc8b7f1bca2e044bb8975122e2932491c79b1ec5245e48b891f03ea248c4938d469eb735bc7ad8d6f17ce2e9c76f8c31158637dc55f84971da53d6e7ad8eff1cea2f9c5d38f8317493d6e5f38a3513563d9c0958ba713ee27cc6b08deb158a287454589631c022dfc5c082af14493bfe06e8f629adf28d44d58f651ade3d9c77f812b18b634a40e6854917c22b146f58d6117c23d8c52e89b50f363ce47c58f5b192a002c5888c3916d63c6a6b7cf63146a26ac6b78deb1ac23bc406e879b179e3ce47b08ba49463256c5184f6594ba3ccc5d14ef19a56282451a89ab1ade37ac6b08a9117a63d8c4da8f33125a24bc06e879b1de22f3c79c84a71eca3d841608f21138e28d46b08f630f363ce44da8f6505823d8406e8c391b7a343c55482911a3a2c4430389651ea6307c6eb8ec1052615c45318c329e43002c6fb86e7092e36ec5114d6f9e662b1278fc8f31e3d368636d8cd69223378c5c24a7d940229f25a8cad316a129ce1138df892f725e44bd8a7296bb25745ae4a7392ba29a40958e011c1e29dc53981c51c5624444ac4df195aa37c26a7c643025625742e28e0114ee29d44abce2b12ae34f2571c1891e753d0609f8f40968325741578b5c9b7727fc68f4eb396422f72633cc8518cd33be5958a33170637a260ccc0f174e) (ReplayFast.packedGroup 6 0x37ac4918d6113aa30840e6893d1b7617ec5988bf2927b2e4c791893c9a830c8c6a0493b9b763ac65668eb09a6f0b0464d8d1d13fe097c69b4ae39b7629441c58b97146a26ac58884f91e662e4c62181cd158a248c61089d49efb29441c58a3513562f947be8d29158a27540e6892318413df6528838b17ca3df2799cbd319763cdc7998f2312793cce51a89ab1ac237ac5628ae31e6524f679b81bd125e3d8c496893d1276250477681f4997728d44d58a07124e32ea659c6c71b7622dc7ae800b064a2cf45f58c911b1a1f646598af10d8e3ddc2a481cd1a52316c528838b172e36ec7968b93116e3d740058b6b04be34745888ae312623d82578cd3713822bc2571cf3713ee27cc5f38f67174e28945718b7f17013dde36388b71b763d7431f83251b1a2cf43ec800b192232cc4e08af11e6e3cb47bb8bfd1e8e06f470c88ef1b622dac587893712a6288c5868bc504be34745888f1717a63cdc58580d9173620e47bf8a631cfe1d2417a8a47094e35e46b38d69163d3c5e7178f1719ba345a578ca0515e13dde51a89ab17ce3d9c5d38be1158a37ac6b081ff0d8e36ec7b188b71eba002c6488cb316d630e47968b0f14a20e2c4a9893b1a1e0a4468e8b11144a2a547bb8a951ec624ec06381ff1e6e29441c58f23076a31f46198e6f1d5a299c5d680d913513dde5de8f7714a20e2c7aa4f779a062c241498f769e6f36ec79b8a5107162e5c51a89ab141230ec6f28be7039a3d9c5d3854903fe27545f08ac51bd6270475c8e4b1cea1b1c55e89231ac230847968a3f144a0ed454a8c331eab299c5318f5513512af679b8a0917ce29441c58b971bca073451a89ab13aa2e9c6dd8ad50e7a31d455e8f8318423b4c73a4e7f925e39fc1378839194224a40fa80c712e211d4667497184de3c7c41c8ca112da2c0c4b8818c988729441c58b971726310a79bc9c11e6d3dc65ca8e751ee13cde79b8e1d136e36ec6188ad50e7a321c61386470022361c5298231155e3dac70b8c6c98633d8c6188923158a3ce47808ba49e730a245ca4c319862287479c8ac517ce381c5738ba6986336ec70e8c311f163d7279bc5ed1c392e564fb8b9492231c0c4884b95972a39d479b4e1d93823ae27b8cac512463ce2598cb311ee126a66dd8ad112a62b5c55a89a91c3a386c5d48b3d14463d746228a0d044e3dea725c9c11d7228d44d589d51b7615245f08ac51c0e3b4c7258c209c0f28d44d58e0692eb0ed44428c3e9c1f2a3c6fe4f65915637c24a9c9c1136a3ae2573ce751f062e927b5c9b51b762b5439e8f6b1cb52b8e54e8ae2977736ec56a83ff17753c3672c8be11ec23c326ddcdbb12a3270475c4dbb9b760ffc4a88ae712a63d947078be71ece04ac528838b172e29744fb89f3147e37940e68b7f0a922e045f089751746353c51b495193ee27cc7078ae712fe2dfc5c04ae79c1e36ec5f386c71cea14f47b28ba718123d9c41f8405160229441c58b9714ba28d44d58ae712a225745d18c731ade2f846f58f5b1dbe15246b081cd193a34a46f28b930c7e2f9459a8c8f19262ac45128b330b52312c51d8b27164627646d04ae79c1e27dc4f98ae71eca383c5f38f67025629441c58b9714ba3da47078be7174e29441c58b9714ba34347078be7174e3cec7928a249e7706247078be71ece2e9c79d8a9d144934365c981cd0a922f845d18d0d14493da651f8de5039a15245f08ba31a9e3da451b4ae796fe2e02647c459191d28de51b8c7c9ecb17b46dd4e0f9c1e36ec7b28f39146a26ac2f683ff0a7a28245fe8f4712ba2b9c49a8a9314ea3aa47b18a751ece3adc63e81790fca3bc2754cbd31d52129c60f4935926a2b146f589311eb635847b08ad31dae3d9c6b98ba702563b7c7398dff158605e431f8c7d1d6e39fc48f8b4d14f23b0452689b5130238bc03b8bde9daf3b5c5e98e01025636a4253838519ca16a460f4ae78bda25741ff8bfd14121b1c5738f63155a33f45ec8a75152204ac75b8ee718fa28a40ec4ea992ba27dc4f9812b1d6e3aa463e4e0f9b7629747698e0f17462a2c4b18af50d8e0ffc67e8bfc95eb1b1c73a4e0f9da6383c3638e749b7736ec57a8dcf136a36ec57a8f6512c62a2c55f89f713e6240c47a80111b662c844818011176623d45a289e313ee27844f98ec5184a329c3e78b111d8231fc4f289e114021f247698bcf1dca3d9c5d38b27144a009477b4c7f94123b4c5e78f671e3e2dfc63f4b2197fa3b4c67e8aaf1e0238bc64582851642288a6e7c9231e662b12491ca35135637ac4918d60926b2ff479b8bd31dae24d45034cfd93ee27cc5e78f67025638042e28b7f18fd383e4988f6118b634a40e6854917c12bd65f38ba71b762bd47078a2496433c2c12f8b911a39383e5f38f6702562a2c4b18e0f18b2228c04e8dfd004a059c5904af597ce2e9c6dd8af5157e28d44d589f713e631cc67e8d6f1bd6248c73a8d611e163dc46e78b910c8e00445d98ceb1916326c68e89ff04be364a6ddcabf14ba36ec5758abf15792bae79c8be7174e34345124dbb97462af450e4d0d92ba2f9c7b3812b1526383c7064abd9e162cf455e8d0d083e36ec6fb4f0b834a26d44814dbb829201f45054abd9722277c47a8f8b158637dc55e8497141626d44ff8dbb02ba356a7b8c9b512053c6e6ba8ba29adf29745d18ed314392afe55f8d6f05ce)))) (q (q (ReplayFast.packedGroup 6 0x28ca704c9511c113a9e4a88ea69d4325447504db792a236da487c951121d37866f089329cef39dc4994b9d92a22e724fdc95113f534b64a88d2c97032e044994a5792a2295a6acc9511ab12f464a88bd095cb25446234aa79706377263bc95117b22adc717838b172e2e742a48be1158a37ac548896c9e7b3cf457e4d0b97b21a945d34b058f4a1862628c9511c5e0e2c5cb8b9d0a922f845d18c511551369e6d38a42979b1c0c6c34c5192a238bc1c58b97173a15245f08b8317462d546288b9317a12aa662f8a8b1c0131462e28d869eeb01ec25049dd80f6205c54e84a095232a444ae8e009cbf0abc6c34dd5825226ea6bac9511aea38bc1c58b97162a37945ec8bd3156e27144e18f871d4226e46db8cef001637544a88e5f17b22adc717838b172e2e742a48be113ba378c6ee8b831aea3e1c6778b151bca34a45628deb125e3dd46b04e5f926625445ec8ab71c5e0e2c5cb8b9d0a922f844ee8de31aea3e1c6778ddd170627144e18db700223a84005874b0aea2b1458a8de5137234a44968deb1a4a24bc5c98e5f12a22f6455b89c5138631442e88ea1001636dc4dc8bd31baa2aa272fce5f179a35845828d0b18ee2dbc5538be515ca31945b287db0fca23740c18d829cbf27045698aaf16de397a6eacaaf1b02386c1d68c0493bb2544717838b172e2f6455b8d751f0e33bc4e289c31d42002c6968b151bca26e456b8bd3156a2b446228c1d0956301450189dc9aeb2544717838b172e2f6455b8b9d0a922f846ba8dd51bc535d662f8d7516223c2a6eacdd51c5e0e2c5cb8b151bca366c1608cbf1726393409489ba9bab2f645d34b2592a22c926eecbd9156e37a45958f869b3725445ec8ab7138627146cd4e4d97b205ac5d34e9392be317c7494edd85123b7258ac95117b22adc4d28b5f1c12352265fc9511266257c5ec8ab71c5e0e2c5cb8b9d0a922f845628deb1a4a32145e984a7138a270c4e08ea1120e36dc65f830f0a6a00443e587ad1bca2c545008e4d1e162c4460f89091bfa048416687211b5637746ea808b1f1e254449984a717b22adc4e289c317a638bc1c58b971c9a257c3d689091bfa0b346248cbf1bca34a46db87cb190a30543a9829f1bc22f947ab8f3c9f1f3b3c2f68f8f1c5e0e2c5cb8de50bda26e457d8d071cfa3cc2683c93317b217b44e08c8517a637846838f570dba30ac57f89ea9f1f3e3c72482890b52331466f84a113222fda7c7cde11eae1b74615891313d53056080841719613c2e4a889331c5e0e2c5cb8bd9156e32fc6f289c513862e742a48be1158a36dc483895f1bd634946428bd3094e39347858b010e5217b46f08ecf0dc23a3460a8eda9e171f2c5ec89bb174d2c964e289c31b35279e5e9807d13cd2d462738b50944f2c945134eaf9d5e24ca592c933164a3aba6c3c93317b227c46428b809c5f2f647248d2a9bc72e8c6f48b2b1f0d391e6f58e4692db35847c349b392a22e7271cc9a71d9e2ca24eacb7f164a303a69fc95117a2275469f4c8d931a30145e94f1b98be1cf478d4da79b4e37a262fc95f025639243ed8bd318be1c842538909183e2a3c646893f1bf9300e5218ba31bd127c65ec89f1174d3abe6428eaf174d39665028bdb17a526164c28b3317b234aa771c96912de121260ccc19130f26144c38ee29d1f27fc0a48c9a9b7736ec7478a251cb234aa6afc3f71abe27fc0a48d1a9e8724c47a14d1189d234426cfcab313fe367a563c9b9075a2b1a79ec2fb1e793cbe54e81891e5d3b464af8ed098cb300c6324a6d94da38e257ec9b315f92c0e4b68b02974f36ec5d38de2990b2e9c2aa4a4d92ba29327a9cb0f1ea53a9637b8ea49ef324747bc4f85923a3e125a7c671169d3a5e4af8e969cd739ac5ee4e47925a391a7c3cc851f0d2ee64998bdd1ece04ac4fc89f515262dfc5c082af1c192eee525854917c22ca44d3895d12c22e8c7678d271a49254e525854917c239446b08ef51746349a78ccb1105f9289e6078f19144d29066078555164e2e9a5eacb1517a936ee5fa8933926625466dd895098eb13e47b24a51951e059c6274dbb9b76294439e8ad518ea29045288aaf12a6270456b8dbb0e7a2eec56a8ab50c9e0ccc5e38b49177238bc6c38b3f1b1a1d2c18e80111e163e3c72d8c6d1a16385c43b841f05220c0c6fa8ce11ab601dc1cd8487144635741718ca29483254c56b8dbb14a21cf455a8a411be225ac2b688f51ab6050c5224c758d8e31d478588530ff2282a528cdbb14a23c045628b9517a63d8c50380c7143a3cb46218cb317ce2e9c51285a91e4a3cdc4fb89f3193e3b1a780ca511e023cdc6dd8a5d170628d44d58deb1262381c6b08e75179e3dc47b08f67174e2b447968f5d18b6031c5fe800b1a523c8c5e38c91039a31f42a48f8f1e8e21e43f2893b1e6e2c4473783b5144924ee49d8def16ca2bb46a04f019e022e547b18f8b14393c065628e07179e3dc476f8ba69ec70a247b14a519e022942659c9311ec2316c69481cd0a922f82528ca51158a1b1c6598c6b1efa2b8c5e98cbb114636ec69b8a1d16723bbc5c88f33174e30244af86c71a6e2dc449d8a491d2e3c345d3895f0d8e36ec12f8a3b16a6292474b802514493c36591816714493cce78585fb17ce2ff45e989f71e6624447864a518d8e32cc6358f7d15c62f4c65d8f3714a20e2c5cb8a351356) (q (ReplayFast.packedGroup 6 0x35c47148f3117b22f6c5538bd31cb2301455b8d811d42002a798cf31064633fc68180dd161206cc6f08c69113a110c5b68d1c93fb397c549895d1c01393672f8a931aea39340938e0c965b2b447518b2d1c1539665ed8aa71c5e0e2c72c8e5f17b22e9c5cb8b9d0a922f8455b8de313ce396458889ff15a231446f789fd1a36366c1604c5193fe314272ccd751cb225fc6c34e5997b2396462489ff1c5e0e2c5cb8c85156e2ec44f38d3f1a522e4c6858e2719262e9c1fb897317b239645d88adf17b238bc1c58b97173a15245f08ac5156e2b445698de31c8e31dc76a89dc95bf205c6428c491c5e0e2c5cb8ab71a7e2e4c6948e2719262b7c5c08a9d13fe2e9c7858d0b13ce0fdc68d82c10a3a2dc45f58a3d17062f644f38e2f07162e5c5ce854917c22adc6fc8e0b16ce378c4428b5d1daa23224b9cd1b1bc2305428e4e279c4e2f646428d75153e27c45c088f31c692b7e56f89e713fe342c422897300ee388a5d8cbdb154d389e5ec8e5917b638bc1c58b97173a321455b81270ce6389c6f089dd1762369c5198c211a962b3c56a8b7516ba293a5d8cbd91cb219cc6428e271bc22774460812718922ec44ae8a931c01369e5ec8e2f07162e5c5ce854917c22adc6d38ad115a62d746014bb197b638bc1c58b97162a2e4c5d889e7154d2ec65ec8d0b13fe2f6c55b8e2f07162e5c5ce854917c22b146f58bb1165633bc6b08de91f1e2e8a5d8cbb11a162c546948e2f07162f4c6ba8c7100162dac74783ff00c6319c5f286e11f093e3e7b28bc716e2002c1608f8f1bf1277654a89dd1b0d389e58a8673024e2f6472c8c4917b638bc1c58b97173a2adc6948b931c4e3d5c5488b5d1b4e30847228d4a9c4f39646248e2f07162e5c5c9889d1a162ec474782c117d6389a7abc89d1a162f6c5538a7f17b22f4c7ab89ff1cb238bc1c58b97173a15245f08ab71d1e2b44569851d174630546f48c9314860a4c54f89929c4f31c45e94bb1954e2f6e5e98bdb1762389c4af8a971aea39242538c1f12122a3c0908d771af61eb41448d23120229a448f8dd11b5617643a189891e8616843108c629b572f6c5e98bb1094e307c4848a8f051237446ba891f14d224043d68dab011604846bd8d771c4e257c54b8cdb1d2a16843108c629a472f6c497892d1c4e39241448bd917a62ec44848121094e307c55b8e2f07162e5c5ce854917c22b146f58d251aea319415b8d2317b22adc69f8d291c5e0e2c5ed8bd3176224b44848dab125e389c7248d5119262e5c5ce854917c22b146f58d2518ca0adc1448121094e307c6ba8ab115d217643a189891e86312462f4ae997a624247138d751c922ba45ec8ab71a7e34a4717838b17b62f4c5d8892d121236ac4978d5119262ac45cb8b9d0a922f845628deb1a4a319415b8289011604842538c1f1892317c74a4d239c8e060c03d8d231e8639644c487431e09318e6c3897f153a0d1c71a8c631ad616d45378cad06ca10ec63789251a45336e5e98d751c922ba26e8cdab01161c846e88d7514c201ec66d8f43128a1d0c66a4ae99cb23c144c44c5f98be348c5c98b091bc62ba468588ab15aa2f246794d518512022c2538bd3183e2ec46ba84591aa21e9474a8e5897b735d45ed897f1b0d2f6e4848dab094e2f645e98c1f190a37846ba8bdb17b22f4c6428de11eae2adc717838b172e323462489ff1a7e2e4c685889d19362c941604bdb9cb22f6c7328d5116162f6455b8e2f07162e5c69f8d291926267c7138d75179a39346c3499f97262f4c7ab8d0b113a0dfc6838b6b0a6a33c2481c9b51205341e12f8d1c98bf2a3c4af8c5f1b0e0abc700490992be1eb44844f3197b22adc717838b172e2e742a48be1158a37ac4b64e2788c2257c3d6890997a6129c60f89091c1d312664689ff1b0e35d40c48a9d179a25fc71a846114a219cc5ec8ba7191a38bc1c58b97173a15245f08ac5190a2adc5538f0b1326312458485a9076a1084010895d1bc2391c7138de29e17279c5ec8e2f07162e5c5ce854917c22b1455b8a7f15262a545448de31c8e08fc7858b8316ca12946f78c5196e20b0411f83f71a3539364bf8e4c9f1f1b9c68d4aa79c5e0e2c5cb8a33154d264e250899305f931266248bd917a632142d48de11eae008421083b5161227fc7c78c511e622f6455b8d071bd22cac7c34c4997b22f4c64285a91bc23d5c0108421076a2c244ff8e59156e38bc1c58b97173a15245f08ac51bd6389c5218d611a962f446948c930f2e305431f866b17b22adc6f48b8317a632142d48de11eae2c246ba8e2f07162e5c7ae8cf114661b1c5288c67059a31244cf4e27956a2f4c7ab89ff15aa389c6948b149c4f2b64717838b192631a45708797182a2ac47128e27029a2b244de8a6d008233d2798ce2f1e6234a45e88ae51552379a798cacf0716324c6348c15156201040a68cf49a0f38bc1c58b97173a15245f08b83174628cc5b28c5f16b9314657d8bd91c5e0e2c5cb8b9d156e290c6a58de918a230827c7cbd917a632142d48de11eae10841da89ff1f1e2f64717838b156e2b0c31f8c15192634a469f4c1595c21e5c7194f8f97b238bc1c58b97173a15245f08ac5156e2b4c7234da79c5e0e2c5cb8b9d0a922f6455b8ad31596369a726ca9d031238d265fca9d068e38d2785cbd9156e327451e863e99df25446774a3392a2) (ReplayFast.packedGroup 6 0x322655b8a25164e233c73b8c0913062c8c7358b1917de0e2c5cb8a4b139a273c4e88bb919122c4455d8c8916222adc5128b27119e39dc604898316462c645a94abb95ca28cc6108a4f14b628043948c9b05822dc46f78abb1372367252dcab714b634a45888a2517b219d45f7838b172e273c6f2825f1b7a14d46a48b93113a347416081dd16e236645b485fb1c723de45f287c116f2107c4d74d49956e2f644fc89f51e5e35226dec9cf178e2dac6de8def16d2347456a889d0d8e2aaa644cab7164e32245128bb9119e39dc604898316462c645f7838b172e2f644fc89cf13a227d412f8b39092e27046fb800b064a2cf45b58dbf1b821f642ab8dfd1a3e34744ed8c3909f22b444c68daf1dea30445c18b5517a22e4c7978b7f1701304668e84f913822adc5128bd90bde07fc5f7838b1ca2349c6b08c11152a2f447098b75177a3a946198b0905263d4c6494c39892e37dc0058b6b04be347c4ed8d1d13a2273c6e08557167a1f646e48dbf1872270455b8a25149615245f08bd90bde07fc5f7838b1ca227e44fa8ba3149e3a0c6938bd11a5226bc64589031696181c6b08daf1ea62a545b28c931d4a13244bb4b39956e2c9c6448a251772233c73b8e6b16322fbc1c58b9714962b945198c211706293c683cab71812260c591825f1a0e2dac29a8ab714b634a4604898316462fbc1c58b390ce21b1c6ad8be496730b0459c81dd14b634a45da825f17de0e2c6ca8a1f083e2de45f289511c7226d46874d959b322ce46ca8e511a4e34a412f8ab7144a2f640638bef07162e5c4e789d10aae26bc50a808f120635845f285fb17260ed47918e6f1e91341e52d8bef07162e5c6088e3912c204046578b93113a13e46834caf923a2adc5ec8675045a32ba608cab7144a2f645f7838b172e27e44fa86c71a3a13e45c98f2f16fe2e026adce3912a32adc5ec86751ef126be4e08951135d322655b8a251772233c73b8c0913062c8c7358b1917de0e2c5cb89cd13a232246ad8bef07162e5c5aa8a3317a22b4477c8c111d45356e5c18d5b156e30244c18b2304be2fbc1c58b97139e274424b8ad116fa3a8c0058325167a2f1c5b58dbf0fb22ffc7278c2b1df228fc5e88ad1156e30244c18b23092e349c51289c11c26263439e8671135d356e5728de51df2280428e8ad71372356a4c6c9c1139e28544d789518f822adc7c189510eee28144c68eb3156e289454d8bdd1ece10145f7838b172e2ca452589a7134627d467b8d1716122c2c01c89c912662c243bb898d1d662adc5128a9b17ba3d9c19a8a4b13a627e44d189cf13ea36246c58b3f1b1e328c36e8b171bda34544398e151c221c646068daf14fe2b3430c82fd004a308448b8e8293930c940ee89c9062e33224e4cdf71856347448989c912b62c5c6a68d3b004a37146488c21188e37b452d8d291df234547678c9310ae24745c9822d168d27260ee8bdd1ece0cd44e989cd15ae27246998a7f1e323472709cab717b217bc0ff8e5113a6273c6b08c0d152a0ed45ba8ea5186532265f7838b172e27344e88a4f1d0628cc5e889df1bca3be450082c1137236725dcc95d1771320e4e989f9139e089c6418c890142384a755c9f913ea0abc6a44b53939e274412f849713822c1c0058b6b1b7e370468e85571bfb19c436389ae9c132c4458484a09a932dfc5c04b5f956a34ba660c91d101a33024d2c9a516be38246a4493f8dc23aea702ce05127e37f2595cc4d120d37a66f48b2b1f0d32de48e86e1196d26b660f88a317f53d665c18c1f02562f847ac49b1936226b46ad4b07892e37da717cb9707162c24179821b178624c46078e2f1b762c1c6ba87031d022d4c4be8eaa960f2e5c1c58b0905e6086c5e18931181e2dfc6958c09091e2fbc52b854917c22b145838aa5172e0e2c58482f304362f0c5e98931181e2dfc695848f160e3e0c52b854917c2262c60c8b5913a92a967558b231c8e2c9c7c185491b762a947178335152a298c4c98bed16220abc58589ff17c22fbc1fb8d1b058214745b88e331582382c6f14b079262303c6dd8aa514d62c1c717833504de07fc4798979170e2d4c51c8a9514c63aac4c7892d05fa2a646698b031a8d3a063c087031d012c0e581818d1c7616946814b599c5e36ec5f0897d11462fbc7408b11055e378c5968bfb18422d6458f49d597de2b146f5896c96a724c46078b7f1a563e0c6048b231b762a94717833517de264c5448a951526391c1fb8ac518e62f84524823f0a922d4c394890e970f2fbc3c08a57170e391a5d3c9d5174d2d0e429872918562d0c68c4d759c5e289c7978dba963f37a45958f869cb32b244774c1f894e2f645e98c1f1cb22c7c54d8d75130230145ed892d156e38bc1c58b97173a15245f08ac51bd63494642892f162a2a9c72f8bd3180a279c5ec8ba7047e2cb272fcde312ba2a4c72f89f1174e2e047268b931a1627f43ed81271bae32fc71a8c6511e605e44a68d0914de35dc4488bdb154e279c717838b172e2e742a482b70306338c6ee8d8317062be45b28805159621a46fc800b0c363732684c9371a1125362538bd917a6396458f8a9b190a27c45c08e5f1aea26044fe81271c6a2bdc497892d156e38bc1c58b97173a15245f08ac51bd6349465f8c651bae15c458a895d1c9a2e4c6858c05174e2244549894d17b62a9c4f38d291532))) (q (q (ReplayFast.packedGroup 6 0x2adc5ec8a2516662c9c55b8a25151e32245ec88a3181228146278b2299bf2adc5ec8a2516662c9c5f7838b1cfa2d545e88d2919be1e946498ae100f630245028b2315b2228c5cb89d3139a29445198edf1caa2adc73e8bef07162e5c6048bd9144a2ccc5938a051646228c5288a331dbe2d545e88d2919be1e946498ae113fe2b644e689d100ee26d47484e559caa2ac45698e591939395655b8bd90cea395471c891d101a3aea66fcab717b220fc6448c09144a2ccc5938a0516463a562d08e950e86337a73ecb83156e39f449f8edf12262adc73e893f1dbe277c5c18d271a4a2f6433a89cd13a23d7473e893f1706349c6448ab7144a30245ec895b13b627fc5008b2713062a6c5dc8b231a9a293c5858ba915662abc55b8c0913062c8c54d8e511ac22a546928bef0716307c19a88a30bde07fc61d8ab71812260c5918bef07162e5c4fc89f5183e0cd44518ef7147237945888bd116fe2d54429825f17020abc3818a4f147e227468e8bfb058214745728beb15a2252a61dcc931a5230ec5e889811a9a2c2c49c8bfb15ca3d345838daf00162cf45ba8b6b0fb23a942648d111c72097c3638d1d1c1233c27aecf5d0016272c6e58b010d8e248471c89af17762d827aece7d127e2adc76f8a2517b204ac7ae8ac3149e29fc7558d12922739dc4898ab7144a2f640958a931d56344a489ca4f12262b4455b8edf13be349c6928bd90cea2fbc1c58b97139e2f1c5ff8def16223bd45e38c89156e28945ec83351ca227344e789d1136a30dc6e58d6113fe2a5403d8f45164d3bd671c8ef512c204043708aaf198232c43a98ac31dfa28fa489c00b1eb9272e5b589c1156e3b7c4ef89cd13a2372c68f89cb1226097c3738df7064a2cf46c687d913d539f66448ab7144a2f64451895f151e381249fcbef07162e5c572893f1bca39f473b8729156e3e0c50089cd13a22b5c4dc86dd1e0e2dec6ce8d8b05823cf273ecae517de0e2c5cb893f1bca2e0c6938d251cfa38e44b08a0115ca34a455b8bd90cea2fbc1c58b97139a274456b89b90dc236741608edb1602219c3a98be517263a6427c894f149d24fe5c18d271a4a39f471c8ab717b219d448e893f18ae2e0c6938d251cfa38e44b08ab717b219d40808cb717062adc6048ae5149630845da8a251d56293c52d8b2313062c9c4ff8b111a4e34947c18d4316a532de65b8e7698af2e0c6938d251cfa38e44b08a4b18422b9455b8a2517de0e2c5cb8f830202315c6a18caf1a0e2e4c59384f913fe2d4a49fce77101a24fa5a9c28516a6326a52dcab7144a2f645028b27166639dc7c18a5a9cfb292c6108ae51706349c55b8a2517de0e2c5cb8c0917b239f45728bef07162e5c5c18e431bca2adc6048a05164627fc56c8a4b1842349c6448a2517b20cd472889cd139e27444da8d2f1692315c61b8d611be62adc5128bef07162e5c2fd8d49172537ce6f98b69159a2c4427c8b7512ea2e4a73ecb2713062a6c5dc8b23149e39f44da8ad704be322455b8a2517b20cd472889cd139e274450085ed1b3a28541608d611856329454a8e7716223dd273ecde5166639dc7c18a5b1a0d315e5278eab18ad390e4ff8ad9139a27445da89b70bda390c5bd88f51b160eb47838e7d15f93bce54d8ef299132adc5128c091912281459188171cee2f645f7838b172e27e44fa8dbd16aa2f4455d889d0e522e4c6f28f2f16fe2e0255dcc8916322b1c55d8ab71b7a2d545e88e6b17de0e2c5cb8a33144a32244ff8b19149615245f08bd913f2273c4fa8de5182e2d945ae8ba31b322e4c7978b7f17012aee55b8dbd16aa2f447358bef07162e5c5198a25181232245028b23102e39dc4ff8b191a4e34941428abb1bca372455b8c09140a2c8c5688b4f1eba2a0c580863f156e260c5938bef07162e5c6f28d2917b2031c4e78bff1bde2e4c58889ff144a30546668c929b93350c6e48ac31bee2b043738a851c45350e6948ab717b219d45f7838b0d8e38e448e8d429b932adc5128c091912281459188171cee27fc58c8bd9066a39444fc89f5001618fc59e8b6b1b9238cc3ec8c9b150233c45888c8b16121c644c98a951ac136f66448b19158e36f45c18d271a4a2adc5128c091912281459188171cee27fc56c8b1917b204ac5bc8b010d8e38e44b089af149e2a4c7558e0096f32de45e88dbd156e28946048c89140a2c8c40b8e771632305c5ba8b5d169e293a4d7cf5d1a4e349471c8961156e2f6433a89cd13a2002c6e5892116c12d3e5028939050a3d740058325167a2dac6c687d9169e27aa5aecab717b204ac7558b5c982f32244ff8a0516322b2c60b8c791b6a320a5bccdbd156e28946048c89140a2c8c40b8e7713fe2c645ec812b17de0e2c5cb89cf16f22fbc1c58b971bca2adc5128bd913f227d47978b7f17012de65c9889d1b32293c5498eab12ba38326cccad117fe2d2460b4dbd956e28947358bef07162e5c5ec89f913ea2b9455d8de51b7a2c4462b84f917263cbc5bf8b809b7b39ac5728bef07162e5c55d8de51a522e0c6938d25156e28946048c89140a2c8c40b8e7713fe2c645ec8675050a2d4c64d8b4f0d8e2f947bc8e3898af2adc5ec812b149e315c4ae8e0c96a72e0c6938d2515b22adc5ec812b139a273c4e882c10a3a2dc46ce8e33136a2b0471c8def12c2293c62b8eab1c012aee6448b19158d) (ReplayFast.packedGroup 6 0x34a45194f83964a0b02603cc071f0634aa652cca51b763cbc5134b499bd625b2652cdbb17062e9c5aa8ca5140227fc4878c19169238145478c2117a62cb2652cba7194a08fc6ba8e73143a2a3e547895f126234ac5f78e7c9ce737a47398ba2994b37a46528a891bd232946ba8a271abe2e8c50e8bef126234aa544ca891aea28744af8a8f1cf92a267398ba29abf1c0c4ae8a931c192d265c18de91aea289c3818b550a9230846f38be112be2e8c62c8931013a34ac5f78e0e994b289c3818a9d174e32945a48eb11c16357c5448ad51de636b45f789311a553bce74b8ef3158a29fa6d6cb83144e2e9c4078ca516922da47058ad51d62357c5448dad0e062a741fb8afb16aa28cc6108a1d17d22e5c4878ac516ca29fc7798cd116322c5c3588d1b1b722e8428e8af90b86354c5a28bd1199e2aac57e8b0115ee26dc3e44a7f876a391a652ca27174e203c3818a9d07ee1f2c68d8ca516322c041968b9f0b523bcc61f8a7f162e37bc1998d9115f22f42544cb83151e2a245f48b64930f261c6f54ab7973a15245f08ac51bd5327676f8c9c99732b444078cb8930f261c5624b83970637a24c3c98717c13a5606e8e949c371b7470d4e95930a01ec64288171d29379e5498a8f1bcd357e6ba8ad11c0a2f4c5d38e0b165a193c5b882c11abd35d65138d75156e31cc4988d2b1812303c6f48ba317c215245ce8b97121e304c53f8acb15a636ec5248e470e062a741da8ef319a2264c3588c8516462e844be88cf1c5e3a0460f4e2f973e2f0c71781d509ce2d0a609cde9156e2e8c5f08549121e2e746398c13161236ec1da85a90842391c5cf8bc30e522d42609cdbb1bd22adc5d18be10a92243c50089311a5630246078bd30e062a746098a89149229cc750800a98273bcc4c98c851646233c6098729173d2ade55b8a931b752ade51385c5156d2cae4e289c316553c7e78f8bc29d272a2c7494c2d926234ac4d08edc9a271a945d34bd39dbe052403e8bd31a552f665498ab7055e289a702c23f174d37563528dd497df36ec7718025164d37be11f8dee9d2f287474b8a489d2b2fbc74a4e7d9cfa381254fcbd9153d383e73e8e0e956f2adc689499397b2264a74bce7d1d2d2c964fc8b2494a339f45284edd9cfa3b72723c9f91c8d3c7e78f8c1e9e5f3cbc60f4b41956e2d027a0ce7d1e8125ee4bd8c1e950f307c2648a8703fe17bc6168a6f19c53b264fc8ec89da339f47684e73956e39ca746ce7d1d19246e73b891a9ef339dc7bc4c8999123b32526ca4d183d3a9e4fc8ea69dd739f47754b339666307a750c9f91d4136de4fc8db69a7b34f460f4e2b9c56307a4d2cde5134931ee63d89a493f727e44fd4d2d93f234b25c9cb93134935664fc8d589bd727e46f5495992b2307a5b0ce7716c1316655b8c589c1b2adc7064d059cee3412779cbd9094130fe5ec8c3e99af2fbc66b4cd197b20bf25e8cbd119a1333e5e88cce92df32244b789691de534a673e8a8f12be38126f3cc211bcd32166948c849dd339f47744dfb9cfa37ec7018a8f1396378418384f51cad272e5128c849ee73e0c44e8d1c9a5330245c0cb271645313e4fc89c5138635624facde917c22e8a779c91f068e1a225ecc335183d2fbe41f8c1e9913101460f4bd1818e307a73ec8a3183d2ade0958c1e9cef19d460f49cd97d632725b7c9f91d42002c5b74de993f237a25dfcbeb1585386e4dc8e1a934b27e44d24ecf93863b3c4e289069cbb27e45924ee3983e228c6048a2514a22c8a4c3cb9d0a912c9e5028b2697a7261c5e94c1998322f4a5facbf5148210147714bf58bc62fd42538e5d177d301e6038bd29caf395c5e949f993f22c2c4e68e77156e39f45aa8bd1191228945f7838b172e2f6414286dd164e3bcc6f249f99cfa2fbc1c58b97156e273473b8b5517a228945ec89f913ea313c394889d1bca2e4c7978b7f1701313e73e8bef07162e5c55b8c4f1466273473b8f831a5214d42318f7313b6272a694ce7d17de0e2c5cb8ab7189e28cc4e68e771f062d545e88d29191230245ec8a1317de2adc73e8b5517a234a44e68e771f0633c468b842318d22c241c58b97189e28cc6448a2517b20cd44c185d7164e30fc4ff8b1119360b047c9851c94272c8c5028a13142e2c9c6fb800b0c7e2dac68f8ef913b63bdc7c44c4f956e28945478c8917b2228c4af8e04939b2adc73e8c8917b2228c5f7838b172e273455b8e7d16aa2f445f7838b172e313c6f28a011dbe277a4e6cedd1465277e4ef89cd13a22b1c4dc8dcb00162c1c69a4c4f956e39f45aa8bd11a5228945f7838b172e2f645998b2713fe313c5198edf19262adc73e8bef07162e5c6278a331dbe30245ec8a2516662c9c5028b2319120cd4525854918f239f46448ab7144a2f6419a8a4b0a9229fc5658e9098f32b0c4778c791b6a320c5b28a891ca9324e6498ae100ee337c71289b51ee5337e66f8ab71cfa2fbc1c58b97189e28cc76f8c0917b228945998b27140a2c8c56c8b5517a234a46448335149615244e989cd15a632744778c791b6a2abc6418d9f15922d946498a81151222145824cdf956e39f45f7838b172e313c5198edf19be30245ec8a2516662c9c5028b2313fe2d545e88d291912292c2a48335138236bc5b28a8916ba221454f8c9315c201dc71180dd12a53a465b28e55910a2a7e54f8b04989f)) (q (ReplayFast.packedGroup 6 0x1472526cc4f11e92a5e54b8a8b138a29344bf8eae92c727144b18cee951727145458cee938b27145d18cef1d4226b45a44ea1989e193c750874b0aea2b5461b873d046239824e2cba3138a33bc4e18907156e26cc4b68a8d1d19270e4e189c5189e193c6db8d2d120e26cc5c98f6502d600a44fd4b9397262abc4e28cef120e26cc48e8b60955f26945578cef12ce105c3d68dfa9367270c4d98c4d0a923b246924aaf955e386a54bca9719df2e742a48cef15ae2bbc5b78f5895af2e8c6778ad715a2313c3278ea1188a2ffc5c98ac318363cbc76f4ac39d42002c5614cef99de3e1a56bc9c3138a2b5c4d289b91d42002c6db8ad117022d7c5018c1d1a693116568800b06a231125c0cad11d42002c2558c44981300940b38b8118113b7e76f8eae96c3259c1168b60930f2e5c4c34ab7972e2ada496c92d16553d667ac8de893672e5c4d94f1b9e3637a2677cb9713f233ba4d2cb97134931364968c4c973b2e5c5ce4b93972e2e4a497c92f125a31925d1cb971bd22e742a48be117452d265cb8b9d0a922d245f08ac4972f2e5c1c58de9194a2e9c52b854917c236ec5aa8bd917452e9e5d389f51baa313c28e4b5596aa27d45e98e0514fa2c941604b55994a38145aa8a5717062da45b882c11f212e0e5c18e0b1da228745628deb1a4a2fa4496892f194a2d5452b8e05173e2cac5b28ca516aa295c7028eb116e20b047c84b6596ca2a1c5938ca516aa295c5b882c11f212a1e6f58d250fe22a1c48d8c64950f23745434ed1994a2d5452b8e05173e3b447a08ac514923ac45b882c11f213d066528b5514ae3d045b882c11f213d066528b5514ae38145cf8b271e8224c44d08d2a9f2327d45e98f9096ab36ec5c18b9f1c162d5461084251f052da62fd8b69101e2e9a705cba71c0a382a593cf65169127d65d389f5164e3b745628e0b143a3a5c627864e9d2f3ac474b8bef126234aa76ecb831dba2e9c593880f1e3e27d41fb8dbb16aa3294497892d1bd6391c4988d251a5631944878d291c1626b46108a571ee60b045b88b690bf63b3c48e89610a2213a4682490f970624c46958b2713ea2e9c6dd8bd316aa243c5478a0518422cb460c4e0b97a62cb45688c1918a2382a76ecba713ea0fdc5e98ca51dba2e7c63d8a6b158a3c7c513891f068e34f263dcc7b113a347472e82c09a7b34f45308b4894d73b745cf8b2713ea289c5358ba707ee2f4c6528be10a92295c487889d12fe247c68e896f058234ac5b8895e9dbb2c9c5138a6b174e36ec5e98ca51dba2b145f0854914ae243c4bf891f166625bc5208d2b18a2257a76ecedd161e3c7c5138dbb12fe25bc6948b489dbb24c45c1890f164e27d45d38dbb17a62d546958a051832290459688cf1dba30824afc95f19722872502cb83121e329463d8b2713ea2e9c1fb8bd316aa28144ff8ee31a3630841608b7119712c9e6f48b271e3e36ec5d18c7317c215244878c0f1bd22c9c5d18be10a92243c6528a57173a31cc78f89f5174e0fdc5138dbb17a6227468e82c10a3a2dac5f58e47126234ac60a89ad160e287260acc191dc627fc50e8c15178623cc531829317da2efc5858ac11c45303e5cf8e4712623a54607495f9b762a5c4af8bef12b203dc7074b2797b236ea78fcde913ea2e9c1fb8a271b762f4c78f8b9f164e243c2a4892f125a2f845628deb1a4a2fd45c18b27121e38344fa8f1f173e2e9c1fb8bd316aa31d45b882c11a3627fc60c8b2d185a30825facba317ea31945c18549153a2d544ae8a9318b22d04157897b013a2d947158ee9159e256c6108a731a352c9e4fa8f1f173e2e9c1fb8a271b762f4c599897f164e383463a8c4f0c9d2c9e593896f181e290464289ff1d32346c4e682c0964f37a46dd8b3317a624c46958a41164e27fc7718d1b05822fac7538bf51746327450e4bf592ba2a4c0bc8c589c1b37a44fa8f1f173e2e9c6dd8bd3194a295c63d854916662f847068ba317ea31444988a4093eb2e9c6dd8ca5047e1a9452b85491c1a27d278fcf1f174e0fdc5e98a2b113a34745b5853503ca03646784a2b9bd22e9c1fb8dbb17a632945c98a5718f615245f08ac51bd638346928ba317ea2dc41608d1d0ce21b1c5158f791d9d3c7e6528ba7144e3c7c1fb8bd3180e32245804c07983227fc6448d1a9e3f2c443528b931e3e31ea644cb2505812fd656a8e0a96032e9c1fb8a2717a6329468d8d1d12b62c0444e86c71726295c63d8bc30a9223cc5f08ac51bd634945fa891d1d9d2fd65028c8917e929ce1608beb14e52f4e4988bd298b30abc62c4bd396322f4c6038b9f130a28346078ca51f06295c0948d1316fe26ec59282c09f072e0c5aa8edd184128365c18b55121e3b746104985970636ec6078c07173e2f4c58c8ca516aa26145208c8513fe28347c18de714a228745198c21158a295c54f8ca514ae381455a8dbb173e261452089ff15b2303c74a8b491eca2b54558864f178e34c44d889bd1ab12a7e5e184590f4a2a7c66b8a950db62d245ea8a2a953f11643d28a9f1336335a6f3cdbb180e2e7c4c28c0f190a2f4c74ccde914a2383450e8ba29a53303c74a8b9e9c1b2a4c4ae8a27055e38327c1c9ff1b76301c5cf8bd316322c042818f831a523a645c18de9194a2d545888e051a26295c2a48c211bce2f847758ba3096a258c61f899d1dd134a65c18dbb1456) (ReplayFast.packedGroup 2 0x173a2adc69289c5125d2e765ce854917c226b45a489871a4a2a2c58c8e8d125a26945008a4d0bda2c446278c9a934b2a2c4d28c0914492c465888f1b19dd26964d2891f152d30266048cee935b26b46774a8b99de2a2c4b18e7c938b27147498cee9d1b2a2c7468cee949b29346434c4f989e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x106040000000000040180012000004000040440000000040400800480000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x106040000000000040180012000004000040440000000040400800480000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ _s 14 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
  have b124 : plus l z d 124 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 124 = true ↔ _s 59 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
  exact peel_all [8,31,34,47,58,66,102,106,114,134,157,160,175,176,186,234,241,242,248] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b15,b17,b23,b29,b33,b51,b53,b57,b67,b78,b80,b87,b88,b93,b117,b120,b121,b124]) rfl
