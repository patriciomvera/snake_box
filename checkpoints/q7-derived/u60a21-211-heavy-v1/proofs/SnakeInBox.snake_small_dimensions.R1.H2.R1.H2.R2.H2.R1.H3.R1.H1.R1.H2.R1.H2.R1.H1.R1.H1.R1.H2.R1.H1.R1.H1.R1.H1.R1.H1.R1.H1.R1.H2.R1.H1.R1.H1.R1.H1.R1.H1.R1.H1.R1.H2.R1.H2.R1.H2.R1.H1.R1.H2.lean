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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 39058595863)) (leaf 48174819)) (.fork (leaf 17043571204103) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 69823216607263)) (leaf 1188499817268446144018875940960)) (.fork (leaf 31339638497305) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 454113813233)) (leaf 4588031)) (.fork (leaf 53795217) (leaf 133))) (.fork (.fork (.fork (leaf 4374809) (leaf 30239724199943)) (leaf 970605442699177659059233914888)) (.fork (leaf 140204713140347) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 35738356146207)) (leaf 4407731)) (.fork (leaf 453979579121) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 58384681) (leaf 836910939368709853920291733522)) (leaf 47832446984199)) (.fork (leaf 141303956250817) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 47240817) (leaf 649)) (leaf 955748349207967563039883952259)) (.fork (leaf 99516339658901) (leaf 4522489))) (.fork (.fork (leaf 4571585) (leaf 121510062301261)) (.fork (leaf 35737953558581) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(monoC false 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 2 1 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 139105067032699)) (leaf 58186665)) (.fork (leaf 4374801) (leaf 4342113))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53762445)) (leaf 99513654485013)) (.fork (leaf 4358441) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 445120127705)) (leaf 693292364427837485998026178568)) (.fork (leaf 127008828317795) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 841863304062557166928214392852)) (leaf 46440415236)) (.fork (leaf 136905372803273) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1138976170440675999679115264076)) (leaf 98)) (.fork (leaf 444985893593) (leaf 42414448713))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 87421711769627)) (leaf 132506789159081)) (.fork (leaf 583) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 72018481422339)) (leaf 866625127531766708720460546126)) (.fork (leaf 45636067449) (leaf 734096635537178628))) (.fork (.fork (leaf 136901614280873) (leaf 136904835915977)) (.fork (leaf 792339658304644129070137081888) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 881482221023039860632889884708)) (leaf 1010224360840251973481320841240)) (.fork (leaf 4424177) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4555261)) (leaf 48933703852103)) (.fork (leaf 426461586213) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 141304224686305)) (leaf 1143928535060736335292688089166)) (.fork (leaf 1168683104938148213610415063128) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56924943)) (leaf 89620063739907)) (.fork (leaf 101716973494325) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 53286355050)) (leaf 46732801122309)) (.fork (leaf 123709622509781) (leaf 4358465))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 437468783299)) (leaf 52617555)) (.fork (leaf 70927023611969) (leaf 50239455)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 56875785)) (leaf 114912724066449)) (.fork (leaf 57105189) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 138003407790235) (leaf 5218911)) (.fork (leaf 51861669) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(incC false 28 57 9 (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(endC h 40 false (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC false 18 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC false 27 8 (by decide)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4440477)) (leaf 4456887)) (.fork (leaf 123709085573265) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 140203907735783)) (leaf 42336097181701)) (.fork (leaf 95117218521101) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 50960439)) (leaf 35737953542169)) (.fork (leaf 44) (leaf 4243813))) (.fork (.fork (leaf 58384741) (leaf 72018749874179)) (.fork (leaf 1059748007188411278803332268172) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 46574649350)) (leaf 139103322218701)) (.fork (leaf 4276505) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 53332287348761)) (leaf 473980461859)) (.fork (leaf 46734143692805) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 53332287234073)) (leaf 39035280089091)) (.fork (leaf 4489725) (leaf 95119232573485))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 428072395559)) (.fork (leaf 1119166712108040132263515553860) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(incC false 29 58 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4506059)) (leaf 35737416605737)) (.fork (leaf 970605443289473469417939566600) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 124806046703747)) (leaf 58383297)) (.fork (leaf 4588017) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 53328528744465)) (leaf 4260193)) (.fork (leaf 57662313) (leaf 405521064685))) (.fork (.fork (.fork (leaf 43756789853) (leaf 585)) (leaf 470758843163)) (.fork (leaf 4555201) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 76424849481731)) (leaf 4587977)) (.fork (leaf 53205321) (leaf 4473289))) (.fork (.fork (.fork (leaf 50419701) (leaf 70927023824991)) (leaf 452368769771)) (.fork (leaf 132505178595533) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 577)) (leaf 46843117578)) (.fork (leaf 139103322218653) (leaf 70925010083873))) (.fork (.fork (leaf 4538769) (leaf 35737416605713)) (.fork (leaf 68727329169461) (leaf 4211039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(incC false 14 29 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 40266702889)) (leaf 54494462076)) (.fork (leaf 792339658304644129070137147440) (leaf 4243715))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 4465183)) (leaf 56892171)) (.fork (leaf 130303739076653) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 58219437)) (leaf 43432789811215)) (.fork (leaf 4243795) (leaf 134702322065461))) (.fork (.fork (leaf 450892194535) (leaf 732911280207620468745741565960)) (.fork (leaf 665) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 107212249784323)) (leaf 124808194449539)) (.fork (leaf 4334095) (leaf 53401953))) (.fork (.fork (.fork (leaf 4456857) (leaf 4407695)) (leaf 671)) (.fork (leaf 56908557) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4440501)) (leaf 436126442177)) (.fork (leaf 136905775308983) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4358519) (leaf 827006209390692394298373619726)) (.fork (leaf 58384647) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4473337)) (leaf 4407759)) (.fork (leaf 1129066605497276867736515969096) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 119311441272983)) (leaf 53942691)) (.fork (leaf 4522431) (leaf 4309251)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4424089)) (leaf 4555181)) (.fork (leaf 140203907735727) (leaf 55990941))) (.fork (.fork (.fork (leaf 4440523) (leaf 4407779)) (leaf 87421577486363)) (.fork (leaf 105015105871919) (leaf 119310501748873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 140202833862863)) (leaf 48934106603603)) (.fork (leaf 461496689413) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 99517815234611)) (leaf 96218475782191)) (.fork (leaf 655) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 55040553)) (leaf 4358525)) (.fork (leaf 35737416622125) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 96218744414255)) (.fork (leaf 86322065793051) (leaf 648721082183211673325238550535))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4522495)) (leaf 29140078370853)) (.fork (leaf 4243837) (leaf 4424073))) (.fork (.fork (.fork (leaf 54696447) (leaf 125909316690019)) (leaf 1049843277800734667185996464168)) (.fork (leaf 121509793800269) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 48933166964805)) (leaf 1138976170883411369896697167948)) (.fork (leaf 70926889607261) (leaf 4424081))) (.fork (.fork (leaf 95111044505613) (leaf 41877512257)) (.fork (leaf 52883652708) (leaf 4292945))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 58384671)) (leaf 57088803)) (.fork (leaf 4522423) (leaf 4571545))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 871577492225609516479219892256)) (leaf 4473301)) (.fork (leaf 4424105) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 812149115899509319876720754696)) (leaf 4473241)) (.fork (leaf 53823291506) (leaf 55417431))) (.fork (.fork (leaf 50599947) (leaf 127008828055651)) (.fork (leaf 615) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(monoC false 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4473305)) (leaf 132507192074449)) (.fork (leaf 31339772813353) (leaf 172))) (.fork (.fork (.fork (leaf 4506029) (leaf 123710025113807)) (leaf 445254361817)) (.fork (leaf 439213826761) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 625)) (leaf 51320931)) (.fork (leaf 4587981) (leaf 54483429))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 473711993635)) (leaf 1138976170883411369896696709196)) (.fork (leaf 50059209) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 49125207)) (leaf 99509627953173)) (.fork (leaf 4571573) (leaf 4440451))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 130304812884013)) (leaf 4555235)) (.fork (leaf 4260169) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 30239724216359)) (leaf 4292939)) (.fork (leaf 1079557465668652625655670014100) (leaf 58384765))) (.fork (.fork (leaf 49796268086) (leaf 1064700371882249584611865968782)) (.fork (leaf 970605443289509498214958530568) (leaf 130307497500869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC false 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 114, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 50064736314)) (leaf 141304358985975)) (.fork (leaf 876496006111077417330701516834) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 57629541)) (leaf 52435179)) (.fork (leaf 136905641238745) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 53331750395921)) (leaf 44535523123271)) (.fork (leaf 137997233119323) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4473257)) (leaf 4522465)) (.fork (leaf 101716973658265) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 67626072694811)) (leaf 4440531)) (.fork (leaf 100617059377319) (leaf 4522461))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 4260113)) (leaf 136901614280857)) (.fork (leaf 52615425) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 117110136348821)) (leaf 4210999)) (.fork (leaf 1143928535577249675705230868558) (leaf 4456929))) (.fork (.fork (leaf 44964896879) (leaf 55827081)) (.fork (leaf 54532587) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC false 30 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC false 31 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 990405230067978467210733617168)) (leaf 5014110)) (.fork (leaf 123709622493337) (leaf 5021748))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 693292363247137775041065943048)) (leaf 101717107974313)) (.fork (leaf 464449839883) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 16084304263614980227)) (leaf 136905775440087)) (.fork (leaf 34636696870935) (leaf 4407751))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 4276581)) (leaf 44535523156043)) (.fork (leaf 130305886871749) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 43431850270727)) (leaf 54876693)) (.fork (leaf 812149115309177476872504115208) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4309255)) (leaf 4424093)) (.fork (leaf 458543538941) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 46734412161093)) (leaf 4522491)) (.fork (leaf 131403384741935) (leaf 136904298930389))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4506063)) (.fork (leaf 4391241) (leaf 396258910933))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 118] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(incC false 8 17 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4243717)) (leaf 4505993)) (.fork (leaf 130303739125805) (leaf 55777923))) (.fork (.fork (.fork (leaf 4227393) (leaf 47380054034)) (leaf 1148876064014398190837610709072)) (.fork (leaf 110511187435657) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 399346295515) (leaf 1124114240803434059977488121926)) (leaf 439079592649)) (.fork (leaf 140204578660475) (leaf 55530236715013))) (.fork (.fork (leaf 4571561) (leaf 4268551)) (.fork (leaf 4424149) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4227369)) (leaf 35736342749201)) (.fork (leaf 4473239) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 476933612333) (leaf 458677773053)) (leaf 846815668756404478836625424406)) (.fork (leaf 935920755438411884356153589818) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 86322064891931)) (leaf 123709622509769)) (.fork (leaf 4211071) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 4440533) (leaf 1109271653573446052925511303232)) (.fork (leaf 24740152582149) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 10 20 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 47830836387863)) (leaf 68726792233005)) (.fork (leaf 4227361) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4268551)) (leaf 105015105904687)) (.fork (leaf 136904298930329) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 469148033815)) (leaf 69823350956063)) (.fork (leaf 575) (leaf 478410187567))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 390218375877)) (leaf 4358451)) (.fork (leaf 55530505150469) (leaf 48934106505287))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 1257824460501553204927940493436)) (leaf 132507192058031)) (.fork (leaf 469013799703) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 55450203) (leaf 633)) (leaf 4358453)) (.fork (leaf 96218744217647) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4563499)) (leaf 4588001)) (.fork (leaf 53330676293663) (leaf 64328208916533))) (.fork (.fork (leaf 4342109) (leaf 56351433)) (.fork (leaf 4243763) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC false 4 9 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 52642485)) (leaf 4407703)) (.fork (leaf 54663675) (leaf 4235779))) (.fork (.fork (.fork (leaf 4243787) (leaf 4506057)) (leaf 1109271653573455062324326301760)) (.fork (leaf 70927023825015) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 140204578889967)) (leaf 53332690018385)) (.fork (leaf 1049843277800734667185862017064) (leaf 466194883345))) (.fork (.fork (leaf 4424185) (leaf 4301323)) (.fork (leaf 123710025212113) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 87421577420827)) (leaf 53332690001951)) (.fork (leaf 96214716899367) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 732911281978543932467369508872)) (leaf 53331750412365)) (.fork (leaf 4424129) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 121510330736797)) (leaf 822024830477183337389646970892)) (.fork (leaf 58022805) (leaf 136905775554793))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 38655893521)) (.fork (leaf 134705007239381) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 26)) (leaf 53331750395977)) (.fork (leaf 120407060602907) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 4506097) (leaf 643)) (leaf 134705544077493)) (.fork (leaf 47111585806) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 673482905652448238364382052364)) (leaf 4587989)) (.fork (leaf 99515801968661) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4506065)) (leaf 14844816416771)) (.fork (leaf 4432411) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 438945358537)) (leaf 128104447402121)) (.fork (leaf 106115691372719) (leaf 4440517))) (.fork (.fork (.fork (leaf 57285435) (leaf 4309321)) (leaf 70926889394241)) (.fork (leaf 53959077) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 1247920940039705221737177874552)) (leaf 47833655336967)) (.fork (leaf 56187573) (leaf 463107498759))) (.fork (.fork (leaf 70926889525313) (leaf 4325657)) (.fork (leaf 4309265) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 56154801)) (leaf 827006209981051255601953816590)) (.fork (leaf 51407077454) (leaf 4424141))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353737)) (leaf 841863303177095435342177665044)) (.fork (leaf 4210951) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 457335431929)) (leaf 53332555767885)) (.fork (leaf 50601672770) (leaf 95110776053773))) (.fork (.fork (leaf 4292987) (leaf 435857973953)) (.fork (leaf 135801968320663) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4440571)) (leaf 105015105675311)) (.fork (leaf 1183538385630951721292142985310) (leaf 4227345))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4587999)) (leaf 25839664226311)) (.fork (leaf 4555177) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 4366867)) (leaf 673482905652376172523805573128)) (.fork (leaf 25840603750407) (leaf 69825364353055))) (.fork (.fork (leaf 135805190037703) (leaf 55024167)) (.fork (leaf 139103053652125) (leaf 99517816152117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 762606125262424593148619816980)) (leaf 822053845287203943693542785036)) (.fork (leaf 42682916941) (leaf 58384727))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 443777786579)) (leaf 985462536780692576485103419406)) (.fork (leaf 128106594902153) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 42334217674757)) (leaf 123710025179351)) (.fork (leaf 55528894341157) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 926053502972490749277473914966)) (leaf 53582199)) (.fork (leaf 4243835) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 443375084243)) (leaf 68725718556749)) (.fork (leaf 42334217707533) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4489723) (leaf 58384705)) (leaf 4596271)) (.fork (leaf 123709622509721) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 85221748859011)) (leaf 136904835801289)) (.fork (leaf 14844279480323) (leaf 4456873))) (.fork (.fork (leaf 4391269) (leaf 57269049)) (.fork (leaf 123710025162959) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 124807791796355)) (leaf 4301323)) (.fork (leaf 1104319288916514748262704726078) (leaf 681))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4440525)) (leaf 4596271)) (.fork (leaf 123709085556881) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4538831)) (leaf 62129454227497)) (.fork (leaf 990414902064898750246514917392) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4555257)) (leaf 792339655980340863884071403552)) (.fork (leaf 458812007165) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4489713)) (leaf 95111849811981)) (.fork (leaf 44535388905489) (leaf 4325687))) (.fork (.fork (.fork (leaf 51681423) (leaf 56515293)) (leaf 56138415)) (.fork (leaf 101716972740661) (leaf 47994573)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4342101)) (leaf 629)) (.fork (leaf 443643552467) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4522391)) (.fork (leaf 4424161) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 26 8 (by decide)),(monoC true 21 6 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC false 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 55531042054213)) (leaf 139100905971885)) (.fork (leaf 67626206978075) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 42817151055) (leaf 50780193)) (leaf 55958169)) (.fork (leaf 4456905) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 136903762043093)) (leaf 53331750412361)) (.fork (leaf 4530727) (leaf 51140685))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4489665)) (leaf 1129071441495734758279361364040)) (.fork (leaf 138003407855771) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 55630449)) (leaf 4391267)) (.fork (leaf 4227457) (leaf 4374825))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 1228113899115955198962762645616)) (leaf 18144022437905)) (.fork (leaf 16079734143533146123) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 1109271653573455062323789299776)) (leaf 58384685)) (.fork (leaf 4374789) (leaf 470624609051))) (.fork (.fork (leaf 47814327) (leaf 54335955)) (.fork (leaf 1129071441495703231432567619656) (leaf 713101823203226734181090525200))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC false 23 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(monoC false 5 3 (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 57072417)) (leaf 645)) (.fork (leaf 58384665) (leaf 53957525620))) (.fork (.fork (.fork (leaf 46708883464) (leaf 464584073995)) (leaf 55056939)) (.fork (leaf 631) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4342041)) (leaf 114912455172233)) (.fork (leaf 4276565) (leaf 48990863402))) (.fork (.fork (leaf 122) (leaf 4407803)) (.fork (leaf 139105067245805) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4538849)) (leaf 52822711)) (.fork (leaf 132506789404841) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4587983) (leaf 1262776220732490710621275799678)) (leaf 4440493)) (.fork (leaf 55073325) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 141304358904033)) (leaf 141304224555201)) (.fork (leaf 96214716899371) (leaf 4243757))) (.fork (.fork (leaf 96210421899303) (leaf 132507191861423)) (.fork (leaf 55401045) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 20 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 466060649233)) (leaf 128106595147913)) (.fork (leaf 53565813) (leaf 50735906884))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 58039191)) (leaf 4399639)) (.fork (leaf 99509359501333) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 822053844696854088489839919116)) (leaf 45501833335)) (.fork (leaf 4473267) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4407775) (leaf 138003542139035)) (leaf 67626341195803)) (.fork (leaf 4358501) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4489645)) (leaf 42336231399437)) (.fork (leaf 822053845287203943693542834188) (leaf 56711925))) (.fork (.fork (.fork (leaf 51809779796) (leaf 135805726941411)) (leaf 599)) (.fork (leaf 58399683) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 141303956119769)) (leaf 4260161)) (.fork (leaf 53008689) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 134702591025205) (leaf 812149115899509319876720771140)) (.fork (leaf 1228113899115955198964373258352) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 139103322218709)) (leaf 136905372803303)) (.fork (leaf 4489697) (leaf 4522493))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 18144022454287)) (leaf 30238650343447)) (.fork (leaf 4588027) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 53332287348821)) (leaf 1084509830362490931464203714614)) (.fork (leaf 1247920940039705221736103870584) (leaf 4587979))) (.fork (.fork (leaf 4342099) (leaf 132505178595473)) (.fork (leaf 35738356211759) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4211019)) (leaf 98416693764227)) (.fork (leaf 141304358985951) (leaf 4243789))) (.fork (.fork (.fork (leaf 56367819) (leaf 54499815)) (leaf 54122937)) (.fork (leaf 30238247673863) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 5021876)) (leaf 53330676293649)) (.fork (leaf 124805644050563) (leaf 132506252353743))) (.fork (.fork (leaf 44535523156041) (leaf 136905641074869)) (.fork (leaf 72019286728707) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC true 10 4 (by decide))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 1049828770395719859609753681960)) (leaf 49305453)) (.fork (leaf 817101480593356629586108497930) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 43433863536647)) (leaf 400957104865)) (.fork (leaf 4243811) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 461630923525)) (leaf 4440573)) (.fork (leaf 464852542219) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 388607566527) (leaf 4456849)) (leaf 463241732871)) (.fork (leaf 48934106505241) (leaf 53614971))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 970595771292620742025836265480)) (leaf 1247920940039705215139034103928)) (.fork (leaf 673482905652448238364382035976) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 51129505521691)) (leaf 53332287332425)) (.fork (leaf 112711552868493) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 4325715)) (leaf 51944013910)) (.fork (leaf 4407767) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 141304358985919)) (.fork (leaf 56531679) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(incC false 11 23 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 3 6 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 136904835670185)) (leaf 4506061)) (.fork (leaf 1119166711812874212685653246020) (leaf 53746059))) (.fork (.fork (.fork (leaf 4260137) (leaf 54843921)) (leaf 250)) (.fork (leaf 1228113899115946189564484649072) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 136904835915945)) (leaf 4530727)) (.fork (leaf 117111747322053) (leaf 451160662759))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 767577834835439091427274276886)) (.fork (leaf 455456154355) (leaf 58384687))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 72019286745091)) (leaf 4309253)) (.fork (leaf 647) (leaf 56498907))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 657)) (leaf 455590388467)) (.fork (leaf 130) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 106115557138605)) (leaf 461765157637)) (.fork (leaf 1005271995260933923337441165334) (leaf 4555189))) (.fork (.fork (leaf 53017886822) (leaf 990414902064898750246649135120)) (.fork (leaf 767577834835439090877182820374) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 708149458509379421723259224078)) (leaf 141304358772929)) (.fork (leaf 140202833862871) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4538837) (leaf 53331750412305)) (leaf 114912858317001)) (.fork (leaf 123709890896077) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 53221707)) (leaf 56171187)) (.fork (leaf 136905641205941) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4243805)) (leaf 4456945)) (.fork (leaf 47830836371463) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 140204444672215)) (leaf 52229017165851)) (.fork (leaf 623) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4325757) (leaf 1158785629363652716749034913876)) (leaf 4571537)) (.fork (leaf 1188499817268455153417153937504) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4571571)) (leaf 45631544647683)) (.fork (leaf 53332689936415) (leaf 437737251523))) (.fork (.fork (leaf 55531042021381) (leaf 141304224751809)) (.fork (leaf 437603017411) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 53332690001999)) (leaf 4227353)) (.fork (leaf 7194383321030331514884) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 99509896421429)) (leaf 52231030431771)) (.fork (leaf 58384693) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 127005338443943)) (leaf 4407783)) (.fork (leaf 408608449269) (leaf 39192829977))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 54680061)) (.fork (leaf 871577492225609516479488393248) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 119311307448473)) (leaf 70926889607285)) (.fork (leaf 58203051) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 1188490447982663666200514658400)) (leaf 871577492225609516479488393296)) (.fork (leaf 4210975) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 23641312026627)) (leaf 4424157)) (.fork (leaf 44535523123217) (leaf 4505999))) (.fork (.fork (leaf 35738356211743) (leaf 43488321625)) (.fork (leaf 831958574674898568059919368208) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC false 16 33 8 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 451026428647)) (leaf 54303183)) (.fork (leaf 107211712913411) (leaf 467805692693))) (.fork (.fork (.fork (leaf 53598585) (leaf 54091759734)) (leaf 653)) (.fork (leaf 29138736029701) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 53332287299657)) (leaf 58006419)) (.fork (leaf 1134023806189555049689116655690) (leaf 57730333745223))) (.fork (.fork (.fork (leaf 4571523) (leaf 55531042086981)) (leaf 139104127393965)) (.fork (leaf 121506572230797) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 1084509830141125496230477217846)) (leaf 132505178546321)) (.fork (leaf 1010214688548219814063071363096) (leaf 58384695))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 141303419248833)) (leaf 4227333)) (.fork (leaf 136901614297269) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 990414902064898750246649167888)) (leaf 1158785629363639204299945443412)) (.fork (leaf 141304358969569) (leaf 89619526868995))) (.fork (.fork (leaf 57056031) (leaf 476799378221)) (.fork (leaf 132507057627309) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (missingC h 58 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 131403384938543)) (leaf 53778831)) (.fork (leaf 1252872095844639916863203786938) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4563499) (leaf 4374849)) (leaf 4456953)) (.fork (leaf 437334549187) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 15971647750865510403)) (leaf 4342049)) (.fork (leaf 95115071037453) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 55433817)) (.fork (leaf 4538821) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 123709085556937)) (leaf 4522397)) (.fork (leaf 457201197817) (leaf 4276553))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 106115288703129)) (leaf 139105067180253)) (.fork (leaf 4497955) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 68726792429613)) (leaf 4358529)) (.fork (leaf 693292364427837485998026178580) (leaf 51272843340))) (.fork (.fork (leaf 69827243728991) (leaf 57731139264581)) (.fork (leaf 4522421) (leaf 70925010280481))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 1109252612881106658073752371264)) (leaf 812149115899509316028228730888)) (.fork (leaf 1138976170883397857448144502860) (leaf 452771472107))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4211031)) (leaf 85214231765019)) (.fork (leaf 4432411) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 851768033450251791294591041560)) (leaf 443509318355)) (.fork (leaf 99509896388629) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 53926305) (leaf 86322065875085)) (leaf 136903762026697)) (.fork (leaf 4506001) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4522453)) (leaf 464718308107)) (.fork (leaf 141304224751841) (leaf 47245819920))) (.fork (.fork (.fork (leaf 42145980485) (leaf 110512261243017)) (leaf 123709890928845)) (.fork (leaf 53332287348809) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 34636696870927)) (leaf 4276521)) (.fork (leaf 4571549) (leaf 48551697))) (.fork (.fork (leaf 40132468775) (leaf 673482905652448238364382052360)) (.fork (leaf 80823433846787) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC false 9 4 (by decide))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 35736342749209)) (leaf 457066963705)) (.fork (leaf 732911281978543932467369525284) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 47055545)) (leaf 48588161060)) (.fork (leaf 52212482138) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 96211495673871)) (leaf 639)) (.fork (leaf 58384725) (leaf 4456897))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 49682331)) (.fork (leaf 473846227747) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 14844950634499)) (leaf 40669405231)) (.fork (leaf 4391295) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 54352341) (leaf 7129)) (leaf 140204444672231)) (.fork (leaf 48856629288) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 53025075)) (leaf 469282267927)) (.fork (leaf 4235779) (leaf 58384657))) (.fork (.fork (leaf 4424109) (leaf 4538755)) (.fork (leaf 940910596906454227163330347068) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(incC false 1 3 1 (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC false 15 7 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 841863304062557166928214507588)) (leaf 99517413531813)) (.fork (leaf 56548065) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4456841)) (leaf 861672762837928402911926845468)) (.fork (leaf 4325697) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 2163392811492445440261135065858036871672676356)) (leaf 69827243532351)) (.fork (leaf 64328477483107) (leaf 44025258081))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 140204577906811)) (leaf 125909315919971)) (.fork (leaf 85214231748619) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4292897)) (leaf 58384717)) (.fork (leaf 70927023349823) (leaf 47834057990151))) (.fork (.fork (.fork (leaf 4407727) (leaf 132507057823917)) (leaf 85218258313243)) (.fork (leaf 4211023) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 58384737)) (leaf 454248047345)) (.fork (leaf 4325729) (leaf 4342033))) (.fork (.fork (leaf 136905372803241) (leaf 15976151900248694787)) (.fork (leaf 80814775779332) (leaf 4227401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 45099130993)) (leaf 57645927)) (.fork (leaf 47834058006599) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 137997098901595)) (leaf 95115071070253)) (.fork (leaf 4506031) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4571575)) (leaf 136904298930377)) (.fork (leaf 134706081079523) (leaf 139105066262651))) (.fork (.fork (leaf 47832447049751) (leaf 35736342700049)) (.fork (leaf 635) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 43435608825863)) (leaf 66526426865737)) (.fork (leaf 4571529) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 53975463)) (leaf 31339772813337)) (.fork (leaf 841863304062539150880236142612) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 46173003905)) (leaf 140200686117039)) (.fork (leaf 641) (leaf 41743278143))) (.fork (.fork (leaf 55614063) (leaf 4276563)) (.fork (leaf 434515632827) (leaf 861672761804897222335639683100))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e5634083f097272b84209860497232b840478604950f2a1c5704b8f8aca2b825c6c1e115c12e2e1d28ae0971300c45704b8792ee2b825c2c69b15c12e0e1ab8ae097031fd45704b7f8a2a2b825bec18515c12dee1628ae096f32b843ad8ae296ef2b840718ae296eb2b840e58ae296e72b841c88ae296e32b8400c8ae296df2b843528ae296db2b843fe8ae296d72b8420f860496d323945704b678c1a2b825b2c2c115c12d8e340885a96c31a042c04b5f8d020f125aec68109820dea5adc6cd15c52d661e48ae296af01345714b5595c600dc1584b5395c61a841584b5186022b8a5a7c79715c52d362588ae2969704545714b498afe2b8a5a3c20515c52d161e08ae296872b843548ae296832b841b18ae2967f200c5714b3d95c614845704b3b95c60a3c5704b3995c61ccc5704b3795c211145714b3595c602e45704b3395c6249c5704b3195c619045704b2f95c60c2c5704b2d95c625645704b2b95c60a0c1584b2995c61ca415849f593ea2b8a593cae3053a2b82592c45115c52c8e3268ae296430c5c5714b1f8d02076258ec91d0c6e033a58dc6350a26158c3888259107a052c3f98867085e01ca58ccaeb022d2c5e3c782bc962b29cc53b8a8496270fbc2144b1195c21f3c1d288150c3e2c3e00b8b0d86ee13e256ccad90ae20be2584c5191242160c4a88ade9617214432585291606162421f8b0b15b22a7c580832f089e0be41b4857108f20a2408f8b0896170bb41d782f895e30ee457881fa961313bc0fd4b0390662a7c5814b0795422c164198b03911a07ea580cad712de28bc516826702ea1a3456d4aff919217b415149ad91de26b44d389a910e2132403f8472935b2b5441680e90ebe01fc43889ad09912bf64eb85191242160c56f8951049201fc53284c895ef18ec1058afb8fa209244778af915f626a44d68af695f72bec16587030fa20cdc124893500fe29142644afb81d211cc4168ad5134e21c257cc9ab135e2bde56a887115eb1d7c4164af385da0ebc21f4aef95b207fc05287f3107a1c444b189330a522bbc1ed85cd090e1a64391810f057a2a7c0fd82f90ae20a2454d811f07722bc6277876695df2b64227836915ce047c144857105f12bb6114875495d710dc1ae80ff0e2a25ac2d380cb11b203844124ae59066170c446876715c92ba61ff84c895cf057423c861709de2b961dc8a9903f52b864758ae095c71854570c71308292b7e4ea8a6312692b762148a2b0e3d2b6e2148ab90e3d2b6648588a915af25bc1a54ad58d021682569c6910a752b463f6853a959f05ec29d4acd915a14ea565c5db0a752b26135853a958f109429d4ac58aee14ea561c3b30a752b0632c853a957f08dc29d4abd8a760ad40d94abb8a7620840d94ab98a760e040d94ab78b2e181255ac3d70c092ace02d86049563257c3024aaf83fa1d32556c0410e992aae4a5874c95531f1c3a64aa7857e1d32552c0dd0e992a8e35b874c95431d342fc8460953f1d341508460953b1d34064846095371d3449c846095331d343d78460952f14ec0e880d4952b14ec1c980d4952714ec00e80d4952314ec4c580d4951f1d343a9837a951b1d34234837a95171d3406c837a95131d34411837a950f23ec3024a8587621812541c60500720ac2540c605128a0ac253fc60506520ac253ec605046a0ac253dc6050de20ac253cc37b01321d3253bc37b12121d3253ac37b0c4e1d32539c37b05d61d32538c39701a929be01080d494db263c06a4a6b81aa21b440e4a6981aa166440e4a6781aa087440e4a6581aa0f6440e4a6381aa017440e4a6181aa258440e4a5f81aa1d5c1bd4a5d81aa11ac1bd4a5b81aa037c1bd4a598d46181252bc35b0c0929563fd860494a70dec0c680d494a30dec46180d4949f0dec0938000949b0dec434800094970dec2c8800094930dec10b8000948f0dec36b8000948b0dec1e780009487127c0d94a4183ee06ca51fc03b036528f64a481b294770cb40d94a39857206ca51bc467036528d60d9899f0a7528ce0d986bf0a7528c61ba81b2945f06cc152853a945b06cc49f853a945706cc3db853a945310341584a27810e0ac2512c8f70561288e0d08460944317dc2304a1f853e118250ec73f08c1286e230859f0e9928661128460942f06cc090881c942b06cc432881c942706cc2c5881c942306cc109881c941f17241584a0d8e1a0ac2505c4090561282630d82b0940f0b641584a058ede0ac2501c2b100de1812500c607056127fe15882b70c0927f615884630c0927ee158853f0c0927e615881b90c0927de15886bd0c0927d621c82b093e7149c40e49f1919e20724f7c295103927b639b881c93d7111c40e49e9817a20724f3c92b10392796323881c93c7256c40e49e1903a021406a49df903a23d406a49dd903a1dcc06a49db903a03d406a49d9903a157c06a49d7903a0e7c06a49d5903a00ac06a49d3903a143c06a49d1903a131c00049cf903a04bc00049cd903a21bc00049cb903a167400049c985620cc430249c791060ac24e2c2430561270e1fa82b09383000403a881c937f0004473881c937b0004308881c93770004161881c937313c400049b7804a00024dac00110920dea4d9c1ed000126c600087bd06f526be000887b06f526b600085b106f526ae00083eb06f526a6000806d06f5269e00088e106f5) (q (ReplayFast.packedGroup 6 0x20bc5a685a29a172dac40d8bf515fd2fde6818bf715fd30461c48c1115fd34265d38a090afa05b2683c8810ea9341654385f50262203a681ca8915160862680c277117a1a640878487057a173458583da99ff0c3c4cc8aa299fb05bc4814cfb976a2a1c4c988630a5a1da44a94cf9976a2a1c4074c6f86ee2062662c975074633142434b17865e31dc10f816b05ba00bc2f28853162e1c8c5858c6e95e72ae42148af305f133de1ee8705063d310e621881898e731d4356844f18e630f623c8caf187930665da8a8712ae306465f4cf5976a2a1c27f8081053214b44a98cf39882003261dcc3b16f533c655a844d00a132f65da8a8709e611c465e4cef8b5a0aca54ac8510b122a5421f4c7b88aa31ec1b74ced8e46043a675c39d01512a5655e8a9499d32d9c433861e952b2a54515871f05f22f7c673c3af04ce0bb2672cb59134133862848ce099c7125c2108ce18bae1fa456e4cdd90a22a7c66e81d699bf2ef410d4cdd85f226140fd892519b71b4c1264cd98e2203da572cae50a51335e177800914613356419852899a71e4c0e24cd195122a2c36c4ccf978a0dfa666caa108f232bc0fd4ccb978a2682664c5230381331e26f8754998b173439183db021e2c2c15e4cc3960614a2639cc73057933062e68775047932066408850997f255c2804cbd8a02306660c85f4997720943ac853299731bec5bd4cb7960e14a265ac4970e3e1fa42104cb38a12099c17683af05f1327623c8c9d0b8532665f285c308f20da4325844f0a520cbc4198c990e1132c625c8a830231313e5e48c9e989715246254c498352312263acc7500452c261308b0895cf313c5734c7798ee0a6a56ccad90c2d32be62784ee985707fc2db8c5b13562bec25a8c2b0df215ec15e8a4d185e304a656c925130a0be2612c1ff0b6e309462e86f90b0615ec15e8c1315ee2b7a655c2bd195315ec37c4ca786ee15e2652cb8b0c3e206c651c7e1194312ec0014c9f979e1a7451e81e2993b0be44288c9b875e320264ccabb08520be442885d70da6125c4c2892498e70f6c6394af1989e2a745508af0992f1fcc2174b1b96361d0264ac4fb0ee9324e05f813706f9297e5e18a5e984b30945844c9188de17441014c8f86ee1922646c933065d2b6e24b84210bae1fa456d4c8b977a1b6a5f2cbe505f12a5654a82f8991313ec2434c878f061b92633c69918cd3216149892c99071b4c3844c81887e1622611cb0904c225ac2d38c230195308661088d898ff2e4c4264af996d62be263ec39d05b531ee09c806711412b8e5d88ae295c324cc4b14a439482290c571c3fb0e022b8c0918ae098f32f1c0f84c77932231d61688ad982ba313e6278ad9051131ce2e6810f090e31c634c872298b710dc1ae82e318b6174a637c69907b631b62e6848698d7310c3244c69960a202c01f4c6784ee01ca632c8cd0f3d318e291867898c3251c5bc865a98bf1d0c3d84c5d9242146424788a118b7019c41281390eb214cc22a4c5988aa04e40334c57873a057a54acabb08522bce4288ad715e61622612cc2504c1297e52f8a8f152a06ea62ac0ef11a1314e38a80cb0b4e25aa628c7670a51313e08f8850989b07bc5424c4b8bfa312649d822d0d0a105c5844c47907a1fca622c5230369310e1bb8862988312ec08e4c3f96d606ba61eca9f03f530ee37d8137020d30e612e8c37904a07143ac8816986330c44d3887108e62bf4247871512d6169c06588d901c2209261aca3307dd30ce0b689e704b530c656a882d01d22bf4247871512d6169c06588d901c22092617caf7126930b65b481d4983f2e1460f8a0506dd30ae4908519091e30a638a882512d603842d388d9019530165da8a8713360e3c49482930ae600346024c27934e209407088d90196169c4b58715091e2bf42398870984b25ac2d380cb18472364610c0e110492fd65fa89a4983f2ca45a08b8516fa0dbc0e288c50b5130761be8c11034d306e607886298330e2409b8872982f2f5444885f312a52be65c5881a95d326c45748af8982b0f1c56f4c13949226b2608c8cd0391303e1bb89a4981b295c5468a8911ae30044304c0b8f06248a604c1d5106224a43728500980f0e7420c4c05901e14345424c03919a0e22600c9230f06266a5ffc5230a8d2ff632a879c97f71e0c0fa4bf98dca21cc49488cd10620e240ea8b730be92fde3248bf586ee005a5f9c9a517e30ddc4c94bef9242160a57bc95104912c262b58b091086063c57b4b099612068c1248bed948e26b25f5c42905f22b5c5f4c2ed075d2f9e5ef871e97cb099c17683af087e16244284be3892e175c2144be183fe02943f9883d0e22258c49985290b862c0c23c8369089e0f6c2e684870d321c8c08782bc97bf25bc3464ad795ae05d257dc85d15f52f76340889e97b7024c47f4bd98c460b825ebc77909152f5607d883e97a715a40f24bd1875200d25e7c97b0d3d2f361ac87f89797145c0c44bc99182179a5e3c27b0e4d2f1621980ac9787247431b4bc185fe1e525dfc4af02252ef61df8048977725343304bb986661f2a5dbc4e3029d2ed644285b89767091c37f4bb187f201ea5d7c0e510512eb62a581ce975726243534ba986c220025d3c8c90bd92e961468730974714745704ba183262b825cfc5eb15c12e761438ae097371cbc5704b998d0208ea5cbc6810de9) (ReplayFast.packedGroup 6 0x2b5c1768c9b101600fc294893312c61c4441e87f3014a0d5412c88d119ba125c55f85b3061e0ed431e85551aea35dc6b98a4f03fe16dc66e84971722277c6098249149a292451584290bae142446f81a318b6045c69f861315be35e44a8864f096a29540ea8b1b13a630b258dcb6502961d0407580f1074d35ce38f8bdf1626175c514842897fb2a345448bfc95db2a3c544814b16d22e7c26b4b1388422a3c5448bdf0fd2175c362842916aa30d45a18b5902962da426b4d7d97b6293c69686f9008a18d42898563011a19ec5338d6f065e0c544288ad705da326c405803f0a5224cc4b18711107a1fcc05281ff0b6e10bc1aa825911a2337424b8abf0b660c3c1da863d0f4e15545c889df182609245268a491afa2f6c5278d2d0df2011431a85130ac6023433d8a671ade0cbc18a885115ae0bb464d880b007e14a449989630e2220f43f9842f014a09644688cdd092e108455f85b3061e139c31e87a70d722a345448bcb14e22c4c5378bcb17b6293c69686f9008a18d42898563011a19ec5338d6f065e0c544288ad705da326c405803f0a5224cc4b18711107a1fcc05281ff0b6e0d544688cdd092e2afc2d9830f076a304c1248a8f15122f1447686f715da10a42eb850917be237c38f81a318b6184c56f8951096a35cc5e48567074e10740758b1a9ae72e7c3e04b138296054c55a8b13156a2f2c5ed81ff0b6e337424b8c1304922a345448a4f149a292451584290bae142446f81a318b6045c69f861315be254425a8d7317962f6c2e08d711792159c1d3841d114a03ac039864f0e821e6457f4d7390c22f0409e8d730acd2c4e38f8bdf0fd2175c46f86c508522d545ac8b13145221845e0813d00e6156c2b389eb0d3935f66ba8d771afa293c69686f9008a18d42898563011a19ec5338d6f065e0c54468885115ae0bb466e849717be175c21481a3193614a449989630e2220f43f980a503fe16dc609824915be254462d84b51492293408b8d3f16aa10843f486c512862f6c440880b157e16cc187863d0aaa2a345448aed14b22ad4107879d145219541a08b130c9e1d5459c8d13141e01926bec71f145610a42eb850911be068c62d81171a7e184c56f8951096a35e43278a551afa03ac6bd4d7d97b62a3c5448033074e2f045e48d7118c2052a6bdc1d516ca1d026bcc761114a00ca6bbca4f1a5a1be402286350a26158c046867b14ce35bc197831510a22b5c1768c9b101600fc294893312c61c4441e87f3014a07fc2db825911a2337424b8abf0b660c3c1da85551722277c6098a8f15122934524863f0fae12f4214814b0bae31845b4850917be2f2446f871f0346316c08b8d3f0c2625e43b081d514aa193a6baca8d15121bdc52c8ab5041d35ce2ad80729ae32f6c5458a891ae2156c039808b0b2535c65458a890ace0e9c20e88a501d601cc10c864f066a1d02576ca4f1a5a1be4022863514ce35bc197885115ae0bb464d85291266258c388883d06aa1bdc5ed87f3014a07fc44085130ac6023433d831511a2337424b842114562d54514871f17be1fa42eb89430d8a0d0458987551672281c57689e900c935be5278a2d085234b437c80450c6a144c2b1808d0cf628bc38f8d6f17be23442eb849719b935be533831513b20cba6b6cbc5151e2a240928b9f0f812fd65d78b6b174e2fd440a4d6b974e005c43185fb05aa01426b4c60f06e5359e5178a2d17c9294e5288a530b8935965d582569aaf286c5948b391aad34f65a980fd140e08a2582ca4f057a2c140878a2d145e1c8c69e8be5160d34f669e86989ac729d453981df171a14e26b0c0e118912f864288be10b1210fc1d782f89abf31940e44c1586ba10dc08b8c1502aa29944d64d5d9492293469f8c129ab71c544b585a70196236407085b711021d643aa8533169631ea6acc9510b79355e4088b3703862c7c28582d29aab24343798a009aa7133c21187ad045227a40324d518b5a133a6a7cbb10b7535364e186e09a971c4441e4d4993ea08ba578c9f512da128c5784d478d0208226a2c57b12c6311e0528711188d350e5df8a8b151a0b926a0c4a1166e18ba690cbaf1a412ff655a8bfc9a7f012c274815515d20f1c49a4b038b8611e41b480c3043e05ac16e802f0bca214c3c78723057a1a645818d3d890e14a42e6864b07b5269e0748473105a21c44d38ad49a772f643ed84951a3d2f965f28af317cd2c165278aa1199a0af41b4810f0e461a6424385cd07b6192c2278529065e2a545824d398e0a0f7269bc1ff110230c40d18a4f1a520af469ac57b048134ce50d8baf165225b409d890d106a1ac458f8b3d1021316662c85d29a6321046864c9b85f2326c5814be9950e2ed44074b0196022fa417c4d2f83fe16da696cc310345346605886490b26086418183351a320dba56ecabd15762b5e1338ad717be2b72695cba702221d843f14d2998962092693cbd10cd9349625d838e9a472e444ef803f0eba101c0ea8cb10a022da45db8165172d2fd65fa881a9a431f3c57c4d1f88b62dd446e4d1d976a2d4c4f589f30b45346e5d787cf1a1534365da8b531a1934664fa874116be2d445908bbb12da2f442c98bc91a2f1e2430481089a2b0034149811d1a21344e52c8b9113be1d842a9803f0e821d745b281d49a232f5455a82990102254a687cbd5156a0a6447989529a1b))) (q (q (ReplayFast.packedGroup 6 0x365e6948a67161614043f282c90eba326c37b82071b160d526d0cda1140a365c03982771a021a6444084870b9a0f6c2278369186235c26d0cb131a6e2764533832f1b420af44ec8a67065e34dc0528a5514c62e445328667162a2b7466289751102121c61885cd1ae2356c1ed4b158dee1d7458a8d77135624d44d6824912a2160c26f8b29089e0da423c8ccd10a235c46578b5d18623174322888106de1e0c4b6858717a22bbc0fd84a319e12c561ed85cd090e1a64391810f110230c40d18ab50fb62c542808c870ae5368603982771a021a6444084870b9a0f6c2278369186235c26cfcb131a0207fa6ceccbd1ae62b5c1c48207026e21cc3f24d9b932636661bb87249b2f199c1b789a711422bf424781a3160a22046114d9595ba12cc19180730dee364e1d182769b2321045038d0c9b1f1d746584d8d849e0b5c64d4d8b89b620f436e8710980b298c5328a6707121abc09b87830bde21cc43e8b5d199a0da422786dd09b619bc28087e50592081c55f4b77951229545c88a6514ce2e9c5de83951b121e0c418819903aa1ce45b98b77012a301446b4d89977a2a345da8a55172229945338ba713361abc46b847d012a203c39c8b730d5607542a182ce9b0f2ed452a8b91174e248c14287830a86266c35782cf11ae075423e8b73101d361659489c700262c7a6c1c0eb01e204226c0ca6314ca2bfc5fb8d7f8d7235ee5ae839d0f4927b61198b210c9e154c48a89ed0dde193c4e18a090fc5344e16589a699fb1d0c3d883e519f935c666681a2987b30f415e4b13805e2b7616e816b193b087c63bcc7701860da464e82ed15ba11e458985c296372c0c30788249897312c4124d5b86d2113a693c67b1af30234576c563162f144c694c63515bf2b7c1f98d28960705346bbcd771606359c58b4b139ace0cba6bbca9516052b7e02286f907762b7a6bacc2d0df215ec52682bc936b26d46ba4c2d986235d652581a295bf34b415e4ca998260af2524ca4919522bda524ca4905792bd657a89b5934e123c57e4af798622bd652381a295ab2bd456a4bdf97be2bdc4da89ac97bf26c46be8934969f293c15e4d2d949e34b26becd7d169e035444a837a969f2d3c40e87f101a92d3e00088b706f535f66be8b4f0002177c1bd4b4f903a0d4c06a4d7d81aa059c1bd4ce18bba09a43d98cdd940a2ebc4fa88c5168e16a26b7cbd905552ba66098249149a29243348951110e2ba449a4c9b90a22b5c1768c9b0a52293c69686f9008a18d42898563011a19ec5338abf0b660c3c6b7832f062a234466e84971266258c388883d0fe602946708d7d169e05040ff85b7104a1d6429984550272019c69888a10e2a25ac2d380cb102e2ed41b68b9112ae35cc4698b41170a0dbc12e81c513ea281446285a8969f35f45278d2d0df2011431a85130ac6023433d8a671ade0cbc18a88d119ba125c67086c51286050411986ef10a22b5c1768c9b0a5224cc4b18711107a1fcc05281ff110216dc1aa80f704b2017c55f85b3061e06b410883e3076a18f41bc88990d72269c57e8c13049229345248755169e293c69681ff11021d542db8cdd092e269c57e8c13049229345248bdf0bae10a441281a3091e316c61281171a7e2b7c4a884b51aea2f6c0148c2c9aeb337424b8bdf0bae10a45a98d750eba35dc51486f69aeb337424b8bdf0bae10a46ba8a291626110c5764b4f8e3e20940d1848f18b6309408b8d3f15be254425a8b4f104a293c69688810eaa2f6c0bf8c2c969f34f43ed8b4f1af134c64d38afd149e123c0d14c2d985a16dc3ac871512d6169c065881714e229bc5038d310e820c345c7861f1a4e2d2c6ad8b4516d6077c29c82650389349e4208a0717aa2d4c2d184750c9e1f3c3a2836f11ae27d44b682d51a4d30b66ba8aed1af230b45e4830d0fba1d0426d882f1646203417b4c2d979e1a0c280890517821d1411e864f095211d450789c5113935e62db87590e2a25ac2d380cb102e2d045a58d5b169a2d145b581df0a721d040e2830d16ca347c1de84109aef2f2c0738c3516b2052a670cce1084135f65c88a67157e16cc187836d10a2293c69686f9008a18d42898563011a19ec6b7832f062a234466e849715ae0bb464d85291266258c388883d0fe602940ff8881101600fc6be8d771af229c45e585b708420de44d38afd182609245268a49185a293c05281ff0b6e269c57e8c13149a29242848bdf1286237c38f88250346123c62d81171a7e2c6a616c5d7085228ac38f87e91286068c2478c5b022e34fc56f8951096a30b45c48d72985b20945aa8755059a30b43278a070b6e1d6438a896b0b4e032c40b80651ab62d345a28741038a09946904c2d859a283c42083e096372c6c5c48d729637184c5278d2d014a07fc44086f9008a10bc3aa8b53059a12341f083a700661b8c5078bc9112e2f046ad864f00e6199c5fb4d73976a17d26bccd790aba35ca6bcc4290bae2f7c38f83511ae71d545c485f49aef35dc6be8a4f1a5a1be402286350a26158c046867b14ce35bc197831510a22b5c1768c9b101600fc294893312c61c4441e87f3014a07fc44088d1157e16cc187836d172235cc5278d2d03fe220466e849717222f7c2eb84290aba1d545c485f49ae71c7c1a88755171217d26bbca4f1a5a1be402286350a26158c046867b14ce35bc197831510a2) (ReplayFast.packedGroup 6 0x380e2298a189c030c9c59f4a0189a628026ffc01f15d537f643c8aea9bf70fa43ec4df98aae2c7a6fbc06b163d37d62408cf09be720e46784df182862afa6f7c32b157d37b626a8abe9bd70fdc5bd4de990962a126f3c5ef16b937960eb88d09bc71fcc0524de181fe0d726efc437022d377604184850d25376e45889129bb307e40a44dd78ea20e12584c96b16112b562748ad49a67221c56ac3ff15a935ae5ea8d6a98772f1461d814497ef2eec5fb4d579aae34ca67dcbd519f530ae5d78c2a997f2f3c65f4c0d974e303268bcbab1a2d30ce5d38c3299d32eac6744ce5978a33925e3cbc70ae937565e280049ba72f544a94dd197aa1b426e7cbd50cd937365ea83ca9b972f3c1a34dc9977e0b926e3cbbf092137165d589149b872f241484dc1974e235a6dfcba70bf536f65d388149b772f041f34db99792223a6dbcba70fc536d65d888569b672eac3c44db1978a135a6d7cb9103a936b65ec87489b572f143e04da9978a05126d3cbcf0d0536965e787e49b472eac2084c87979e1402577cbcf12cd31765e380f2962b2eec1e94d8f9756187a6cbcbbb0b25363653c80b69a032ec40a84d7197b61872691cbd90c012dde5ec80d09b132f3c4bc4d87975604226cecbab05ed30565e781e29b432f3c1d34c2d978a06da56bcbbb01112f865dd840e997b2eec47c4c1f9776095258dcbbf087933165e7869c9b3f2f3c0194d5d974e096a69fcbc10a69316e5dd85ca984f2eec3874ca9943620426a2cba711392bae4f08806960f2e9c27e4af1974e173a624cba702d9308e51a87869a6f2efc2f44ccd977e1cb268ccbbb0db1334e5ea805099e328d44b94c0196a630026b9ca871ae534f65da8d3c9a932ebc6a44cd197763342681cbbb1a0534165da8d0494872ec45214af9975e2be2630cbc518c1347e5ec8d1e963f2ca458f4c3596aa30d26a0cbab1a812b9e5e2881f167a14f26becd7d07bd2bf65438b871ae5269e5ea833a98632efc48d887f03d617a2615c9f516a225b261ec14b113620f2639c4bb0ba930961d08b5e9adb23542014c01976a019412f85a2996330046584b6796ce35b25a7cbb10f2527b632a8a5715fd30165d884aa9b2b2e9c20282d50bf536164c98a87068235ca6c1c9d9046601ac5908d831b0a345c3f5876b1b2a30144a18d91164208cc68b8bc913b227b46938d791a522b7c18a880b13b205045a78d2915be05041198c2518ea113c1ed85cd090e1a645948c730d5a16dc61e8c2b110230c2615c755171230ac41287590a66115409c806708f232bc61e86670966269c6188afd0df2123c2bd8715114202944b5836f12ea169c66e8a050b521bdc0658c3912da2eb457381fb102e2f442518cf1042211341ce8aa1153e1e940af80a914a62d7452d8a5d19a530ae03982770af61be46184c259266258c388883d0fe60d54052842f0dee3094615807314ae199c2598c3106de1be4502857b057a2a245468a8b1a320ddc0598c8c969f068c53a8a79169e3334412896300be1c4426d883d0fe60d54052842f0dee34dc2bd80730eaa1be433384b31712308c070836f1892337450281c515e2097417484ab156a0d04583872493db27b457586f91a8a068c65480a50fe620f43888963126631cc2db8c26995307fc5248d750af616dc6548c5b022e34fa602ca67065d36565338b210466345c5e489431b2236544f6803f15d630140d189d902820cbc6ae8b031aee2b744ec832f13a6045c21b8c5b1b3e10dc1ae82e30ba6019c09c84550d76183c4124d9f86ba16dc26f82e303fe367c3aa80a500e62a1c66286f710ee2c6c1b987430f620f942828c1f14b21d7465e8be105da2b5c2038c2c9abb35746d08add18ee35dc57586f9057a15ec05281a31b3e043c66280730e461bdc34c84870b9a20942cd84db17c20bb460a8877171219bc6ce4c158eaa137c3ac853308aa04e403385d305c630526d0c5b7184d35165a78ccd1a89323655a8860960f0ddc67d4ccd8f52202c6668b070d5a2a546464bf197e22062613cc1505c6174c033813908aa14cc3ac88249b3b2a1c6ce4c2d97f21402602c6f913b2293c5828b4f110215ec3aa80a5150e1fcc41e871115ee0f6c2e684870d3225d413b86f700e621dc533832f171219bc6028d7295ef33341b4864b089e14a41978a95160d2bae5758af7185a309c08b81a31a7e2fb26cacd77162600fc4ec814114ce0cbc4128d951a522764533832f007e2e444e98da1176a00fc52a8b9114ce2e9c191875d1b0e36245bb8585156e348c3c1899b0d5e1b9446b850108fa101c4078b7303aa1d9409b87bf157d348e01f83230eba361c52a8b770b0a2adc3e28a89176a2e4453388310cba21f455f840717f2348a6c4c3230eba361c5da8a55172229945338ba702321b2c5468bbd156e36243c18831033221f40ea873916e6025446b838f097600346828abe9b431bdc1aa883d0e22368456e8adf074610bc13b8975090e17341ed8b0b089e0af41b4857b1ae21be46184da180e603345c4866f1ae60e246028137161621cc36e85010fca136c1648207193536563aa84df1a6e1d6429984550272019c6ca8da11626299c69b8d2d1102340403980cd14ce05041198a89151a2a2c5278b0b03460f6c2e684871b1a365c2d2822b09760ddc21d8d8f0dee25d40528d37184a30ac3aa8a071a31)) (q (ReplayFast.packedGroup 6 0x358c14c874518493d066b9800d0d5e33246208e791cf6387c70d829909fe171452886eb10b2373c3768df49e7f02546e04f3d94f229d40818c0499c714246714f3b9d323152612caff184a373a79ccf2f01d6388279bcaa11e6b32bc74b4f339baa339422c8bc29e6332046108cb31612050466e4f2f9bc23cb66108c529e2b2f7c78a89ab135e2e5a795ccc715423a62794cde51542336a793c9d91a4d3c9600b8b0d0d723924791cb6514c23c866b28f111e393c267848cac97472e8c038854f1b513c7e50b8a111e1e3a7278ecb651b1d29165f58ab917cd3c565258f149a27344c522864f0cd20552522ca4513593c6e5828f198b6e32ea78bcb6514b22be468d86c30b823baa78acc2f17d93c4e5c28eb09e23246476b4f0f82b227fc4454f0d970a099412e8eb117e62fa2785c6e1044e2f72784ca2f145a142456d4f0794ca298c61789ac9e0b295c3438afe9813277c5c88c0895ab018c2648871126a193c140879b0d8e2b52652cbaf16d632925fccbb5150e2fe25eec06317b92c465d58b109e0716fc5d38a0f1a1a33dc3f14d0b975e342a60ccbcf183134ce03184c910e224d41e38d329e03018c26488710c9e012c56a4d1b9716346a77fcb53176a0eac2d14cf597aa33d260bcab3182d32a65958705001e32a277ecb2b0b5a26546544c7f946604dc4888c7e9df72cac47e838b19513be659688fd0b1a19c277bc543118e36326d7c9df0a860b3c6d74ef5873a11046c64ef3965a18b402a86709de32cac2da86b119513bbe59685b5079a19c2776ca330f06126c63f4eeb93be1e0c4188dae9dd32cac0e18ca89dcf2cac0d88ca89dcb28cc1788c7e9dc728cc04e8c7e9dc328cc3158c7e9dbf277c3b28dae9dbb277c0768dae9db7277c23b8dae9a1f1ed46874d3b88561f7469d4c1d975e2e3452b8b6b174e199c268883b183a0ab276cca5b17520bea76bca5b1752043276aca8b177222d2769c9f5175e1ba2549cbcd152602ba645ca171915337e50b8cde9da328445e587fe9d9f28445e5851e9d9b28445e581949d972f5c4c14ec9979a284c2704ec796a62ed43714ec596a62ed40324ec396a62ed41f04ec193ea2ebc4b64ebf93ea2ebc2d44ebd96a62ed41144ebb96a62ed42d14eb9976a2a1c2964eb7976a2a1c4694eb59766088a759cbcd152609f2528cba514a2140a758cb6b175e206a61fcbaf187d3abe5d78b6b05593ab65d78b6b0a712a5e5e58a9102a52ef65468bbd152e1ce2755ca8d177a2a5c14b4bc3978627444a04b9780c6132443886691a65358e5d78d62963b274458e4bb7976e2a245cb4b95976e2a245ca4b99976e2a245cc4ea981b61a2420d4ea78022211428d4ea58d6602d43674ea38a5e1f542004b03904a0714581860f0d7535864128d61038935a64128b031ad1317e1b78c5f07ca1412584c36f1612032c2d34cfd99fa068a750c1a305c60d7269ac1a3091e1462673cce705f1356e1dc803f0ece202a56cc3b9065e2b646ad4ced877200fc56c86ac98a331441dc4c5598aa0ee26bcc32f09b635e4499805e98eb0cbc01f8c75089d327619784791ab52b86570832e9a4f349c18a832e992b052c11e8c9d19292c5e0a5823d162e226c07b4aed95da09640a54c89829632746444cd9847a336458b4add857a1bdc56e83a319d92c4e15e8073162622f40874c4b857a1d5469a8c4a98e30af4638810e98ef31dc2cd84da9d3f1b7426d4d938dee01cc56e8d9295bf1bdc0398adf12ea10ba74ec6f712ea0292694cd2906aa1bda64bc073192e2b7a74dc0c5131a1d8c0e94cdb90a2336c0fd4c839906214274cc88d03f532be65781fa9d2f00fc23c86ac998f00fc419880a9aef35dc6634e958e0a25543ec49b38e0a1c644d94b1f8e0a11ec58f4e938e0a013a748c70512b93a3e38287b29d1b16b404d89b29d1716b42ff4e898b5a19da743c5ad04e12afe09b87bf157d2a8e09b8545154532e609b8cb8950b04dc24c8a849d0b04dc4d14e83897604145424b5d89761cd45ae4e818976267273fc4bb101139f625d803c9cf712ec19f4e7989761b9a73bc4bb086939d625d843a96f70ddc03b8b7a9ce70ddc05d8b5c9ce30ddc4024e6f86ee09d2736c377016139ae06389369cd3031c3294e67818e0602732c0c704412cfe47e854d167d30d647e84d91869398e47e84f69cc323f40f44e5f91fa194272ec8fd0641396e2a1824516f539662a187811509395e2a1819716b939562a1827e9ca7150c45f4cf1873a009c6784e51873a16cc55f4e4f873a129c0854e4d873a062a725c39d0d2939261ce842c9c8f0e744b44c238c5a0bd46114a198c5a1eac50c4aeb8c5a0d9c5754e458c5a0cf43ec4e438c5a1f22720c62d121d38fe316835e9c7b18b44354e3b8c5a1d1a71cc62d09c928c62da8383146138de2da831b143138d62da801b167d38ce2da8629136538c62da8239186938be2da8835163d38b62da89869c5716d43a74e298b6a0aa2713c5b50cd538962da812c9c471d0414083049c431d0421b84b495f71d044908afa9ab324d432783c702a9344e49a864f1ab2344a70fc78310fa2afa70ec783002a2a8a70dc78311d22dea70cc7830ae62a1270bc7830c8a2d7270ac7830f99384e3c184649c231e0c32e4e0f84de308a706c7c31869382e0a38c349c131b1461a4e0781ae28c2702c1bd1461) (ReplayFast.packedGroup 6 0x3dbc63d8c3b1712398264ac0d317762bdc64a8af70612161c4318c451ede31bc68f86d5191231c42db8cbb178a31ea64acdcf0dd6392c64a8ef70d8132565848c211956378c68f8d3b17921b5461e8c9518ee08fc60f4e4b971a229c6f88379188a392c72780071da937ce64e85c319022a9c56c8a03196606945528b571dce339c5158be70eda32bc498856f0c622f445db8b0b15ee2f040f5841d1b9e31d4184858710c631046228f6f18de314c68f8c210daa32ac6448de318e232542db8859197637cc63d839915872e347564ed59a763b525e2cb8d1be126ce3778a0914021e146244f1998e23c6463d4aa599022acc5f54bb7993a170c6408cb3055e23545598beb08862d644e88c9d0b86320446a8ab317d6110c65982af176e32742e18c8119ce23545598beb14562f9c501844319662d647048caf0ade2f6c5528b0b15ee2f2468f8ef70d812ede6728b23176e2dd464e85c31902339c46a8ab317d628ac5f38a03088632cc5ac8e09154e32bc2b78ad91e9a24c43188bdb154a2eec6b48af7136600343608e611a3e2f146bb855d18ea0c3469d8f071d42317c4538df106f2303c7258e4f15861bac76a4bc593662bdc65d8c591d423c1c64e85c31902339c46a8ab317d628ac5f38a03088632cc5ac8e09195e15bc5ed8aa50d82347c3328bb716f22ad45e28a83061a2a5c76d49d193a2272c6ea4ecb930234024d9cb0b15ee3bda730c4ff1d713bde5328a6316b92ede64e85c31902339c46a8ab317d628ac5f38a03088632cc5ac8e09154e32bc2b78ad91e9a24c43188bdb154a0abc6b48b0b15ee2edc5e48ae719ca27445918ef7171a2e3c62f8ea11e0d3bde69186c1000e06b473d8ef6976f32742e18c8119ce23545598beb14562f9c501844319662d647048aa7195e15bc56c8f4d12622ad43188bdb154a117c4a18d6915ee2edc5c68b8f1712317c68f8ea10d8214dc6ef8c411b9e2f0420189bb138a271c7b78c7b1876157463a87451e0226bc6898d911c412ede64e85c31406320465988d5154e2b647a68ab50c622acc5f5844316b238245ec8bdb19ce28ac5f38b55154a2f1459582af08be2a0453f8a7d177635a45858af716ee1b0400381ad1942310473b8e791cf639f467f8bb70ade24c46e78bc1080627e44fb89bb138a271c77b8ce51baa3ccc2ad876b02f227440d588db0aa231d473089b306ca1bac3a28ecb13c20bf46ee89170c660c4429285f09bbb344c5288ddd07a2058a6eecddd1bb637646eb8ea90c160a9c2d74ea99d523a9c7528ea31be2351c62f8f751d423a6c5b28e209eeb04cc18e819b018224ba783ce211e0d37c64538eac9def2a0453f8b27165e396c52e8ef71af619fc3458a52954f2a646574aa5993a170c6408cb314062f445528f4d15b12b0e4318c9d0b8632046598a0316862b0c5538df115b206947738bd10eda373a7b9cb41170e2e0461d8b03140e32e61d58ebc987735dc65d4f7197161f3c5418aff1a1609947924d8d965a0ddc1458d8c9edf34c457a89b51c2d35fe6298b091a622bd44da8b8b0f9e342c57f8a751afd3b465bb8c43134d3da62f98dd29ebb325c6a58a6715c13d865248cab13ae312c7b08b971aea30bc4d64f639d62328c6b24acb96b23cca6d0c6131b413db65a68d869ec3299c6ba8bef1ec2250c6598c2118a6276469a8c81196e2b844ef8943026a132c18f8e8f1a721eb47438f6c9ec3210423a8ec29ebf2d2c75f4f6d9842314c5f78de113aa352c58c8d3513b2349c7948cad08ea14244eb8f6d17de30846298d3513b2349c7948cad0a1237845c88d4b14f229cc59c8b41168a2d2c5a68d611e9e38845b28f5f17c628ac65a81031ec238c45658bcb16ca110c6948f631eb92b2e5768b9f024a386c7ad843115963cf27b6cf6d1e5232cc6408cad145632d47b489d51632275c7688e211ede2d945e58d4b1ee22d945c68b9114f229cc54e8b9f024a30ec70d8cb902d20edc76f8d8f14b2253c5cc4f7195da1e842218f2b1a520c3416b811114b230245e08af09edf3d3c75f8111032235346db4f69822236dc4ff8e3116ae28627b6cbe3022236dc4e489c5138634a46998ab71eda2e445398a77174e2e347af8f689edb3d3c7b5c1911d7d3da670c8f649da338b408889d51ece2bc46db8b21164627146998ed1033e02ac6a04f6793aa36dc6e289c3033e34ca7b2ca75123e1b0c7588ead06062d827b1ca591dd53d865c88a7314ee280c5148d291ac629646078de89ebf2d945c88a7914e62e6c70d86c31ac53d76218867f1e793d6e70d85371add3d665c88be30592093c5cd8cb916f63b945418ede9eab31b46f18e9d1eaa3d2c61e4f57928605045a58ebd013e3afa7aacc6d1bc63a740098c3c9ea706446fd4b97935626bc5cb4d2794ce349a7a8c943145218fc2758e0916723b127a7cc2116113d365ad8ee69e97271c5928df695ef192c57b8d67196d3d266f18d4b07b63a7c6368c3d19823a7463388d503d608fc6134f479a96336469481eb192d3d166788f4387c636927a0ca6f14c22b145408a9114f229cc5c483411ae61abc4c98cc91c2a387c70d8e6f161a36645cf84ff1e7a2ad454b82991e820c346d18ed7040e211c6fa4f4197122b145378a611722299c53c8a7314ea29dc3378f4117122b145418a670cde35cc00686af1a4a32846208e771c3e)))) (q (q (ReplayFast.packedGroup 6 0x344c98c031cee32146398e6f161a3fa47f58d469ff32e146b94ff3952a2c2c1ed8c6d190232cc0a08d3118a634b47f78e9d03fe16dc6838ff31fef35cc75b8b8518723fd666e8c7a9fe734a45e48bab18da00346648dd7099a2b7c643876b01ce30f27f8cc8119661bbc4e28fec9fdf1d7452c8ab51d360a143958daf18ca2de46878c7f19353fb65048fa9822236da7d6cda5190e21641648c9a9a8f2a2c544830d1e3a3eb46a34feb970e2d945308feb1fd234a40888a0916ca2a5458583db18da320465986ef129e3e146db8adf13920b9c76f8cc1059217cc7d44feb9e3a35947868f109f533ea46a14fe99412320465986ef17823e127f3c30d186e31ec7f2c26503be3ab4622800716ee347c5cd810319353f8e66189c5190232cc3778a09022236da58ac5610f462c527f0cae9149e3a847108b6514b21d746d782851f153f7e5338a7e9b0f275c4ea8d871a822c847dd4c9388ae2e146494fcb93ae27541198fc51f8e089a649c66719253e567ca8fb693df275c4ea8fc5044e2c847b64d8995d2293c6408fa51966352c4a18de303fe16dc65d8c591b223b1e7508e2094ff29fc66c49f395d2293c7508e21169a27647ee89f31d8a3b1c6c489fb091a27bc07c86210eee335c743863f1f9630d27eec1351cbe18846c48cc50c2618fc66b4b0795162a3404a8b0693e72ba45278ea11c4227cc5a68ec69fb7281c5a68ec4991b295c5468a890caa32327eccfb311453ef64eb89d50dde08cc7de8db69faf2ba45278ea11c4227544eb8111108236443d68f031d0e3ef27b4cab51ed13f3e5338fce9fab27645338ae09fa734b468389d903fe378c6a58a6715c13ed67d28fb519753f465278ddf1d42299c62c8fcf93b23eda668ccc10926319a6c3cb511b0d324e2b08c9319a13f366618a4f1826377c7508c59197616dc0ff8de31a9632046598233152a2c2c6a0880d0ce63a7a7e5cb3d1b393f0e6a58cc3152a2c2c7e14fc993ae27541198fa312fe29347e28ad51f8f2c844e38ef49f8b067c6a04fc39f8611b43398e9e9f87330c6408cb311be2a5458583db182a12f42c78c3c9f83130c1a089a69f7f077c5344fbd9a82270c7ddc19f044d3ee661d8c589f6f2b8465d8fb59a9616dc6f181fe9eef293c6ef8cbb1eed3ece6328dd29f63319c0ff4c1d812a30727d7cc8f1b2d31f65338b0b07b62a3c5448d4b187a31f474f4fad8742365a7d5c6ef141e27140888db69f53216464d4fa792862ba45278ea11b2238827d2cd67152a2b827d1ca4f1ad233f27d0cde3157b2b846a54b078be6371a58aca8b1512324c58a4af195e227e45834abb965a37946598f09190232ec66185b703fe378c6a58ae115762af46714f9f88863e765ac8e089f3728a47044f9996a205045968a9f1536281475f81911d32089c62a8f979642271c1c68df69f2b2af455d8d0399ce3e4e5f58a2b17cd30ae5028c2a9f1b281c4208ec29f232f9c5f14f8f9a5a2ba452789d91d4238847c789d916160f6c6368bc91a5a03c44788f911f1a319c0ff8a071a0d3e465968de51a5a34c45478a891f2234b46408cb312863e4c6408cb31286050458583db18da34c45458a8f1512378c6338c3d18c2213c6428d030966199c6cb8bd1185631ec6c88c3a9a07115c6814f9383fe36446834f9199862b8472d8f5d195a352c6308de3109e07fc64285b71a0e32ec5a68f871f122f44615856118f53e3e6638f3519022b846598d4b1286378c0ff8d911a0d3e3658583db1a5a2a3c54483a11f120c4c5fd8c61187a378c0ff8a071a0d3e2e5468a89156a1e727c4ca8b15122c542598d969f0f05046a88adb0f5a3b127c2c11115e1324e6498eae9f072cb46f28cad141e3e0c088884115b63b0c18f8d3915e12b6e284855d06a22b6a7c1c6ef141e04445784f8197d61c2c5cd81df1dda3dfe29b8b769ef33de46614f7d988e250c5038a67108232ec76185b703fe378c6a58ae119863cd47bcc55d06a22f927bdca6713b234b46098f7b1a0e07fc6f18d4b1dca2b843778cc3196632027bdcae91ef6293c7508c59188e1bbc7bc85b719753dee7108d9119ee3b927bcca6716160f6c63681ff1d3a271462e4c4794ce32cc6408cbb198616dc5708c4703fd3dde62c8ea09d372a345448ab50f6a1e72609ca4d18263dd66ac89ab135e26c47804ea3938a275c4ea86ef160e08041138ea596423bd2753cea11976316263ecc7d18c13aa66578c509e6b2a7c79a4dd7990a39dc5458a891a06365c1818b629593299c5748a4f1986331c56489d917922a245478c6114ce2ba45278ae11a96378c0ff85b7197631647508e2112e231f46bc4ac99cb603c44ec8e2115c23a846a58c591bc634bc65d4e5b95da29fe4ec8ae098fb2e7c63e4ee5941204445784c5d941204446a24c7d876a31f40838e85194e12745c88a4d1712317417488471936171c7728a7f1cb531765c48c5d1ade2b2466dc5c71935331e5968a9f1d32331a596c9d91a4d36c65478a89174236c277ac5311bed396e72d8b2d1de937966f28a9f19b537666e28ddb9d0e1eb2534c2651d5931765478a8b18b929ae5358a691c2d377654c8c5093c32c8c6d94ed59ace170a4dac63f0aba382278ccd231c9e2e7c3578c891e323dba57acc7b15ea26d469a89ad17de30ba727cd231cc22e7c6838c8918e12f1600385371992) (q (ReplayFast.packedGroup 6 0x2c0c62f81df14d231146078309002e405e6e7901585aa37027e4cacf1b493f9619a8d8098b7316c5d58f351fc61d1452a8cc3190232cc4a182331a5a34c46c88fe503fe341c7e48bc91b0e31ec6498e6c9f932eac3a289d713aa295480982c9193613fc75b800d1a4a2bfc7cb8e6c98b73cd47f18745149e31647508a5519862a5458583db18da2ba47f08e212022402c80681ff1bc6319c79a830d19862a5458583db14aa3cd43a28ff1198207ac0538d4b16ca275c4ea8c811966117c0698a9f153630245e582c901ce28fc64d8beb187a28a446a8403138e089c43f8c5b08fe3f2262dca3517aa3cd46618d71171e094c71e88d50e8a3204659845f152a2c2c6988f0f191621fc62d8bff18c62bfc6d187cf17523d4c63d4c5b899a0c246d28bcd040e316c0bc8e9e98b72f6c6408cb301a61d2c62d8b1b17a22f4c6e74d8d9b1a2dea809cbf9190d39b65c48d731b0a00347368c0f1a4a2bfc6e08b5f0ab2077c7564fe593ae275452a8f3519862a5458583db18da378c7f28c671f2e12fc5fb4f979986320465981411a622a7c54d866718f62d445028ebf032232bc1138f9718a13f9654a8b0b07b632046598fcb17921dac61e8f7396d2039c604500d94aa2d943a28cc3190232cc0a08d3118a634b42db8d07170e2bf400686af132634947758d9918de2bfc6e082c90f9e11f42ac8c9b18f633741868c37020630145b78d6ea0171d143d1833517ed3f2662d878b1d513fc6583809502e62ffc6e0501196ca29545d38cc3190232cc4a18d31140e210475d8b4b061a31ec588cb110ab2346a7f1cf351fc6404479a8ff11f4e3f8c7e489c51756330c65d85b703fe378c54a8b0b07b631b46408cb30dde28248058fcd18ce40340808cc1097e375a806ca091986320465986ef1ab93fc67f88f351f4625fc806900718262d947114ff19fe23cd47f18fa7201a330c6408a9516160f6c65d85b703fe378c51f8cb312863e8c4bf8c131c463dcc7c68c3b1fd22f0457e8cc9099a264c58686af17f62d946f18cc3152a2c2c1ed8c6d127a1bac6338cc113ae27546f18d4b152a2c2c1ed8fe517920d0c10a8e9f201230f27f2cda31752029c4eb89d5152a2c2c1ed8c8119663e8c4bf8a4d151e2a246d38c61179a3d546fe8ad5013e3f92808ccc3190232cc4a1901117b63fec7c68c3aa023330c54a8b0b07b631b465d85b703fe3fbc74e4fad9f5a339a635cc6b1b2d3fce6648daf16e635ca63eccc3152a2c2c1ed8c6d197616dc0ff8e9d16ca401a7d6c40709e63e4a6ebcdd70b4a3eb27e6c9c504c635727e4cbab198632ec2db81ff1bc62a5458583db18da320465989431b2230ec7e48c67127a40045e48fcca003375c8004fc999862a5458583db190232cc7e48bc90ed60e6c61e8b6901ce31f27f4cb6515fa1abc7758a83199213341b68e4d001a31045308cbf1b9633d46e983430be62a4a51fccb317960b240738beb187a28a47ce4fe590fe37ea807ccb313fe27247758bcb0592039c5f58f9d18793fc66618f351fc63fc48068fa312fe304c7118b65200e3e8c4eb89d517b6330c65d85b703fe378c6a58a9516160f6c6368c811966034c4bf8a4d201e281c6618c811966250c6b488411d762d045a28b4b061a2c0c7f28c5ea01f30ec57e800d1882403c6f18cc3152a2c2c1ed86eb147e029c6604a3f9bc6330c54a8b0b07b61bac6608c6d127a319c5e08d4b190232cc0698a3f17920d0c10a8e9f1fd630f251fcbdb15fa264c5868cc90d5e2e1c6f18cc3152a2c2c1ed86eb198231b449e8c6717823e8c4eb89d516ca320465980d319ce25fc5268da3175228fc5f38af31bea28a451c8fe901ce30f47aa88d51fe62b52807ccbf17921e8c1a1821518ce3a7c61e88d51eaa400c56a81eb09ba33045f085f317a2373a806c9c51986320465986ef1fd9402e5048bc10dd635143c88cc0a0132354801500794b21d7474d90059cea3b6a801cc811966034c54a8b0b07b63e8c4bf8a4d1eaa307c26e8ad4997f2bf466484cd13262c340068e7b1cf22e1c7d18a6113ae27545b28de31a962a5458583db190232cc4bf8a4d197e368c6d282c901ce2ea464d8f55053213fc67a8859040e2b5453e8cc114a23a7c17e85c50cbe2eb46fd4feb847e235460f4ff390fe307a51fca3d147e37f26facbc117b6352c6618a9516160f6c579829909fe28a451c8fe901ce0eb461e8df502f23ef64238e9e9fd32fec6408cb308be2a5458583db151e2a247758c61139235b461e4ff1949e3a846ef8c13138a320465986ef1fd93f8e6618c811966250c3778a4f18b23a846ef8c131fc63fc47c68a0902223fa47728fbd17823e9c7f94fe9949e31647508ddf1826330c7f18ff1190232cc4a18ae91f1a38845278c591d42377c6098cc3152a2c2c1ed8c6d1a5a3e9c7f78e9d1fd207fc6838afd170e00344c98c031cee32146398e6f161a3fac6a35001801a16947fd8c871fff3adc1648ffd89fe326a7fdc40709e6326a7d3c89111e6326a7f1cc59149e3a846ef8c131986320465986ef17b63f8c5d58fa71fe23b94504811117823fcc7de4fe3949e31647508ddf18263f8c5748e211ff61ed47f04ffb949e31647508ddf182628245ed8cc3152a2c2c1ed8c6d1a5a3a740ff85b71ff6330c6408cb3128634c462988411d762d045a28b4b1fcd3fee6838afd170e) (ReplayFast.packedGroup 6 0x3c743e78da318f63e5e0218cdd186d3e6e2ad8dab18793db65b38c3c9f872f2c25e8eeb16d230f280ed01d1a5a341c0ff8de319ca29546618fe3152a2c2c1ed8fc3178215b47b64fc3a03a34b468381ff1bc6339452a8cc31fc62a5458583db19023f0c5e5863f097a2fac61e8ab317362da47cd4fc3949e2ba46618d2d203a30ec62c89d713aa3a8468381ff1bc6339452a8fe3152a2c2c1ed8c6d190232cc46f8ce71f863e5c6618fe3053240746968d0703fe378c6a58a4f187631647508d7719ca295454a8b0b07b631b46408cb311be05046988c531fca378c6a58fe319862a5458583db18da320465988df15d216ac22b8cc118ce0b1c60a88f10ab60d3c7108c3d1d3e2e3c6d58b9f108e3a140834fe59fe233041638c151fca30f45b48dab109e12746928c411cee318c57f8dcf0742077c6338c7b16be0d3c66e8b8f1b463a7c0218c369f2f326c5f38c9f1f2e2ba4478855b1c4230f45b28dab00fa40a27cbcc6708ae36047cb83351c413df65b488ed205236aa7b6cff119813e6e63f8edea05336bc24e4fc39bc6352c7f18cc3152a2c2c1ed8c6d190232cc46f8ae917923f0c60a8c6708da3f2c74f80571c413f9652a8ae9149e156c0788c671fca3882742ce851add40767f18cc31902339c6598a071ef2407481480fd16722f9c579863f1f3533966488ce51eda2f246618c591efa30ec65d85b703fe3f8c54a8b0b07b631b46408cb311be339c5c48d73001a33246208ee31eda2f246618c59197616dc0ff8de31a963f8c54a8b0b07b631b46408cb311be18fc7a2858f1126319c74f841d08da3052771caf317d62f9c5598b9b1dc62f2c64f8bc1083a3f0463350299fc6330c6408cb31286281c7bc8ec4a04f300c76f50258f223512811ca59156a2a2c5468a890692371c3ce873d20430ff464d501f9bc631b409e834918ce33042ad82c7182940767f18cc3190232cc4a18f791d853db66618c591efa30ec65d85b703fe378c7f18a9516160f6c6368c811966237c6738b891ae61abc4c98bfb18de36ac61e8f45097a2bcc5f58be717362ddc1d08c67083a156c64f4f45998631647be8c3b171235cc3578e15001a31047f18bcf190232cc0a08d691f4625fc519863f1452326c14c8f4518262a5c7b68bc11c2a330c62c8cbb0b6e07fc6f18fe3179e2a5458583db190232cc22f8a9f153630f454b901d1f46304c7f1897f13923bac5b28e2301e2330c6408cb313ae27541198fa312fe29344e38ad5033e350280ec403132e32bc6284f6d99ea373c5418bd103be3bac62f8b651856388a6d5ca8f15122da45cf8daa9e8b3f8c6618c8119661bbc4e28a09114a35727becfe3179e330c6b38f7c99cb3f8c6618c8119661bbc5278ea11bbe304c4e288a518b92fe667382d7049e3e4a549ca9319cd270643f82269e93378c80ccd2f19753fd67fa8c369fc7277c7f14c5b90e62acc5cd8c7ea01b0c240b98cc3152a17cc60b8d4310b237ba7c0cbeb15663e027f1cfe31e6a403479a8fa71986316c65d85b703fe378c7f18a551e6a2a5458583db18da320465982af01a61d147f790191fe23d245e489c118762fe45e582c901ce326c5f58c3d053213fc5918ce51d6e23540068c671a4a310457f86751b9d3d267f18a551e6a1d146618fef1fe2406462d8cbb0b6e07fc6408cb301a62a545858f4919863cd43a28cbb0b6e07fc6f18d4b14aa2a5458583db190232cc4a1823319ce281c5a68c011d763bfc5f38bb316060a645c181031e8a081c74f8a3f01ce30f459187eb1ed93d2661d90130592039c64d829909fe3adc0068cc9188213346e78da517a2081c1d08f48a01b3e9c8064a93912223cc7c94b0f961e2bfa808ca831ba5403652a8cc3152a2c2c1ed8c6d190232cc1198ae91a5a34c452787451fde3a740ff85b719763164750900d149e2ba462c8ea11986320465989431b224044710500da01a341c7108a931792361c63d8c931cd92a4e3a28a5520372a2c5448e6d17120e847d78d8493832f246f18cc3152a2c2c1ed8c6d190232cc157894319ce281c7ed8b4d18022f9c36a84bf15e630f46338a391646274646a8ce4947f30246438b79045631bc6b750199e6a3f8c3a28cc318b632ec2db81ff1bc6295454a8b0b07b631b46408cb301a62ba45278ff11982406479a830d198632ec2db81ff1bc62a5458583db14aa3cd43a28ff1198231b48058c6703d62d946408cb3055e117c0698c0917960b240738a3f19362fac61e8a37053228a446a89d11e1e100c4e089f9138e089c48d887f2036330c65d85b703fe378c6a58c8119660abc3a58943152a2c2c5498b37168a332c58181790cfe040c74f82071e892a4e75d8eff176605f45818b1b02062f347a2501b98762bf40068cc9188213346e78da517a2081c7a450199c423a8480c8c3b20362f245fc82c901ce326c61e829909fe3adc0068d2518822bfc6e7867517a22a4a80dcde319862a5458583db14aa1d147f88cc1014e275c4ea8d4b190232cc0698d6920260b240738c9b053213fc75b800d199231042668dcf1b4a2f441038f551d3e3d241138c930cbe0e1c7a98c5e9527319c0f588d519792fe63a28a5514c23fcc5fc897d0612372c2418a93053213fc6e78eb717a200343578d251dd62bfc5b486751e9140666618c811966250c6b48a0710823aec5a08b451696))) (q (q (ReplayFast.packedGroup 6 0x1dac4f74fd783223d7a588cb6514aa2e9c5884fab99ca250c7d5874b08be33945338a550e8a3fc453f864b07b631b48058a131fad3eae78f8fcf18b13c7e5748a4f1d4236447104a138b6e07fc6f18c671a962b8450989db13ba285c78f8c310a62089a7ebc9431976406e52a8a071a62314c4208ebb168a2d2c61b901b18f53dee5968de5206e32046728fd114ce3f4c6098f7b178222941318101198e29fc2f98fd719ca3f447d58c129faf3c246238f5d18b231ac7eb8bc91bad3dee6728fd11826271481b8c811fa63dec8198a0714ce33945968de51a62314c59a8f09188e2b846a58de3108231740ff86df0b6e397c75d8b41168a2d2c7f350339f06331a635ca8b15120c341d08c6b1b9d2c564a78b14966b281c5a98ce515162a3437789431a8a2e9445787850f223aec53f8b350dd617cc5008dc714063f6281bcce51fa640dc6728cb312863f4c8198a451f1940ce8198d891946331a81bcbc114ce33945808ae11a96378c0ff85b7149e2ba47ca8c591d4232cc4a18fd11a62314c6c88a071082388475d8b45169630dc63d82651f56304c52a8d1a9f772f3c5338ce51fa63e3c4f94a4599ce0d442ae8a449b072f244f74c7f96ca0c346044ca394ce33945808ae11a96378c0ff85b7149e2ba47ca8c591d4232cc4a18d3118a6364450388411c423aec5a08b45169630dc63d830d04ca1f3c78e8ca31a41362652a8cb3160233947ca8d891fde195455a8c7f14aa293c5748c5913ae275475081410466299c67283090b0e2ffc60589ed17fa23b472d90351c422d345918d831f76371263fcdd30532326c1fe8bfd050a1cac6d78b7918fd40d65968d31153e2a6c19a87cf1eba31ec5058b4b1d823d1665786311ab5362652a8a6719ca2c045708d4b1bc607fc2db8f951966250c5c88d3118a63624503884116ca3aec5c78b45169630dc63d826516d61f3c68d8d2117ea1d14361834d17f638547758e1916ce3d12819cce519661bbc7e88c13141e3e12818c75d14b23022817cb71150940b6673816101023e4a815cb731dd53ef612e8be89eef339c30c85c71f25336e30c8cda9efb2f2452c855b1ef934be0b08081193533966728fe38e161db464d4d15801a39d452b8d14a037099468d4ee391aa3d2a7becf7d187933966728ee31f663394771901b1fc6330c54a8b0b07b631b474e81ff1a5e2e246b9800d1a4a31046398d29178231b45838cc109262b7c1d09015934e373c541901499a32a345448ab510c20a143958cc918ca3adc3b48dd29dc73394771901b1fc6330c54a8b0b07b62e246b9800d188233445e08a9516160f6c6368a4f1d3a34a40ff85b7197631647508ddf18261f9c4838adf19820e847f24cd197822ad46e989a70be60e8466881ff0b6e3ddc60987e7120e3ef2668cc6d19a2378a7f2c5f31b9d3b8e80d8bc119ca330c54a8b0b07b631b469781ff1d3a3e6e52c8a8d15122ad4430872b18ca374c14c8c9b17360ff463f4fbd9982325a742cb0d1e39406e6618a9516160f6c6368ce520363ecc74e81ff0b6e29546978d291a963f8c6408cb311be05046738b891b0a35cc5868ca70d5e0db47428fbd17963f047758beb16d23e6a6b3cab317d5407e57488f10ab63db47104b178b562c1a7cdc7a118793ece55a8655191a303439582d51f65406e672901b1f36296455a8a8d15122e246b9800d1cea3104107886117960ff44768c9b053237340ef8cc3190232cc3778d31149e2c5c7f18cc3190232cc46f8a9516160f6c6f1901f18792c5e0ff85b71976316463d8ea1140a377c7c28c129f3733946618a9516160f6c6368c8119661bbc5278e9d03fe16dc65d8c591d42377c7728c12a037330c6408cb30dde293c80d8c3b18b23a846ef8c1314123e1280dcfe31986320465989431ef23e32697cfe31986320465989431a5a341c7bc8f8c9f832acc80ecb9b1dd933966618fe319ca2a5458583db203a3f045e0841d0ada29545c48d73001a34946208dc11fe20b546608dcf0742325a7e0d01d19ca29545c48d73001a39d468a8cc319023f8c6728a55203a2e246b986af1f8234bc6618fe319ca40745c48d73001a31046928a951b0a329c3578a5516160f6c6368c811966237c6f18fc32036378c7f18cc3152a2c2c1ed8c6d190232cc46f85ab08ae330463382c7182a2f247cd501b9fe2370466082d5058e373c60a83a117923e6c6334d2f9a5e330c7f18ce5203a2e246b9800d18820db46408cb311be339c54a8b0b20362f2464f8c1517ce2f3423682c7053213fc6788847027e3a7c6e785ab19b1406e80d8cc31fc640746728a95171236146538b0d1ae60db43578a55190232cc46f814116160f6c6738d4b1f863a147de501b9fc6339480e8b891ae61abc70a800d188234946c28ca7161a29545e78dab2036293c5748cc3197631647508fe3190232cc46f8141152a2c2c1ed8d3118a616ac22b8c97162e275c7f18cc3190232cc46f82af08be359c2ad88d5182a3c3c573846d058e3b8a58bcaed162e0b1c60a88f1069e3f9280dcdc120360b545b28dd31e8a3baa68ac65517fa34548104fc1979618fc7758beb16f22acc7764f4595662a5a771cc8b17863a2e74584c49f7b327c60a8be7179a11b414c84ff1f7a33c2742cd4b149e32ec62c8ea107b634c46298ae9179236ac61e88ab01e23f9674f8e2116ca) (ReplayFast.packedGroup 6 0xa6464d501ba06e3fdc6984b3594123572819c55b1cb5408e31f8a290806069450c4a1391aa396a7b1c63f1452092a7fbcff718a5276e53389da9ffb3ff46638c8119663d8c5099037205a408a7fecf63206e3fec7fe4f6399ca3f446098a13157a27147b1903712ae40ca7b1ccc719023d8c7f64fbb89e6387a814c40709e6338a509cce51fa2304c5048a13205240dc7fd8ffc9427331c6408cb30dde3e12814cce51fa2304c55e89c5205240dc4ab8ce51fa22cb46f28cad142614247848abb1f7540a66638c8119661bbc62e49ef99e6269a6a3c1911da5408e6728fd118262f0452c8ea3138a1bbc7f64ea399a240da808d037170a29643778ce5151a2a2455a8f9b1ae6003473a8c4110c2269c80890370dde33945748ea31c422bc457e8ba50952003453f8e7518e6408a808c5611bad311e5068f849f3733941a48f9a9b07409c57e4f9b94fe12a45784ffda06e3a6e52c875d1fe60a1474d5033965a37946568ce51fa2304c55e82631bae2f0481b8b2d1bca2ba452790330dde2f046728abd1fa2304c0808a6714fe33945048abd138a3ff45d28db6a0673c2455d8c5920663a840308a671d0e3e6a7b1c6ef19652c5681b8b8919ca299c5708d4b1bc607fc2db8d3118a6347c5bb8b9b1936040c4238c371af21dec0df80791bfd3eee6098ce5157a271462e80611d0e299c5278c591d4240dc5748fbb162a3eec6728abd138a31740308e891d0e25947138d390cfa0444533903715d23e3c7b18d831c422d9457e8c47001a1abc53f8c4120223baa58acdd71f373e6c81b8b8715fa2c5400689931cee32145868d469f3740047108bc909ea3e6a808c5f32021360e6728a8f15123fac6c18e5a9f77339455e89c518ba01847448e8712ca389c69c867d0222299c5748a8f15121bac49e8a7f1bae3e3c6238e211fd6396c7b18d8398c22f241288f9b9f3635027b1d037093a33245c48d729fd7275c4ea88d516461dac7178fc5044d311e5338ce516ca311c5e482150686396c7f58d78988f40dc5c38afd13262c346d18ba9199213343578bfb1c7e275c4ea8ce5151e2a246238c611b4e396c5e68b251bfe089c04f89f2988f40dc57e8993161a2e1c6d18ba9199213343578bfb13ae27546728a8f151231846d38e5b179a23546ff8e2f02fa311c1134f8f94ce2af45e582c901ce2f8c72d8a291ad927ce43f8e44988f21fc58d503399ca2af44e28fec94271bbc6728abd1fa2304c4e28c5c9ffb40dc5458a8d0be6371c0b988a31992319475b8c171ff9357e6538b669f3b32cc7ce8bea957b299c55e4fbf98a62d045a28b4b186e3efc63d4e0d945238327ecca831fb135ae3e78f711ad6357c7584f8391e622446714f9596023e526cacc630939276e4ed8fb69abf20dc2ac8dd31abe36fa6b5cc45181e0c2400b8d6b1b2a374a81bcce51fa640dc7c14f9b901a35e27c1cfe31f062f046728a671f362af27c1cfe31f062cb46f28cad19ca299c55e8fd1142633945338abd1f6633947e890331825284e56d8fb318263e3418f8d391dc940ce3778ce514ce2af47cd834914fe1e445784f839fc633945338abd1e3e32cc7d98f829e3f32047f78cc69f071bbc6728fd11826281c7c24abd9a52276455e50379fc640da78bc7cf1e2d3eae0ee87ef19ad3dee3d68e871b3940de5338ce5206e32047bd8a591f56331c7c186551e3e15b47f88a7e9e3f2cb46f290371ef63eac6408cc71f0632b46728fd31e3e195452c8a6719ca2d948028bcb07fa23b472d90330a122b6c5f18a2916b230d43108d9f058e284a78fcf1f1e12311c56d8c591f1e27ca78fcce5198e3c7c7b18fcf18b13d8e46f865514b2299c6728f8f1ec6305278fca6719ca2f2c25e900516d2396a7c7cae9149e3a847108a6719ca3e3c07888ed1cb540ce46f8a6719ca2d9480288ed1cb60ff464d8bcb0caa2ad452c8ff1053229fc6e982c7061230545ff855b13da0cd46eb500594b240145fe4f8399ca3f447e98c13114a3e0a7d5cfef1ef72cb46f290371902299c6728fd315d2293c7bd8a551f562f047f88a7f0ada07ac6638dd7201640cc7848c4718b23a8478f8e210f5a3a1c6c14fab9ef629545968de5206e32046568a6719ca3f4c5748a4f1f563eec52a8b2d1bca32b45338ce516ca27bc2848f0915b63e347ee8e5f0c4240a47f88a7f058e367c5e5863f097a36bc5f18e5b093a36c27ddcfbb19ca250c78f8fcf18b13eee7848c4715b631647dd89f31d423c7c5e58e211cbe23c43108f5d1b3e115c7b14fab965a37945748a4f198e3eac7848c4718b23a8459a8a6719ca2cb46f28fab1e122b846a58de303fe16dc623850914aa1d14805901b1eba0c7c7478e9313ae275452a8a0714ce3394698830d18fe2f2c16480e717c6396c51488d50806271c1138b111fae31ea59acf1f1c421eb47438d82a06733944a18f1f1f9e31626ebc9d91eb93d8e1638a139fe229fa814cb6514aa299c67285ab08ae29fc7ae82c70ab6367c72d8bcb20522d9a4f7ca5514ce33944f7874b08be299c672864b07b631b42d5845714fe284c7b149ef9fe229fc7b185b703fe378c7ea8d4a9ec7250c5b28a071a62314c65d8841014e0b1c75d8dfd16822d145a58ba9186e31ec13287cf1ec5360e3a28a5514ce33945458a891b063dcc72d89ef1eba0e846cb8449017e2ffc632901693df)) (q (ReplayFast.packedGroup 6 0x29545338b2d1bca32b47848ce50caa16ac22b8b351fbe375c3578993058e029c5fd8e151dd62c345e58dab1792305407c8e3f16ce015c54b8d79157208fc8088cb49b5740dc5c38b6514ce368c5d48dab17962f3c6728e5b152e156c55c8c15196a3ccc07c4cdf9c42337c47889d513ae33945338ae11a96378c0ff85b71ffa29545968de5195a19542d58fdf058e029c73686af1d2612f446a8c1501f20b7c2448e3b1d2238ac5738c1e9d27396c5b48eeb179601f460a8be301f20b7c3bb8e931d0e408c7e289c7044d39b681b8d2f1a62314c75b8ee5176630e443a852b15d5337e22b8dd699b7336c66f8ffd14aa40dc6978e6c99b73ff452a90371a5e336c0068d251882370416a83a11b9d337e5e79037170e2d947fe8a55165a37946568d2f166a00343578d151a4a31045fd8e151dd63704564c2d51ba62acc5644cdba06e2e2466d8d7295cf2b9c11f8bc29f372e1c52a847d04ba3c946de4f3392022baa805cb2d1bca32b45b18abb196632047848509198e402c3a28ffca017311c81b8c81198e3fec7fe8a551a622bf40068d2515fe1f3c63d8ffd14aa40dc7fd8afd001a34946e08b650d5e3bac16a8a0519ca2bfc19a8dd71882402c6e787df00b20d145e88e3b1cba38ac7994c47a06e32cc6408cc71ff63ff452a8c47001a34946208dc105aa373c1d08f97a06e3fec52a8e6c9e673b0459b8b3914ce2cb46f28cad17960b240738be31cb623547994fcb964238ba810ca051aaf18c46ab4dfd951a2a241fe8ab70f393ef65be8fbc96c72d8c7fe8dfd19ca3f3a802d021200937f681b8d2f14aa2f3c0a08ce515d2293c62c8ea11faa352c6f181ff0b6e3b9400686af1a2a34946208bfb1c2a37f481b814118b2293c7508ce51faa352c6f181ff0b6e3b944c98b0d001a328469286af13b2295453388df1a62314c57485ab08ae3f7c6eb82c71f9638845b28b871fd63bac63d8bcb182a2f241a78da31f2e35e26fecdc115fe0b546e98dcf15662f447328dd71f9638845b28eeb15932d9c54b4fcb91e23f2a5b1cb6318b2299c56481ff0b6e32ea805c745188e003462090371ff629546928dc105aa374c5598c9b1b9e2f4466484cd14ce3394805830d1bae3dcc6d28e5b040e23546bc817919792b266728de31a9627645704c47a06e3fec3a28a551d6e35cc27f847d16ea326c6e08ab3059234947704b6399ca293c7508fd51a96378c0ff85b7206e34bc6728fcf1ffa2954533814115d23b9400686af1326332468a8d251942310458684cd16c62fec6728ffd14ce2ba42d584570e8a29fc6eb8cc71902311c5648e2096c737047f88aff05aa29fc6e78bd11cca375c5b18bd11ffa295481b8dc1174a2fec6728fcf02822ba46988c471c422d945c38feb1bfa2b225b1cc81198e2d8c5e88a55206e37045d28ce51f9e05046988b65170e3fac6fe4b639c423f2c5e4876b1cab3dcc72d4e6595d234c4649833518f630ac7104dfd98f60c345028da31b4a3b4c5d48bcd013e37f2564cce51ffa29545b28eeb19ce275c4ea8a670e962b2455c807d17ce396c80888d51cc92b2670a8bfb14aa2d947758b67152d399643f8f4b044d404605386fd02562c6a623ca6719ca3f2c5e4876b1b56396a7f5c7cf1a4215646de4ee5a06e34bc7fb8d309ffb3ff47728ce51fa2304c45287e71fd6375a59acd731a0a05846714ee59ffa33947e88c131dca33947e88ffd165a37946568b35188e2cd46728fd1182640dc6979010988f14246598abb1902304c81b8ce515162a2455a8d2f188e39946eb813d15920e844d3830910c6332472a8c8f15fa2d8c68c4ee599ca2cb46f28ee50dde28247c24ee59e123b947cd89d70cfa38f466f896519ca2af452c90371f1638fc08889d713aa28241638ccd1a6e0bcc095887f1432335c1138b2b144a2d544e18d549f173f7c69783491d453e6e6eb8feb99ca2af452c90371a5e04f47514ac9970a15844f78d729ccb399404880611d123a1c4b28e270cfa38f44eb8a5914ce293c62c8ea1138a2f3c6728ac900c23a1c4b28a6719ca2ba45b48b651cb63fac7104ac995922f2c1fe88ed17c6396c51488d50ab613b460f8c150236322a564ca4f18b23a8481b8ae91a623bac3578d7315fa2e147108ac91b0e31ea623d0371a5e299c6988c471f3631ec5c28f8a962304f42b089a6a02340444e286ef1ad233945888bbf1ad21bbc81b8fcd14b2299c67285c1069229fc6728c5913b635a437789c5206e35745788a0d137a215462f8227170a14c46b9901b1bed3f367c58b8518be28347e64bbf977e3e2a808ca670dde33946988a4f1d423f3c623901118f52efe09e8dd6962340dc5c28c5f141a35727c5cab5206e29646b98cf5001a326c73a83fd1f15406e3578b271dd52cd681b8d2f19ca3f4460989c5165a37946568b350dde19f436f89651cca34e42848f091576397471380911826299c6728ae11a96378c0ff85b72036003462086af138a3ff4588811114ce33944e28ffd165a379465686af132631bc5df8069025229fc62782c7022218fc60a8bc91629313e5f18cd71f822c545e58c4e977f003474086af13ae38f45338ffd179e2cb46f28cad19ca375c69f8bbf19163d8c5f18fc1179601f45098f0e96232c445338b2d1bca32b4672902317c6335c7e08bcb00fa40cc64f4b119bae0e844d38dcf1566) (ReplayFast.packedGroup 6 0x5046b48a9f15363e046618a4f1826377c7508c59197616dc0ff8c811526378c6a58a9516160f6c2f98f43150629c46e98587042231045fd8c070b4a2a3c6a18c87187a0f0c5e488d520063a7a7c0cf8118be2d2c7548ec0997f30ec5c38cbf1fd20854164900918793db679a82cd18762e1c8168d73001a1abc6208bfb1eda2fac55989a71f822f4403e8c0d187931ae6338cc3149e304c6ef8ea118b23ff46408c6b1e6a0b3461d8b87205a35cc00686af18820e846618c81205e359c4d34c6b99862d946408bcf0f462a4c6358c09190e2a0c2d28c410742269a635ccc319022a4c1648c9b053231aa804d03717d53aa63188ea89d47330c5278c131bbe3a8462c8cbb0b6e07fc6f18a9516160f6c6408ffd1d463e8c4bf8c131bbe275c52689d5138e2b544e48cc3149e3a8462c8cbb0b6e07fc6f18d4b152a2c2c1ed8c81152640246618c59197616dc0ff8de31ffa27944f38a9516160f6c6b48c8119663d0c6608f811b2a317a804cc3b197e2f2410a8343187a402474f4ea39e6a0b3461d8b87205a35cc00686af18823a8c70a8bfb1f4625fc5b28ffd13ce27a44eb89d519863204659874b0f76339c52689f913ee27244e38eeb15aa32345798be7202204ac4dc81da9d473a8c2f98cc09e87330c6408a9316ca40342f98daf0592326c42c8d43180e0c347a14e8195d2293c7408cc3152a2c2c1ed8c6d1ffa3e8c4bf8ae9149e2a447d88a9116da27145048cc3190232cc3778bc118652db66618a9516160f6c6368c8119661d2c6b48ce717823ff45278c131bbe3a8462c89d513ae32ec2db8b9103fe378c6338129127a01a479a8cc1059a35dc8168b8715fa00343578993194231046cc902f15e62fac5f38ab3202237343b4868f106e3ab462f8fc114e201f47418b6d1986293c6098ddf1d42316465d85b703fe378c6a58c811966050454a8b0b07b63e8c4bf8a4d19ba3d545818ad5180a2d3c32f80a31d3d3ec67118e2118263a8462c876119763cd47d885b69d033f446098db11d02375c50489c51a7d36c67108ea11f9e316269fcffd0ec2279c5e0893d198e320465986ef18913a0650489c517823ff45968de50ec211d46198fd30dde25945c385091966389c6408cc7195a255c59a86af17f6299c7c78a8f1cb640dc7e08be29f6324f47d8502f9c2a2fec5b28a33191a326c775829915063732548ccc3190232cc3778bc11f4625fc5488cc31782320465986ef14f6316465d85b703fe378c5dd80d3152a2c2c1ed902f205a2bf400686af18823a045fd8b651a7e330c640902d15fa1abc5fd800d1882316465d85b703fe378c65981410dde2a5458583db1ad22f044e28a0918921e4438d8cc1012e3db45f58ab31b9a2f4476981df18bd34fe69f8ffd13d6275c4ea8cc3190240b457e86af17f632cc22f8a9516160f6c5e08db119862a5458583db0dd633045b28c81205a2bf466486af19661d2c0698bc11f4625fc52689c9138e403c7758ad50592189443f8c31193637d42258c1e9b632a3c61e903717d60b247e04d3f9e6a34fc04b8ea31eda2fac5598dcd17a236c2817ccc3190232cc54a8b0b07b635a45e08ffd1f4625fc5278a4d153e2a6c8178ea118b227544eb89e713ca32ec61d85b716a60b3423a8a0703fe3cd46f186eb19823e0462f8b4b1b2a2b544e38ce5195e289c628502f9bbe304c5e08f0c9523388c60989c5141230ca6d8cc0d187a01f46d84c0d91aa156c65e4ea39e6a2d9470a8bfb1986320465980d3152a2c2c1ed89c91dd632345f58ab300fa373461e8bd111aa156c65e4c8d94662d9c54b4ad3944e3b9a547ca8f1512039c10a8c609edb330c6408cb308be2a5458583db206e3db253dca4f1d42377c60989c5141230ca6cac87f1ea53e066618a9516160f6c6608d4b1ffa11d41668f3513ca279c4f589d713aa3204659874b19ce2e2c7c08b8b16ca330c54a8b0b07b633046408a93151e2a245198c9b053236546618c8119661d2c22f8fa312fe293481b89c715aa21fc58d826d1bf5365661e80e7042a3654630884f093a2fec6208e791cf636bc3728a5114f62a0c6d38dcd15a611742e24f8195e62fac5f382c9202208fc74f83431f0140de46a8a290886100a786ca09138a330c6408cb30dde30ca6caca8f151208546c78d9518c13e6e5c38a550f9e3e6c7868be91e4a00346508fea99cb27d40a08a0103e63afa7a6ca271e9932c65968a9f15363cee3188f3a96c732043a28cc69ffb3ff45b18cb119ca2af452b9037150e32347518ab50e5639d40b08c0d15220d348174cc58c423312658cce516c62af432a8ffc952300346728abd14ae40dc5468a891a0a2fa423e8ded1b822a446584b6399ca2d8c7cb856d1fbe3ff452a8bc11fe13e5e7fe8a5516c62f0481b8f9719ca3f547e78c589fab3ff45b18bc119ca293c7508fd51a96378c0ff85b71b0e33945e081eb1fbe3ff452a8ff09f2f32cc6408cc71ff63e5c6088c4693bb299c4ee8fb69f2f2f046728dd703d63f7c79f8f969b0f33946eb8fcf028208cc52a903715d234c45278a8b151234bc6498c7b182238846c38bc91b023b940068c851b2e2f447324c1195fa0cd46084f3fa06e3fec52a8afd001a349479f4b6396c6402c66d900b1ffa2cb46f28cad16c62aec62c8a4f15d23a84784850919ca337c8058b63206e2e1c5b28bcf1ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x3d147604f959d763a6e3648ebc9fa318c450c4db19c321aba7d6cb97185d344e5cb8d129a5334a46a58a6713b22b82596cffd165a3eb46d88c591fa23eb46d88c59165a299c58583db18da32ec2db81ff1d3a3ff441780eb18763cd47fd8e9a9fa33f4455e8fb51f2a304c44485bf198e3f4c7fd8f1e9f5b2cb47d68ffd1f4625fc52789d513ae34b46688d2d165a3ee47d1897f149e377c7118ea118fa31627dccfb91825334679a8761059a304c6ef8e231d42316461d8cc3149e304c6ef8ea118b232ec2db81ff1bc62cb45b28a59152a2c2c1ed8c6d190232cc0698fa312fe293455a8d2f19a22bf45e08349027a00343578cc118ce31047758f7d07fa23b464d8c3d053237345e88cbd15ae0dc456a4fad9fa2304c7fe8ae9149e27544eb89eb13ce27947e784750ec231647e98ea11c4234bc55e8fad198e32046598a590e961bbc5048abd19a22f041a4813d18923f7c6eb89c314f6089a7d6cb6514b21d747fd8d829a5b3ff46618a9516160f6c6368c81165a34b45748a4f1a523a740ff85b7197631647508ddf1c42304c50484750ec2341c79a8b871f5a35cc0068c851f863ff43b08f35198632047d68b871ae633246598a9516160f6c8068ffd13ca279c4f589d713aa1bbc1738e811892270c113500da01a33027e1cadf0f462a2c544893d0742365a806c6eb20192cb67fe8b2d1f8636c462c8fe11f8636c45968c5919863ff441780eb1876344479a4fe19fa23ed460988890b7e331c7e98ffb1d3534466408fad1d353f0e5968fc31fa2304c6888fc31fc22cb2688cffd15d2293c23a87611fa6331c7d28d4b1bc607fc2db8cbb18b23a847108b65170e34427a5c0131e95344652c8ffd08ea3f4c6978d73001a1abc6208eeb0b820ff46888c9a9fc31ed47f08fcf18b13f0e7fe8fc3200e3f0c7dc8b2ca00f1d8479a4c09979e1e8c5b28c089f733ee46618c8115263a6a7dcc7b51ffa11d47dc8fe09f872cb47fe8fa312fe293c6098ddf1c463a8462c89d513ae27ac4f38b651f862cb45b290069f873cd41668c3b170e330c5278c131bbe3a8462c8cbb0b6e07fc6f18a59152a2c2c1ed8c6d190232cc157874b1ffa3e8c4bf8a4d205a2ad46b9800d0d5e31047758fc30b820ff447689a71ba6326c5f58c3d17a61cf45148b5919823e742b68b1b199a1fdc1d0873b1996319c5928ad590fe2b52596cffd165a37946358db118b227746358db118b226f46618ffd0b7e30ec64088891e6a28244e28cbb0b6e07fc6f18a9516160f6c6368cb30dde2eac7a19001198632047d68a9516160f6c5458a8d174a1e44660900d0be6371c7ec8ff2a00331241318c67097e40024decc6b1b62330c62c8ffd105e30ec0758f3513ca279c4f589d713aa32ec2db81ff152a2c2c1ed8c6d190232cc5d589bd13b6330c6408cb3152a2c2c1ed8c59197616dc0ff89bd1ff6378c7d1897f149a3a946618a9516160f6c6408cb31f4625fc52689c9138e2b547f98ffe9d4b3a9456a8b891ae633247ff49db98ce12fc80049dd9fa232b47da8c13157622242df89c50dde331c7e989dd13b63fec6b48f9918be2e146b9800d194231045478dd71d1215846e788371d592a3e37789c504c63a9468482269d1328245e086eb18921e447ef4f4394122f043758f429fff403466081eb1d013fce7fd8cc91ffe3fca4decde318da3e8c4bf8a4d178224f43758c6719823a0456a89c71d493a063a58a7b90fe37ec1368b1a9b633ff45278ea11bbe154c6094c6b95d2293c6358db118d629ec6eb8fd1182628247408fd118263ff423a8fd31a5e2bf40068c851882279c4e289bd1ffa1d845458a890dde32cc1d08c811b2e1e8c66349bd989204047ef85f30742373a53dcc6b1fa2304c1318a09138a3a045968de515162a3453d8c59195a2aec3778c491a122e944de87911fbe17cc6e381730e2e33245fd8e89165a37946568abb1f6a3ff42758cc7151e299c4ed8e5b1dc6089a744cfd31a5e2bf253dcc6b1fa2304c13189c51d023ff45968de514f6299c5b2876108ea1bbc4b280611fa614246598e271d122e1c6978c811ae6331c00686af195a31045fd8f8f151e30647758e5b17922a0c46a89a717a232f2635ce811ffa2ba45278cc3152a32045858cb31ad20f6c377814118d627145048f6d18d63a0465f8c6b04c63c3265fcffd197e28246618a9516160f6c6408a931fca2e1c6b98cc9201a2a4c5c38d73001a32144e28cb30dde2a2c5448c330202330464b87a30742365a7f2ccc3152a2c2c1ed8c81152627146368cb30dde3ff46968a8b151211d468381ff1bc6319c3d183a11866365c08080bf198231947f24cbf8ec23cd27b6ce211d4231643b0847519763cd461d85b71ff607fc6f18c33020233048068cc91ae62e145be8c5f19ba2c0a7a1ccc11d471e446244c6b99862a5458583db18da3a047d1897f149e304c6ef8e231d42316465d85b703fe31ac6618a4f1826377c7508c59197616dc0ff8de319022a5458583db1d4610740f58f3519822a4c2f98f43150629c46e98c410b4a0c346434ea39986293c6098ddf1d42316465d85b703fe378c7fe8c811966034c54a8b0b07b63a8c7b68ea31986293c6098ddf1d42316465d85b703fe378c6408cb308be2a5458583db152632fc5038cc3149e304c6ef8ea118b232ec2db81ff1bc6275c4ea8c811966) (q (ReplayFast.packedGroup 6 0x3c4e53a8ca120523c4a77fc3ab1d363bfa4d8ca590eba2d947428edc9f5b3eb44d88c2e95df281476049bd94ce2764570502794ca298c7d689ac99f31d7467c8b69204d2bc64ec8a6715c134a650489c30222154c6db4fa99412270c7d44ddb93be376a56bcb93156e3a0a5b0c99317d13c4e53a8ca11cee2d847895029970a40a2777ceef1c692d666598c809bb732ac5308ddb16b22b5c60489d71aea27546998d2914b229d453389d915c22eac61082fd033e2bc44de8aef1e2a26f40cf8d2914b227646938bab140a064475f814110ea39746a88cb31c7222cc3d68c811b22312c7378d610ef634045978d111a2e3ce45e48f2b06461d74337901295df2c2457789e9105e312c5c28c6b1cde3da47ae8d6115da2604591876b13c2109c38e8e391c7639147158d0109ba2cc45e18e371026333a577c9bd033e0bf469489d914ce2b84577819f05fa296453a89d915c22eac5c28c6b1cde3da47ae8d6115da1dec4c08b230ed63444213871d1c7238ec7218e4515d638ac68084dd10fe290c5988bc31d92335c3d08c2c95df312c5038d911082250c09a87ad19662bac7438c811a4e2f346ec8d4116462f2457688ed15de23c41638f5d183a3362577cf2b06462bbc79286e495e32eac5788b4d1692312c7378d6095e3308469489d713b2299c57089d51aea34cc52489ad1ab22bc4584855314120bf47b086ef0466250c7b38d911646312c5768b851ed13d862a98a09033e29644ec8d271ec229645c88a7314ee2eac5c28f65156a38627b0cc4b1ec221047d18dd90eba2c9c6968eda9b5f28145a88f6a9d972d241b58ecaa0571d748155029a0523c4a578c5531412067c17e8a59172229cc53b8d2714ce35d45a88f6b028239746a88e8f19661b7c45987ad19023fb45788f671a8236444ff8bc1167a2c9c5918bc918962bb44768daf015612b40c38e0b1bfe24047024daf9e5636bc53d8f73080e37ba6edca6116b22b5c6048dda9d633ac4814c3031d5940ae57f8d0b2056266a666cb7b1db933465e4876b1ee62bb2635c4d118d5376e78a89ab149226b453389d915c2349c5d58d751a5230846ed8c2114b22e445908a7314ee2eac5338ba71412270c08885531fc236dc62580611d0e34446b0825d16fa33445a88b091eca386455b8e1f1e7a18646664cd196fa29e453a8dc517522d3c675836d19f1376e6ac89bd1bb63ce44178c4b1cde35846688b21205133467ae8b2114ea334452c8b21140a3d1467083230eba345c5e4900099a32c245c28f6915da1dac68b82330bba32cc6408f2b06461c741b88b8519a227fc71b8b5b19522f447568c0f156a33ea6edcd2914b22e4459089d91a4e29cc53b8a6715c2376c52c8b2114ea13447338b2114ea2eac7378d6118d63c9c7a74e6798962d4c5038d91108204d418f84cb1d1e3c046108b21165226ac6b08ef31c6a401c584866716fe342a6edcf5d1bb630845908b2913b229d45d58e6f1ac214ac6888f27084e22cc2ee871d1cce2c245c28d4f166238dc35a8e2f13fe32a45e88ead181e2ad432a8cfa9a9f38e43bd8d011a9e1c6c5758e371482381c5aa8b57167d376e6258d911bb6250c5e488f10ed632cc5768c8116d223b479583231ee636bc53d82d71bdd3da652c8b9114e629dc5b488ed1ed236bc53d8d051bdd40063379012a05329644ec8d271e5229d42688c6b1e9e3cc466e8f2b02823974656875d1166345c5e49029202526f65d58b4d1692312c7378d6099f70d0467d49dd94ea342a635cb850cce342a737ca7914ea09745be8fbd132639bc6cc8c05169e028c76c4ccd99d60db475c4b5993ae35d45248f7d1f5a26b2803cec1143e38da5dec6cb041e141c5de4d11969214ac6e24fe1822221047814f2594b22da44768eea9e4f2d4466e852b1cba22cc6e24f01905e14ac6ec4ddb969a36446ed8d169bb32d346ec8ebaa01b05047604ad79f862b5c6ba8a491812275c80689ad1e0232ac5338d291cb2312c5c78a0714b227647938f25066a1f3c7ae8f4f169621047e88ebb1d7a0b345ed8f4506461d7463f4f25972229dc5398b6514f63c944f6500d9956275c6ba8a491efa3eb44d649af940a2a8454e8b4b1e763b027e8cb4b140e04d418f8e8f1fa23b02780cd59135626bc7804f258d723c946758e510cfe3cf27e1ccab1e5b3cb478a8f2f1c413cb67968afa95af299c6948ad71cb232ac4eb8d7514923df47d689ac9cb329cc53b8b87150e2d9452c8f691a0a29ec6f78daf1e82396253dca5907fa2adc56aca851dbd3da652c8a7314ee2a1c00686af1d063d047754b81964a3342604cddf19563cba56bcad71956312c5048d291ec227647ae8a6717b6275c6ba8a49135a3eb47be8c0914b22e445398a7514ee27646938a0908ea3e8c4a18f1f1ac22e044208ebb16963d3c4a78af90d860de46228e1919d62adc6f7867f1e792c4655a8b10981329643ae887718112b5e5338d2913b22b8465589d91a4e35d44eb8a49135a3eb46258a091ec23df456b8b6514b21d7476d8b9114e629dc55a8e8295af2f6c7d186ef08ea2b5c52c8b9114e629dc7b48ab51c32161a56bca091f093da65e082e71ed233627becbef1e5b3cb469a4fb9929e3c4a668c3711c5d34b66508d629f473ca46598c811e562b6c6564f1f968a3bfa609cda5060e369a7a2caa1153a3cac6408cb30282) (ReplayFast.packedGroup 6 0x3f2e62089a6997338f465c8f5d1bfe26f46ed8a6715c2352c6f18fc31f9627544eb8d2d02823f1c6d786e09a5b27544eb8a551a4e3ca42848d2d19593f2e7e58c4a9c7b3d3c5338fa1195534b65a889df1a5a1b846d7819105fa067c43a813b1cba39a471e8e451c4e38b4459887f191628645138631034a3ba459e8b5716b6345c6e28be315da0284288807d0b8e3b3c74d8f0e997332e46f18d4b14ce2b8265ccd27137a376c6558fc31e9e32e44de8cab1e4e050466e8e6f1ac13c9e6ff89bd19562d645a88a551cde35843bd8cdd0a56231443a8e5d1c7222cc5718d0117ae2cbc7938db301d62f2479580cd17122e445398a770cde28fc6b98f411b6132e66258f4f1f97282c5a889d513ae364409a831f09963a3c7608daf14321b8451089c71f952d165a28cb89bff27646ff4c098eda338a523c9d513ae1b826ffcdff137a291c4d68a4b1bb6299c5708d4b1bc632ac60489d713aa3dd437089c51fc21bbc79789b116ca1bbc4e28a6715c2349c53a8a090afa3a8c6848db719b22f0445282631eba329464085f3205a2bf40068c410742373a652cf2b194a299c72c4ca5994a3d3c4f287a3170e2d940a08b9114f229cc54e8cdd03223d4c6b08ed317723ef45e8800d0d5e39f46428e1b1b2e2e7c5ca49b19362312a797cfe112861bbc6ed89bd148e26b45258a6715c2352c6f18c091eea27147e18f2f18962d344f849b1941e11d44d84ca58f462eac4a78ca49fc3376c4de8a47135a292c5338ae11a96378c6048f75138a37fc65589d713aa1b841008fe11cbe2e1c6938f2916b232b44e28b9114e629dc5048c19170e2d941008d271e522d6465689c513ae2e445338a7914e629d454e867d0dbe259472e8e271cb23ccc53c8a7319ba358412e8fbd0d5e264c70d8d9917363cf46714f339e9e3ccc28489c514ce2b847098b8716ca28cc7ac4e1399c62f8c6678407001a1abc6648ca11cfa384c5fd84cd1f723d745cc8263206e2bb4073821518c2297c6d34f339e5622947998a7914ea2ea40058d6104ba366a799c7611c7a3ccc65a8cd7199e3d8c0068c8b1942401c7dc809f13e63d7260ccc331a562f041318f2b1eba1e8c60c4e5f9896283c23a8db70dbe397c23a8a0f16ca349c7948cad0a1229e45398e671f1a3d8478f8f4f1f462d046b08f591ac628cc1bc8ce319d619fc79e4fe1937a291c4d68a4b14ce2b846a58de318123dd46ed89c51f863cbc7f08c4a9e67184c7994a5f840e297a797cddb1bfe26f46938a6715c2352c6f18cab13ae275479786e11e0e2714504857d1eca1bbc2a98db69ecb2a1c53c8a7316b2154c0cf8fed0dbe018472e8e871b5e35047a78f13170a00347b28fbb1e5603c48008aec936308046db500196d22e7c6f54fbb94ce3eea6ffcdff1bc6352c5338ae09bff26f46ff8a47135a292c80089bd19563f0c4d88a6715c2376c5c88b651aba28245708a751d622e1c5b28b9114122b844e38a7914e6291c53a8e070dde05047a58ea31c8630cc66e8aed19b23d745e08d611f7a097400686af1326310473f8c731c362c346cc8eab174233a46028e1f159a2b3c5638dc90816373a703cb8716ca2e4450489c71a4e3ca45398a7716b232b47038e43186634ac7ae8bc11e561e8c60c4eb19e9e3ac43778f4b15da2a347218f5c9d632d9450489c71a4e29d45ac8eb11a4e3ca46568509170e2d945c889c714f229cc53a867d12ca01847b38aed151a3d742988e2f167a2cd400686af1942386c7568ba117a22f8c5148efd14313ac67218d2b1eba3cac4a787a3194935766258a0914f229cc53a84751f52307442089651e9e35747b38b8b1eba2bb47588b3f0d8527c6507847513e12a365c38fb9129e32843f08ce8967f2e7c70d4c1998322cd4538800d1e823a0a703cf29195a29e453989651ece2cd457686af173e386a4d8ca67137a32ac6ed8e59189630747a78b8b1412349c23a8fa910821bbc36f8d5d1cbe3d74761894f13623e8a6ffcdff1bc6352c5338ae09bff26f452389ad149640045908ddb1bfe34a2800cc091ee93bfe5a28efe985330a457d4acb88862b2a6aec531138e357436f89651cbe40047174dff938e19f44b28dff1c5d29063da89a69a932f446a44c29985234d2616cb211bed26f64de8d4b1bc629246ba89ad185a3eb258dc23f163535764e38d5c9a9f281c78f4e67940a2d2c67dc8411d7532a661b8c529abb098c6ae5001966e3aea812ca09020240926fccfad135938167028cdc9a5b14c459089c7140a34b46fc4ce19f5a26b2764cb21138e3b22777c31f1d1e33747774d199a32319a803c0a7058e2baa777cb21165226ac18f84cb1d1e401c7774e059c5e04ea6ffc38d1431382e1a8855d19ad35164528d449a5b28646abc531138e289c6ab4f67938e004c5928e2e9d4728240808ea293631e8c4d84fa988ea3ea27b0ca09108211d475d4c1d9696282442084751d7633dc7d44c2d99563df2764c531163d290e6558f7c9c8727141318c32999f2e1c68249f19b6e27c475d4e37842a3dca7b4c47518b931ae6358dd2985f2d1c6174f3b83223cec7694ad597222d9452c8ad4a0632d948184c6b99e63ae2617c8c51a91334e55a844d19a5376e6ed8de3137a352a4f7c9ef1d713a6e5c88a7314ee2adc53d8e8316f23b824f0c76b13c1366e7de8d9b169d3eee6b98d051f75))) (q (q (ReplayFast.packedGroup 6 0x345e88d251882405a7e5ca031f953fee6988fcf18f53f165748a4f1f8a3a847108ffd14aa03ac4178cc71fa63fcc7fd830916fa2ba47108ffd105e3f4c52a8ff306123fec6928e771b822d7c16a83a11b9d2df60068eb70ed213fc6e98c9a9f8b3f3c62c4f4d932e3d32511ce9918a92ca62758ec494832ad45204eb984ba3ae2510ca2114462ca2719cb9d15623b424dbc77f0bc2347a594ca0516512cce5908df696532ca40a08ec11da62ce459981f31dce26dc5004b31871a2c9425e8b5b19953abe5c58eae955335bc5548b769c0b1ad40a08a050c623b0459c8b371cff3b9c4ff8df69ceb06945694fdb82ae3f6a6edcb890cde35ca6e9cab31ba5344e5ef8d12937b2fbc5728c531a6933f664e8c810b853eb65248d75135a3eb46558f7c952b2a545e081eb1fe229fa641cb851dd61abc6824c559a4e33545788a9b18a937966938de515e2320c66a4f1b92fe1df462c8f1b1ad233f2693c9d91a4d2e5e6408cb7949e32dc5784df9949235d46fc4ba398da2e8c6368b9718da26f46f18ddb18a62b944eb8f24972f31c42db8ea71c422f7c5cb8c6d18e216dc73a4ba3974631b473f8bef1c0a31b45988bef18da2bc45218d3518e2378c6338c530b6e26aa598cf7d13ae2cc443a813b1cba1b7c4598c710b6e299453189ad1956319c4ea8a051c663a9c17e8191033e39146ef8d590aa63e142888fc4966327546d78d7d17b938165728c531a692e8e63885b71d4e38845ef8b971e0d38e67c287e718cd26ae5908b5114b226ac0a08875027639745ac8e391166170c68b8bc90ed623c461e8e9716d223b476e8eeb194e1abc5d18fbd18a230dc31886b50a5623146808e05166227fc77849ab94b22c845a88a0513ea3b0466e89ab0c6230e461b8d1716fa1dac4788c3d19f233b273fcbdf204d39d665d8c591d423c1a572cc2118e2341a792cf2516a231b457889d513a6299c5ae814110ea39745ac8e39116631c42db8ef7001a3ef461b852b118a34045978ae51a2d2d766d78cdd00c635f46998b5d1bbe00347508fbd16063162792cb5115e22c8479281411cba2d6445989d31a2e299c5724f2599ba31b463885b7186e3ef477b800c95cb29645328bc90b862b9461e8b69057623b47928edf1db63b743578e751cfe329c5de8da9156e2dd46828abe95cb29645e480f11d2e21dc3ae866f202526ae4d58233084e177438e8b5915ca287c5108ef3163e27f471a4d018ef634026edcd3517de275c81349bd9956275c7be902699db33b474b8dff953232ba578c9d915e12fd61038ed69b9721646e54c5b97b6316c6434af195e232ac6f18d4b14ce2b827cfca291f3d2bc65788d4b1bc62fd46938dff137a29e45398a7514ee376c5c88b6514aa3e847ae8f1715aa312c6bf8e3d1286050450389d514aa275c5a58f571ebe2f6c0c8809f0dc23aec7a582cd15da3d143a28e369c7b38f45c58d210f9e2b1468d4d7f95e2352c6f189bd15aa312c6ff8f171f423d745fa8a5516ca2e446938a7914e629d453b8ddb184235fc4208f2916b232b42848a0714aa2d9453c8a7316963f444d78ebd10ea04ec5ed8fa315b61d141868f7315da235450c863114f62e3c7ac4d7f9c7a35fc5c58d210f9e2b163618ca11c2a3bac70c8e1b0fc22b146c783ed0c4a2a5a53dca29146e3bc256acdff137a2fd452a8b651722349c5398a771f3638f456a814119ba35847de800d0d5e3a0c7a08eea95ab3ca46568b8716ca2cd45c88a7314ee00343578e831e823baa78bcfa11eba26f45fa8dff15e2352c6f18a671a4e29d46ed8e5918963c5c71e8b8f14162d2c52a8b651722299c5398a7715aa05047608bd1156a195453d8e19189a39442c3876d134d2b567948cad0a1229545b28b9114f229cc53b8b4b14162ad453d8ad51bd22f8c5e5875d11da2dec5148f451f462bb45a18c35083a0b342ad8cc49f432fd46ff8b8f066a29545b2845715fe005c58686431b1d3b2e5978b211d96291a5faca6117ea3f0c5338fa097eb2fd46ff8cb9137a376c5338ae11a96378c6558ae314ce2b8452a8d2714ea2e148148f5d13c22d247378d6093c327544eb8fc70dc20bf40cf82330cae27845508a9d1cde35843bd8ecb13022cc45978dfb1a2e22e434b8e9915a63152571cc4b128636424f0c9e1169239bc6b049e1833e32045c88a7914e627845768b691cde35843bd8ecb13022cbc5718d1717ae2f247bb8b9f1eb52fd66ff8cb9137a349c6ed8b5914ce2b846a58de31956275c4ea8bf514ce2b8452a8a7520523d746938b5913aa39bc6b08e870a561dec5a489d71e562cbc59086e105fa3b2c4c086631d2a21fc2d58cd89e57349c78a87451e563ce46e28427200e16ac66c4e878a562d2452a8b8513ae3c5474388f119a23caa743ce870a561dec53a84271166177471c8ec90dc20bf4765898116623a5443f8cd91432025451381a51df637045e88017181e3ab2743cd411a2e3ce45938b231e562bb40738eeb0d5e255c6b94bf598962fd47ae882f14aa2e4453c8a73140e3644420831f0f5a3b2474386e1033e3f146ec876b11e22c9c5768f2b171a2e7c0738ccc97eb199c4ea89d714aa281c6c88841026a38e422b8bf5165e2c843708ecb13b940ae52a902a97eb295478089dd9ac22dfc4ee4cd18cde3342814cb850cce40a45fa8c0f08fa2d8265cca611971) (ReplayFast.packedGroup 6 0x374e0b08081157d2dc66328a87133634bc6b98eb716e213fc55f8a551566374c0bb8e189f67295457f4a199f4a31ea6fecd3118f63cec61d4fc59fc63f1419a8b3b07b631b46988a4f1bfa31ec6b48ffb1d42330c5ac8cbb01a616dc0ff8de318ce352c50c8b8f1e7630ec57e86af13260db45fd8c6f203e2d9c61e8fb3083a23547a59015183e349c5e884dd1d3e015c68f8b77108e2b827d9cb3b07b631b47d98e9c943337f47fd8f351f8a3f8c5c7830d1432330c6408bd11755286659d83db1a6231ec7fd8cc3197616dc0ff8de31f8a3f8c79a8a19187a2d6454f8a9b18fa3d346578c5095c32e6c7285015883a303279dc2cd1ff928661868b6717f61b940738c869757339c7688beb14562f9c7e482991b9d3f264318c4118de16947e48d1e9da32e6c5598ed09ef3279c4f28dfa9bfb3f8c7e2833516760f6c6368a9f153637f46618f7918ce07fc5b98f3517560c3450c8b3b07b631b463381ff15d2293c7be8b5902823cec50e8d0716a62d2c5058f5f0322349c8188adf138e339250cccaf18a12eae5748a4f1efa2d640a08bab174e3ff47d28d071e8e3cec50c820c96e7330c59d83db18da3de463381ff15d2293c7be8a9f15362dcc6838f3b195e314279dcafd001a31046928b591e762f4480a4f3b828228147608ed316722cdc0c88d271cff288473f4ea9953e2a6c7544f7999862d640a08a9f153628146578c510c62381476981911a4f275c4ea82269bfb3f1419a8dd71fc62eac5d38ffd1bfa0cd46eb8cb31a4e28147bc4d279a4e32cc0a083351bae2a7c54d89d513ae3cec5338b0115c2352c6f181ff0b6e32ec4e98a551ffa27ac4f289e713ae2754659874b02820cd46eb8b0714163d7c81a8fef157a3fc41368191152a29fc58d82271af23d2c1a18e54960f299c5b28a5508be2eac5d38ffd1fa61f4c5c38afd10be00343578d151a4a31cc7758abd1b822f2c5838a9505aa11f453f8e8118d63a3450189c718153cee5028f3b1d32089c7028c549bfb32045028dfd13ae27547c48d53176a324454f8a9b041a12dc72e8b0b1432355c1134c919e8e2f3c6488fc51fc62bf4357800d1882349470a8bfb1fc63f1452a8b651b822b247754f4793a61f4a6a9cdd719623f4c5a58ec11aa21eb46a98ffd1e8e32b456d8fef198d3d1e4f48ebc9aa739a41ea813b1fa63e2465689d513ae3c247e58dd71aa62b6c663830d14aa3dcc7f88e5b1fbe3d1c46a8f671382309a6a9cb531aa5340e5338d0319f92a9e5338cfc96173cec6934c6998d2349a64eca67177632742e18b0b15ee280c6408cb319ce2a9c56c8caf176e06945528a2b16ae2f9c7738bd10c6215bc498876d1be62cac4e58c950eda24c42b78b0b15ee2e346f886c3188a303c7b78309000e264c6298dcf1842393c4da8c750dd6392a64acc9518ea26d478c8b8918762bd278ccaf7161230845e28f18965737cc64e85c319022a9c56c8a03196606945528b571dce339c5158be70eda32bc498856f0c622f445aa8bb716562c2c57b8c9518ea18fc704855d139e2e346f886c3188a303c7b780071326314c7278c20939f2bdc5848c21178a3c645a08b891c0230ec4e78af49cb7299c72d4ed594ce192c63a8ed51d2d37965338ad89ab7356c6934f099e12379278dcf1b1c4535a66b48c5e957f299c55f4ded94ce37b26f7ca671bdd39465338e509c3f299c70f501794ce3272656ccad1bc93f2e5338ae09677299c5854dfd940a320465881411d822ce454f8e9918aa39d47d98abc9ef327544eb81411ef23e247fe8dfd17a205c40c882271dea271c59d82cd1fa62bf46728fcb001937f60a08ec1166e3bd40c882269ef33d7c7698fd317a22bf40068d25188240527c4cfb3157940566e789a715060b546e04ef5938e3bd27d2cb4b14163b02605c53108053b6e0c88a190c623b4a5b9c2cd1ff93b1e7638ff781d63ff27e2cd6914ce3f146618c811a623fdc63d8ae9149e317c7508e2117fa30ec8168b73001a1abc6928c411cee2d7c76d8cc3190240b414c83a11b9d3b6e70f8dd305aa29546e04b73998632045fe8c3b205a35cc75b8b7309fe1da476d8c9b1882374a76dca671ffa13fc6f68a551db603ac1648f349fef3f146618c811fee302c8168fa51f8a330c6408ff7181640b46928c411cee2d7c1d090149f4b00345c48d729817299c50289f515d2293c6618b5902822c2c1ed8c6d153e2a6c6058a67140a2ba45278cc31efa2d640a08c8116160f6c6368a9f15362d447d28ec11e6a32bc5e88a9318a218c45fe8d0703fe319c25f8f89089202fc5ff8c652029302e7108ea118b232ec61d85b716a62d2c7af81ff1d8206446578e9d18a2287c50e8c0b19c92ff64178ffc981726ec4e38227200b272c4e78e009fef3f147fb8fc5198632048168d151ae63adc5b984ff20093fde7fb8fa51e6a330c6408a931fdd3fde5338cc3156a2ba45278b5902822c2c1ed8c6d153e2a6c7108ea118b232ec61d85b71696282c0ff8ec117a232bc6288631143a319c7fb8a671986293c5748e211d42316465d85b703fe378c52b8c8116160f6c5458a890b0e218c6058c8f17fa365c5e584bf0b1e3cd461e8f791bfa3e727fbcfe3134d3e960758ffc9f8b2ba45278ffb1f8a2d647d281411a96378c0ff85b7197631647508e2119763ff46988a55105e3f4c6978ff71856)) (q (ReplayFast.packedGroup 6 0x2fac6404c998a123c2464c4cd599aa2bc657889f993f22a247d387cf171635ac5448fa70f9e31a44fd8b6515f21b0c6228c0f17f638547758309002e077c7f18b671b7a2a5c16a8ab31b992be64fd8b9115123e9c3e78b6b15f23abc7f585d9133638640ad8f709ad71d146b58ae111e6224455f4fa795123e9c5968d3118b22a7c6568ffd1576034c3018c3b170a324c7fc9019001a1abc4c9836d194231046398e1518de2c5c7a48cbb0b6e07fc6f18d4b14c2077c7cd8ead160620dc1cc8dcd156639447268c6916f22e7c54b8a4c9c9b2ddc6918bc9108e393455e841d13ae2cec7598e9f19e2209c11f8bd7183e2f1c29889cd0a82089a698cfa7165a2af45448d3118a62ba45278ea113b23b1c7108f35198e320c7e58b59170a324c7fc8d4b1bae00346f18fc7194231cc0ff8d270b6e2c5c7ef891b10fe2eb40ef8a88975b3e6c7568c37175a37ea596cb2d153e3ff46978c3a965b31647638cc7190640b46404ffd859a3ff27d3cfa70e8a2cb45448def188a2ffc5c68ead0ab227ec6e04dfb86d637ea7cdca8914d32dfc5344def8612269c6e78ab3053237ba596c1df15113d2659d83db19823d2255eca8918d22cec1ed8c6d15d2293c55e8e9d03fe16dc7be8cbb18b2298459689fb1f363cd43a28fa719862ff46838ff31ff20c240068d251b820b540ef8dce998731a455e8cc316760f6c6368e9d03fe2ba45278f7d19022a245c587cf1ad62dc45498d071e763cd280ccb3b07b631b4633901898d329846344c83953e3cd46414c6998d2326c52b8a891a2a2e2c3e789ed1a161ae400b8e49161a09945b28b0f1e22359268acffd1a2a2ff462c8fd31f4e3fba7e9c2cd153d345668a8c3b1fa631646618ec7201a320268aca89193634546978ff893a3110c4e84c698caa326a54fca9f18d23cd47da4c9b94c22cb2641cc5917fa3f4a526ca89170a27ec5c88b6b149a3b7c76e8c831806326c7fc8be9158209746c64f9b94c22cb45748a4f1efa2a242db8cbb18b23b1c79d8f9b1a0d3b1e5748a4f1d8d2e9e4a78eae93f7298452a8b2ca01b3cd45498fee961f29545448b8b0f9e2c3c78e4a89951227e65308b2c95132a2422b89f9201a27ec5d38ffb19862d640a08b3b07b631b46988a9f15362b7c74e81ff195e16dc6288cbb143a31ec7028d4693f32a7c54d8ffb201a289c6578c50a01b3fec5448cc30e8a3cd45d38c8116b2117c5e08b3b07b631b46988ae9149e40344fc8a0518f635a46fe8cbb1d423fdc81685b71c4207fc57e8de31d3a319c3578bfb1ada2d9c61e500d9ff62a7c54d900d174e3fec6618b5902822cec1ed8c6d1a62396c7fd8a8919861d1479a85ab174e32046738ae9149e3df45ac845f0f762a2c5e08b3b07b631b47fe8d3113ee3fec54487451e6a16ac5d38cc316b20abc3a5845f17822cec1ed8d3115d2293c0d28f4d1d52287c63d8d691bfa32ec7508ff717120d046c285b71c4235cc65381ff16ce1abc6f18e15198230f480f84bd1662332c2018d27164e272443f8eeb20222a5c5198be49e9b06947fd8cc316b205046988f4d15a62ce46588ffb15121d1479a8cc316b22cec1ed8ae9149e30f46af81411d81357e6b48dfd1d423fdc5c48d851abe3882658cde303fe16dc65d8ec118f527de6338c9703fe33042db8d07197640b462c8c7b1d423fdc7108b8715fa36143578ca71c2a2d9c61e84bd132e100c4fb89c9138e2d944f389e91a4e3bac0c88a9703b62ae40958be69cb72b7c74e81ff0b6e32ec63d8e051d52351a806ccaf18a135b625e8d6c9a8f351c6934ba78caa2a227fdca8b15123fec7e98bc115d2293c32a84570b562af46eb8fdf140a2e9c8068a9f1672396c62c8fb5195a32c455d8e751445396e5a88b47166e2d0459c8d3118a62ba45278ea113b238847e58d4b1bc607fc2db8c3917d21abc5fd8e5b1ffa2cdc5ac8ef51a4e064443f8f789cb732c45b38e5b11aa156c80a84bd1d0940368068c591d423fdc7108b87181a2d646408141205a3afc6b981910d5e349c5fd8f4b16ce396a606cb87196232b476081411cd22cd41ea86af181a2fec5b38e5a974f195450284571bae2af43a28ba71ffa2d8c6ad8cb3166e2d440a08ef51e8e349c76d820c9d0b332c715834495172a246988f3b151631ec5a58a0b1d0a1d1422b8d5b1bad3a163a28f3495173cec54587451e692a265448e851f9e29545448e851ff6282c5a58fc51f66190c5fb4fb39bae3cec7d98d5a9f9f2ff47e78c5897fb2ba45278ea117fa3882806cdd71f6a32b4658900d1575356e54f8a9b198e2d640a08ec10c6232bc6ad4a8b93b23f2c6a58de303fe16dc65d4e85998632047c98a891d0a3f146618c81151628ac5f58ab316b205045708c65134e2f447d24a8b998632046738b5902822f9c5458bd11f4926fe4df89bb14012a2e570829918ca373a742ca89176a3f145748a4f1ad237f47508bfd1e6a38847d9cb8f061a3ecc742801695133f146988a891f8a2ba45278a8b1f8a2dc2545cfd31aee3df468381ff1fc6295457f8017191e2a2c5028a5515fe005c5868a4f198632ec62c8ea116b205046988c5315d230bc6158c371c422e0c78e830d0c862dcc79a4a8998f62dc461d4f9399ce1db43858f9295172cec1ed8c6d15162a245e88ea91a312dc65708c0316e236fc23e8dd31d6d2b860e48a5515fd) (ReplayFast.packedGroup 6 0x3a844eb8f251c412e1e57889f919662e5c70583db18da31c42db8cbb16d637447d69027137a316c6298a6514c639cc00b8ef7001a1f842f18c591f7e3a7452c8de313aa3a846ef89d718ce2e1c4fc8cb3172e29945318d7b0c723bdc0068e7314b232b46678b5e970f2e1c5d18e211e0a36f44d58fbd16ba33045d28d7d186e21d443f8981033e39125c3ca61170e2d947de8f20999f2d946678edd07fa338a5b5c9f91c160f6c6368cb3172e3eb481389bd14ca298c77b800d1bce3efc74e8a59172232b45b58b8517d234142868ce3156e2a126eec9f91bb9316e6598b971a6a2fbc8134e4193f232cc5cb8a6314ca395a7b5ca071f0e3daa56fccd51f0b15bc6714b01859a3e327dfc9f919662e5c5248d75148633827d6ce8f13f22bc470583db18da32cc5cb8fad1d3a409c5f78d3514ca298c70b86c318e216dc65d8c591ce626b45038ea11bbe2f7c7df8b0117821ed432a8e971eea1d847b08cf71f092c064318cb319a633526eeca6514c6395a604c70b18113e967c38fa49bff37fc5788b011bb92a665788cb315322f7c6284e0b99663c245534dd198f634d45f790269e0f3a847834d519c42409a643c9f90592321c77b85a497db27e46384a4b94963dd45f64dc1995e2c0480b4df993f232ac7be8df8946b28d46718cac94333e1c3e78a189f0f2bc44fc814119662e5c7c38cad1b8235443d68f09154e0f6c6368c710b6e32ec6c889f31ba23a3c5ef88751c163a5c5ed8a3519c62e6c56f8af1028232cc6568dc1146a338c6e88ab317be21d47848e0b1d2e2f6c5cd853705923bb256fcb77061a34326e8caf1140e370407e8d510f5a3b0c69e8b4d168205046598cad146a338c5ef82cd1d2e0b247bf4f8393f23bda7bfc9f9049e2e6c6598f09154e0f6c6368c710b6e32ec5cb8e8f1a1a3f041868f7e9edf27e45f78d3518a630dc0818d1f1dee1b026e0c9f915e205046598f09154e0f6c6368c710b6e32ec5cb8f871b8227cc6568cb517be1db47478f6f059a11d474b8d0d061a0a6466a856f1a3e1b046508c411be2373c63d87451f053dbe4fc8af1028232cc5ef88751e1235443d68f8d1c163a5c50388411d7632b465a8b971b822a9c1ed8c6d18e216dc65d8f67061a33544fc8e8f0eda32cc7848aa707b631b463885b7172e15bc68f86c10a6e32847df8f6e9f0734d45f78d129a1b31647508e21204d3d9e62c8ea11e0d3a3e659842b19a932a66548d3493e72e3c5c68afb18f634d26e0cd510f5a364264cc42b1ad53e1e8138af1028232cc5a58a0b17be32b47c389f9028232cc7848aa707b631b463885b71976316464c4f879d2e0b347c34bdd849e2e6c5c7830d15512a666598a9919a932664fc814119662e5c7be8c9913ae35443d68ea11956298c4ea8bdd1cce27e4532814119662e5c5318e73002e3bdc3f089ad1bc627546ef8f09154e0f6c6368875105e279c4f284751e0e35645c7830d14aa3c743a283351b82319c04a819113e6330264ccaf113f232640a08cb3172e35440308f09195a32d47478aa717be0f6c6368f671d2e34347c1830d19aa24c42b7842b1a3e37443608c671882290c56f8dce9bbb2f7c6ee8cd495bf31b464b86eb0f6a1d146608e4115bd374649e8dd09ecf2d2c50582cd1f0d34364fc814119662e5c7848aa707b631b463885b7197631647508d510f5a3644710902699332bc45a58a0b1aa21eb40a08f091966142443a8a2b01fa34f47478c991a1a382c1ed8cad17c62f7c74b8f6715e205042848d510f5a32cc5158cad10ea3c245a58d3d17c633542158e0b17be3a5c5cd8c9907b62f6c7478b8f18b60c345bb8c431c75316e3da8471061a316a7b3c9f9028232cc5cb8c6d027630a46558de318ce12fc49e8c5b105611c461e8f671d3934366a887ad1a1938ee4fc8ab318da05046598b971aa201844d38c17127a1d1456f8c67192e290c6608e419d46344a747cb4b14163a3c0298d5100c21eb443a8e411c7605047848e6902763ea46c88d1d1082399c75e82cd13ca3eac5178be11c0618c46ab8cbd170227fc7788b5b16ae2c7463c8db897033a3c02988751c8238ec0a08f0902762e048108b1d1b72289463cc78d18f228ec66b4be19cd21ad47014cbd9cd20f546a887b9197a2f842528dba945f3c24014817f19ad3e466818a2d945a28bc7c84de595e22a646288de516022f7a809c44d1c3e2acc0b08dcc9fbb27647ee49df93be404a63fcbcf18fd2b2e5168aca96a328145a88eee9d3729641fe8e9aa0632f3c8184f51941e15747a84eff940e3bfa6becd7d1a652f0e50a8bc2963b285458e4cd599aa320474c4bdf9902170a7dfccbb1f7d33965028ce49f930b5c7e44ed18e163b427b9cbcf1ee540ae191902a9d971dec7654f0183ce3c02810c6b5204134ae5048d2a9d4727147515025938a409279ecb831e79305e3758c16968b281c5a24c2d938630b27e0c70b1f813c1e4ea8f069ebf282c7af502797be409a6e8c9f90c861db46e88ab10532373c2c388631c3a31bc5664dd193f22e3c321876d1ad637447198cfe959b15bc68f4dd18eda08440d68dd1159a347a6b5c76d126215bc6e88c431a3d3e9e3188e7494bb3f246e74f31960a16dc65d8bed149628145048c7b1eea37846ef4cb7996e3cc46b04e519736394252dca5b14ba2d3a6ffd0171bfe3792544d0170b86)))) (q (q (q (ReplayFast.packedGroup 6 0x29c470c86af1d6d36b66208ee0958f2ddc5638dac9847308c7358fdd195a3a5c56d8dbd1f5a3c245188e97059a21040488fdd18123a3c6568adb146a36843098ab31792367c5e08e0f13ae36f47128e971f5a15b46458bc1146a2e6c7ee8c091d1e389c7c38bd31b9e2a642c38863144e3f046378b771356271c1c683fd0e0d383e7078bd71a3e1b0462089a6946328c47068b571531308e6568e9715b62c027eecc091d1e32b474b8adb1b7a3eb47848509179618fc3eb8be314622acc7e080fd0c262c041668fdd0b0e14dc09a8bc91a3e2f5c6118bd31b993a5e6598bdf1d2e382c1ed8c6d18e216dc65d8b971f5a27445ed8f691d1e32cc5cb8f031f0a3e0c3604f0399662e5c70583db18da31c42db8cbb10823eb44e281111e0631647508d509ed33da45758dd1192e34346c88ec9063d37465758cad1ed23a3c5ed85091ba23eb45758cb3195a3da47478bdb172e382c1ed8c6d18e216dc65d8c591d4228cc5148a3919c62bec51e8e211a261d147e482991b9d2bee7b48dbd1966382c1ed8c6d18e216dc65d8b9715f632cc5cb8b8d1ede2e347d689c71d1e389c70583db18da378c7148f7f16ba319c5e087b518153dbe5218f6f1a252bee63d8d3517de2bec6898d911ede2e0c5904dd197c62acc5cd8dd1140e2ed46598b97175e28f46bd893d190d37466e88f251b222e0c5c68b209e4b2ddc29b82c9203927464208cb317be3a5c5038e0b07b631b463885b719762e5c6048e8f13a23c9460e84751d860c7c69c8d2913e631747b34f259c163c946598f69192e27444208a07172e0f6c6368c710b6e32ec62c8ea116a22d045c18b8d1d7a2c846a84b5199663da47478c091b7a2d4c5cb8e0b07b631b463885b7197631647508f6f1a262fbc7108a431a6a36445a88de318ce31ec49e8b86947b2d4c5a88d9095d732cc6568f6917b621044ea8b971c160f6c6368c710b6e32ec62c8ea11bbe275c6be8f0705fa3644417819f026a2bac51e8cb519662e5c7478e0b07b631b463885b7197631647508ddf14ca298c6ee89ad06123dd43a28e409c5338a47158e0b07b632b47d68509173e2e6c61e8be300262c945654b21940e2d4c70583db18da31c42db8b5116422c247808c36992f0f6c6368bc9097e1b543ee8c67192e30f46c58fc3164620345a68d91105e3dea7b7ce8f181232cc65687451da2335467189311f92373a5c3cb8714063dba7b4ce8f181232cc5cb8f851f061b02792c9d1140e3eb47928f69063e3b246e84f699f5a3da46598e8f1812382c1ed8c6d18e216dc65d8b97168a36446548ba31a1937466598e0b07b631b463885b719762e5c6e88fbf14b927466598c09172e382c1ed8c6d1bf227447c389ab19662e5c6fc8de31d1e30246de8cad1f5a142425f893d1c6224f425f8f8713563a3c7684e3199c62f8c5148e3116ee1b046208e4093a3319c4e88ab317363c124e8cf87135632cc5cb8df91bc63a3c6048dbd1c5632b47d6850917c628a471889d116ee3bdc3604f699082281c4e2826308ea3da467b8ec293a332cc5cb8df91bc6382c1ed8c6d18e216dc65d8c591f5a2f2418686d51e0e30f459189d096bb3a3c6048cb316ee1b046208dcf126233524d5c9d713aa32cc5cb8e0b07b631b463885b7197631647508ddf1afa2e3c5c68f071b5e3742782cef705923b82720c2991b9d29766598b971c160f6c6368c710b6e32ec62c8ea11aa13efe7df8a5d1f0a39040034b879efe38c670583db195a3eb42848b43173e2e6c61e8be3088638c27bfcb8d14ba12fc5bb8e41000d297665682d7049e338a7c2ccb31f0a33526decc091d1e36f26bdce0b07b631b46bd4ca99c160f6c6368c710b6e32cc5cb8b8f170632a26bdcd7b18ce3f0a7b7ccad1da2269c7e48ce29b7b132c6c88dbc98bb0c347d689c5195a31745e08f6f061a0a6452e4f6f9da2338a5d1c30d1966382c1ed8c6d18e216dc6568b971746344c7b78ce305923dfa5d1c30d195a1d145d18b869b7b132c6598bdf195a36f46598bcf1e0a33526dece9715b62c02782ccb3172e382c1ed8c6d18e216dc65d8bdf1d2e34347c28f830d813e161868cad17ba3e1468f4ba3861a3a3c65987451f92373c4988cd498c7318c00349f9971a37c2578cb891cc13bb6622830904e611346e64c5b9c160f6c6368ae518b535ee5dd8cb31c160f6c6368c71172e2bec6148d351af6341a5d0cba110563bb2676cced15e126f64fc89bc95cb27e45724a4393f2290a7e1c9f91f8529ae4fc8a6a9def27e477b4e5793f2395a739c9f91ce52b764fc8adc9d2f3a5c5784f379e6e2bc2638c9f918e12a8e4fc8aa29bcf27e46f34c5198a22bc2589c9f91625385e4fc8e169e1f27e450b8a111e1e2b72655c9f91955312e4fc8c4a98b7314c62d4ccf956e3bb2766ca391d993c966678f249af727e470583db18da31c42db8cbb18f635ec7924ca999522bea604cc09195935ee4fc8e0b07b631b463885b71976314c63d8c21199e319c6554f259f0e2d2c7604b6b849e40725c3ced119c5333e3188a989f7f32cc45d8cd499e70a647308cf31b99306e6f88c1b1b99334e09e8cd29f5b27e47d68e0b07b631b47df8e9d196632b45cb8a6514c6409c77b8a591ce626f40068ccf13f22e1c6598b971c160f6c6368c710b6e32ec5b58dd118b6314c7d69027137a3efc74e8de318b2) (ReplayFast.packedGroup 6 0x314c6f08ddf1b6a2e3c6a78f370fc2178c5cb8cb30dde2bdc1ed8c6d1bda37ac71c8db5171e1f842f187cf1e4538e65258a091e46253c3b08e389bd7353c79b8b971966250c6558c4b1dfe35826f6cdb5171e09e453c8a7314b237b45c88b65173637aa747cd4f1e6e2e5c659894315ee0f6c6368ae5148a2c026dacd4f1e6e09e457b83db18da36d47478ae5059a3b0a6dac00d172e36d45c48f771ae536d678a8c531bc238846da8b0519f6312c6838de31b3a2d246b08f151bc238846a78f3704f22e5c659823315ee0f6c53c8a7520023ce461e80f11dc235026ceccfb1a9e3cdc13c8b97196608cc57b83db160a29e453a900101d6338c6258d071bc630f40788b231b3a2ea4295880d1b163582747cb97001a2e247bb8d729dc32ea44068d8a9b6b353c79b8b971966250c5228fda9b17362c1748db499f72d045c18b8d1a9e3cdc0758cfa9a9f00345cb8bf91a9e2e246b94d4f94c2353a55bcb9b156e11c47704d4f972e2fe46a78b831d1e2d3c33f8f3d1bd93a3e5c18b9114f229cc5b28e8f1bd62e6c6f64d4f9a9e2bdc1ed8c6d160a3cb45c78b8d1d6e2e345828d07196d3cb67968b9717f23cf46f68475172e32cc4a18d9117f216943f085e31e36292c3a28ead03be3adc1868b651b462fd46d24ead972e2fe414c87451d5a373c75b830d1f913cb65728c4b1a0e378c58c9001187a3cb44f589e513ce2e5c6b08b191966195c1198af707b631b42a98ecb169232dc5258d0b0cce345c3b58c669a1729546f18af707b631b45cb8cb314ea342c8158bc1019a08c474e8c6719823f1c7408a469e5b3cb476b87e1061a3c743e78cb69daf292c50489e7172e35845c88bf90b4a1f842f18cb302822bdc1ed8c6d14f229cc2a98cdd1e5a2c241868b651e3a368c6f5894f1dae2e6c6338ded19c2081c6098e9ca0032e4453c8a7320013cf65cd82c91e793c6e5cb8bf90d821f842f18b050b6e377c78d8de1061a2d946d18ed71fea211c0ef8d1e9d5b29545c88a7314ea29dc75686c3188a38641848b9717f22acc3a28df91bd93ade5cb8b050b6e32cc4a18f151b2238847fa8de09a9f353c5a08b83171a33ea6a7cb9717222fe42d287e10bc62bdc1ed8c6d14f229cc6a7830d16ca3c746f58da3173637b47478ed71d6e2bdc1ed8c6d160a16dc7ad8b9719661bbc6298de11bbe35bc3e78fed14953ade1038c131d3a3ada6a7cb971966195c1198f15160a353c6298de11c42338c6838dc51e2a353c6298de11c42338c6258de3172e2e4413c8cb304662bdc1ed8a7914e629d45a7867f1bda2e6c6f58b69187a3b646da82e91b161fac4068d409b8b35845a4852b1d96371267dcb971966250c5828cb71a0e281c67d4e8f84f229626b7cb971966250c5828cb71612399c6834ed9972e2d3c33f8ded17362fe436085e3008e3b643ee8d6e969f09e42f18a7914ea2d3a6a7c2790bc62bdc1ed8c6d160a16dc53c8a7515ca353c61b8b4f172e2fe433f8ded17360b2479e4b4f980a2d3c1748ed89e7b2acc7704ec3972e32cc4a18ce7160a16dc6a78a07148a30dc7618bb301fa3cf45f34f5b986e353c5724f51972e32cc32b82331d96344275bccab1896353c6b04a598cfe3cf274dca8714e629dc74d8a591d06003475b8dec9e87378c5cb8cb30dde2bdc1ed8745149627147a14fed938a3fb2670c9c5172e32cc3778263189136b66d68dcc9f3b2e5c6738beb14562f9c49e8f37027a115c0348cb30dde2bdc1ed8c6d1bc63a746608f9d173e163c5638ce1172e32cc6738a2b17ce250c58285b714f229cc6108d07148a3bfc7a88fdb186e292c5c181031e362d947ad4ce198a637846ef8a4b0ec24092563caf11712264c6378ac69f3b2e5c49e8f3717d604f457b83db18da3a7431f8de319ce28ac5f3845700d229d453b8c3d1f3a29146708c5315ca13fc578800d1cf239ec2e28ec594c22942670c13d15ee0f6c6368e9d1bc624f479b8de11bbe2e5c65986ef15ee0f6c03484571982292c3b09024948732bc6284d759846271c5998f4b144230f46ff83da9a8b27146a24a49949235d45218ce093d327a47624c09971e04945bb49e993d23af256fc70b0eda387a5f7cd59135934d669a8bef204d2f662b782d71a3d338e61189431b212cd66118141140a3afa7facc531846050465d8ff497ab2e0c0818d229d6f13fc75b4cd59b82335262dc5e11b8233526a7cc231286353a611cc2318b62e246568bd5000e332459a4bd5995a2f546718bd915be32cc6048e8f1c160f6c6368c710b6e32ec62c8b971f0a3c1a5ecccb317122f646208c091d1e2ae45f98d23173e33544988dcd15062ad457886af1806385454b8b791dbd2f565ea8bd9995a00345ec8b8916692f666118c5a9bf30a646e74bd599662acc6048e8f188237342268cd495bf308c62d8cad17122cd45c48cb318123a3c0068993188231bc56f8ab3173637346918aab19a92b7e5c4899318de2b7c5e4800d18820db46598bd51bf2378c6048e8f17b2308c70583db17be32b47d6850919c628d45f18a2917e6348c5a18b9f173a30f466a8c5108862c8c49889971b9e332c5e088e319de398c61a877709fe35c467880eb179a30525f9ccb30ade335256fccb318123a3c56f8cac9bf332cc5cb8df895bf2ddc68f8b9b15bd39865c28e6117e637c2776cab31dd9306e2268c1a9cd7)) (q (ReplayFast.packedGroup 6 0x2dac5444ab998e216da5f5cab917d529de53b8a73160a2e5c2db8cbb1b6a32846258d6318f637846ef8ce717d62e4c5598e8314962bdc1ed8c4b172e36d46508f151eee358c7a78cab1bc631045228f3715ae339c5f58c17198231b474e8cb30dde4092525ca551495339e56b8af707b631b46258b971b6a328478a8f771ac63d3c6558e9d160a16dc65d8c7b1bc2377c5228f3717b631046738a2b17ce0a647a18dcf15422a7456b8af707b631b46258b971b6a328478a8d631e9e32ac74e8cb3150228dc5e88e75195e31427bbcc4b1eee36d46508af707b631b45728d6316113c5656b8c4b1eee36d46508b050b6e2e5c65d8af707b631b46598f1514e629dc7c98d6318f62c247a78de115ca32ac6ef8d911bc63a747109031149628741668b9114aa3cdc7418f43061a2acc7b98beb1f3e30f250ecaf707b631b46258b971b6a32846b18f7716122b9465989431f1940c657b83db18da312c6da8ca11ac63ddc584903115c92a0656b8af707b631b46258b971b6a32846b18f4f19563a746f18b050b6e32ec63d8de11bbe3ddc5848ae51f26310465986ef18ce0e8454089a708ae01a450e4ad798963ddc6da8ca115ee0f6c6368ad715ca358c5844ad7989636d46208ca1160a16dc5cb8cbb19ce281c56b8a451e6e358c68787b518f62f9c6f08c01169a2fe256bcd911b6a32846b18c4b160a16dc5cb8cbb1966250c63d8de11bbe3e3416690311e6e292c1918bf89b232e5c65989431b2140c65cb8cb3128611d47c64bf9972e2fe478a8e21061a40c2600cb97145630045f58a5715ad30066258f77160a16dc5cb8cbb1966250c57b83db18da31ec5848de115ca377c6008475149528765258cc1204b11d48124c4b972e339c6258a1d1966250c5a58d3d17ce281475e8b191f2636d462081410532027c6a48dce98972c645cb8f931eee36d46208c4b1cfe2f445218a81134d2c667bb8af707b631b458c8f37127a280c58c8f370dd61d1450e8a051b6a39ec73c8b971966250c6738a7514ee2d2c69e8ebd17ce2ecc14c8ec50b892c6650e8a05172e32cc4a18b191d463ddc57b83db18da115c5018a1d172e32cc4a18b009d47292c7518b4b16513a8e7bb8b9719661bbc57b83db18da312c73f8de31486319c09e80691d3a3a8c6604a03989639fc5218c66963328747bb8b971966250c5828b191602341a50ecf77172e32cc3778af707b631b45828e7f148628746f18c67140604f449e845700d23a7479b8cc1148a3a8c6838b191495280e5018e7f17a22e5c7c98db51882269a50eca031cfe2f445cb8f931b6a31044d38e7f153a2a845cb8cb31eee312c6578c51143a2d2c7b589d713aa1b845228f3716a6290c4fa8bc1195a270c4d94a039cfe290c5e88b971f2628144fa8f771b6a31046738cb314062acc5f58b55145628dc4df8be70532373c5408c4b169629147b58ce51e6e32b48028d4c950336d46208b971f26339c5598beb14562f9c14c8dcf1502280c57b83db18da3e72521caa1153a18c45214f9d9f3a319a656caf707b631b43a2893d1496319c6558b189cff2e5c4ea89d7140a32cc0a08aa1153a3b047698caf16722cdc0c88c511cfe1b82516ca2d19593e467c88cac95af36d45398a7715ad3dde5cb8f7717122a1c6da8cb304663c545398a771ae61abc6018f3714c236646558b191e822e5c6018f371eee2e246b986af1c2a2a1c65986ef14f229cc7378d2b14ce3962695cb651a56386c4e48b9b173e2a5c6c14e6f9b3232ac5308c031e6e3c547378fc31e723d446b04f41949629547418f411dd62c9c5b28e6f1f863ce46888d609b332e5c7bb8d9915ee0f6c6368e9d156a3a6a601cb971b322bdc1ed8c6d18063a746558a7115062da47bb8b891ae61abc6da8a611e823bac5b28f131cde32da601cab514e329dc5398a871b6a3a0c5b48b971eee2e246b986af14c229c480e8c0296d32a1c6da8a7314ee2da43a28a83172e3ddc6da8e771942349457f8f4118fe277c25f8d6316bd2da652a8e829b332e5c7bb8b89150e36d473b8ca11a4a29cc53b8d991ae61abc52a8e831e823bac5b28b691ac61d144ef8aff097e2d7a5b4cb971eee2e246cc8d730d5e295453b8a73150e36d47418f411dd62da45b28b79132631bc7388e77188232846928d631566387c14c8c2508ae056c5bb8d230ee2370a6ccca611b6a36647898f31172e3ddc5c48d730d5e39ec58285b714ea29dc7378e6b174a2e5c7bb8b89150e29e45398b9b1566386c537901c974b387c27f82990b8a2e947fa8b9719661bbc78a8de11bbe38840758d45149539ae5cb8f77171235cc3578f3718060b247e04c03972e3ddc5c48d730d5e300c4398a871b6a29e45398a771c3e13fc7358b971eee2e246b986af1c3e13fc60188731b6a39ec73c8a7514ee3d0414c85c514a21bac6e54e6b9d0639ac5368e1b1b4e36d473d8e7914ea29dc42c8ad11411369e6d3832519e5282652885c49b332e5c7bb8b89150e32cc3778a7914e635cc3578d991bc2377c52589c514122d940888e1b18922e6c6958bc11c3e3cdc67a830d15063d044ef4d99972e3ddc5c48d730d5e0db44c98d9914b236d46508d63160a16dc7fa4a5997122a1c53c8a7314b239445b28e1a9b6b2e5c0068db5171e37b47bb8d729bdb37b46f58e8f1a9e3cdc5828cb71ade0b346834deb9d1e) (ReplayFast.packedGroup 6 0x39ec76a8c21180a341c5728c5915ba32145e4858f1e0e322459184bd132e2ce250dca1b1bfd39ee73d8c23143637fa611cd351bc63e4c6118c85159a36d273dce7b143637fa73dcc231a6a2ebc6f18f9319aa113464285b71fea2e0c3bf868b1886347c33f8e7a990b2eec5898c8515b9308e69a8bbb097e2c4c2db8c23171a2e0c7fa4c239a6a2eec25f8b130b6e32ec66a8de318462eec25f8d9318ce1b546448bd914c63d2c7c14c2398f637c470b86c29f072eec58985b7197631644ea89d71e173c1c6d78f0a97b30c345c78de319aa310c5ec8f830d8128b65168643171e310c3218a2d1f2633542b78d1f1dee1b02621cf9319aa3e442268ab3173637346218b769c4338846898c22990b316c7c98cd5190a34d466a8faf089a2dac62d8f9315662e6c6e6858710c638447e08c8f18de2ddc68f89b716822e245578d97127a3b546028c7b140a3fd459a8f951aed365e69a8d97172a20ac7fa8ed51aee30145038c7b1f2a3afa642cf910ade347c6ee80069f5f335462d8f93156a04f464c8f9117363ebc09e86c10a6e31046428ccf1b9e2ab46cb4faf9a3e2abc5558dcf0b0e218c6678fae96d7316c7c98acd99aa2e3460d8df1156632847c886c1159930166028c3a9f2727647c98aa697772eec5b590171f8e37dc6e08d1118752eee80b8bbb195e3f1c65d85b718e2405c5dd8f9f191227645198d031bc6387c64e86d519aa24c45ec8c431b9932be76a8b571bfd405e4ec8aa71f8e37dc6e08c3b148a2dac5198d031bc6387c5dd8c9d202e32bc4988dcd1bba0c225b5ced513b2378c70f8bbb193a405c6fb8fc7197616dc6388c6d151237fc65781a5089a37342c3886316d62e846378bcb19122f7469d8b5b18ee3e9c0bc8d691bc22c8c5b74e1f9f262a9a6fbcbbb171a335445d8dff034a3f1c65d85b71bee387c66a88bb188a27e270fc3091da61b0c7768e1f1f2224c460d8c9d1b9e2f047874ed3917627e27e3cd351f8e31ec5c68bbb13b2327460d4fc79f8e31647508ddf13aa275c6be8a0503223b4c3188dfe9f8f34d45dd8fc71c0a27cc63d902d19aa2eec6f28c1b144e2cba816cd35156a381463d8bbb1f8e27cc60dc9c319aa37dc60d4e059c0a37fa5b7cea11aa1301677f8b029777378c66a8df7089a2eec65d85b715ba2ad46e68ddd06112f563458bd5170619fc5b78c04977734d46ff8df71bc633542268bbb205a2c0469a8c4513f22b7c63d4b018612001c6e68ab31f2215bc56f8d1f18f627e458088a715663e440ce89d9154e291476a8ac319423114360830917b22a4c5354b01994229ac76a8c4b160140b66298df71bc640b466a844d1842341c56e8ab51b9a37741844d0183223b4a597ca1719392b7e3188fa4968f2c940e38b3996b6378255ccab91d412bbe63885b7197631647504ab995723162611cd771d4d314e6298d3495732ae465d4e099912319a5abca2716ae18fc7044f95813e3e52816cdc1138640b466a901393f239843618c450612404a6e0c9d9154e37046118c9d1bc62e24816844d1b9a0c246648d7298472e2469a8c2318f632ec2db8add156a27645538dc1089a40b46f18dcd061233246b94c23984632ec2db902d15de2ce45a08b471606378c75c800d0d5e31046ff8cd51f4e113456f8adc95df37fc3188aee984731646118dff13aa3a846ef8631140a3b4c0c889d71af9308e7028dfe97df29945318bee9b6b31ec2db8cba9ed72d2c7b54d6b8f6a2ad43ed8de31ad6347c7c8853708e23f026f1c42b19a937de385876d1f21344e4ec8aa7148a344270fc42b156a269c6e685c112623f0470f4ac78c322b1a516c72119a940b68168161010228b455349c384e633527becf7d1386341a669c72119a52ade66a8ab70ade3e424e1ca071386344c6fb8b3713d1270e7508ce31c4137de4e18df69aeb35d46f149e9989627a27c1ca771f053b066da8ec095df36d45774fa79f4e308a6eeca771bb927ce53b89f29a23312c5804f0794ee3c1a7cfcf9f18452cce5998c229c0b38146114fdb98963f6a510ca2118452d26611852b169208cc32b8d11165e3402753ca771d4d3bfe6258efe9deb3bd46114f6198963d82694cb971a51399e6258e669b5f36d46d74fc79f8e308a7c6cc4b1f193bde53b8ef69ebf36d47af4cdd9b6a3372739ca771ce537de6fb8c229e973d2c6114c3d987a378a74ece9d1491364e6c98a48954729dc5514de794ee379a633cc6714913a8653b8ea09e1f358c7874e019c02308a704ce0918453d565248f55184530ce5cb8c329da736d47694ebf9b6a3afa75ecc4b1d793aee6258eba9bc337846654a179ac6285c5088c569cf729dc36080071cf6394c5298a5b1cad26a66f08d63164a271c4d48b5b132e289c25e8b310e0e375453988ab19163a2c5e14de39bc629227cacc4b1f292a4e549893d1b9d2b7e55a8adf1b99385e53b8a6514c6385a602c77f1809315e4e3838d0e0d29ae53b8b8d1be21b0c5358c4506120de462b8e47114e232c0068319089a37346e78a7d0e8a1bac6ed8a511c9617142b7877f1d69392e45d8e4a9efb29dc6118f7d185230b46894de1855e308a6b1c45f1845312e4a18c229b6b05046114b978dde308a57eccc915f93ef653b8ef7001a3ef269aca771a692c1656188371b99292653b8a48999f0ce46674a73880616543834b6b9daa))) (q (q (ReplayFast.packedGroup 5 0x377c5e48643168e3c1c6d78d7c971334d473d8ab51f262e246f18cf316fe2eec6648b130b6e33547c88b9b1d723fd2664ce7b19aa3e4c5c48cd3061233246b94cdd98a633746898e7b18422eec6b58b131a0e2e2466a8ab51bc61ed464c8ed11f2135ae62d8cdd1cf633547c98ab51ad52e0e69a8b7f17063fd266ecd3518a6232c25f8d1318422eec5898d0717122dfc2db8cbb18f639ec66e8c391bc62ad43da89ee9a2734d45bf8bbb1a262f3c55b8bc9097e38244eb89d5162616dc65d8c5918f631045d88dff1696281c5558b5b1d42377c5a589f5140e2d4c7b58f5f1afa2c945a38f4b1c02278c04f8ef91d7a07347664aab95563aea620cd3516fe3fd2555c09f1ebd2ade6898de31cf62ad47c98cd51ad735ac55b8aab18823732704c6d5097e3822689cd131da92dfe5bf8e7b1f26270c5208ddd06112dfe5dd89c316fe2c4c7308c3f188a0c245884e6198a6398477f8c3b18b23a846ef8d7713aa275c5dd8b7f1626270c76a8bef186e2eec5bf8b13138629a46228309162130de61b8b491dda2eec5bf8b13188a0c245884b499d42377c4448b491a5235f25a4c98116913bfe5dd8b7f1626270c76a8eff1fb631645818a69188a0c245884fdb97762dfc5898fdb188a0c245884fdb97762dfc58989c31daa3bb47ed89d9148a2a9a588ce7b1f262c425bfcc531daa398473d8c210b6e341c77f8c3716fe2ad460d4c3f8cce30fc4538cd49cc333544e18e609a3f335468f8b770ade2e6c7c84eed974e2dba730cf931cc22e147c88eed1be13ae65c4877f1d722fc46914e7b977639ec76a8cd51bfe364c50d8cd5089a37fc73d8ed51bc63e4c5168ed3197616dc6388add190a2f242c78c8916b636b44cb8ddd1c2e409c6f083090d5e2c8c6e68e2115662bc47c84ed39a6a28b466a8e7b1daa378c7c98c591da627e466a8f930b1e2e7c566886318de26dc5548b8918092b366298d35143633545168ed31bfe3e4c6f1858f159a31ec5108c85173e31642268e7b1daa30846e68dcf1566115c7c889d9158e2a24683855d1ef927e64fc8c591d4233542268dff1e1603c46a849f999123a744fc8ea11aea35424fccc7b13f2404c1bc8ca11dda301467586c117aa3e426c9cc671626364c2db8a271d4e2ce44d489c7071a285c6448aa71846314c5cf8dff1bc63e4c6108b8f181204940038c4315fa2fac683855d16ad308e5998d509673314c2db8cbb1f2630847698e17171e344c3578d731a0d3c2e6d68b469da734d462c8a631da627544eb8f0a9da7385c63d86c31da536b66f18f93179628443d08a8915662e6c6d64c0598a628b46028e7b1a263b52602ca1b1bfe) (ReplayFast.packedGroup 4 0x282c4de4b4b9bce2d2c4de4de79bce31ec4de8ef719c62dba77bce170d863bdc3f085e3171634843e782651e45379e63d8a65137a379c4d68aef17da35445a68f609bcf298c5328e170b0e1b0c6f389ad17da319c5d38183005a2a8a633cc671f1a29944de89ad17da27145074f8d9d3a26f423a8f8d17b6077c55a8b0497db298c5f68d590b6e3a9c6ef49bd98e216dc4de8b85175e3ef47fa4b8598f626f45c283411dee00346b949bd937a409a502ca051f4a36bc5b78335171d3e967b589d6940b319c3188a04971f2e3c7d28f4b17a23e4c6048c6319d1283e5078263186536be6d789c7166536be6d789d696670e345994a05940a3bd468089d6957331b455c4aef98da2bba4eac9d517dd3fd67fa8d3497db31b45f64a19943234d24decc6d14ee26f27c9cf9318793a766368e9c9ab327546ac4c7198da31c2633cc6d18cd275e4eb89d51af93d567c98f5498f731b469a8c710b6e32ec63d4b6f98da31c42db8b6f19763162604cb9f18113bd677a8b371d8131b66368f9387b63e4c6298d3516fe344c5c48c3b18f637fc66a89d513ae31645dd8c211a0e2c4c5728cdd1daa39ec62d858f19123a845e58a110f422a24559901d0b0e334a62dcc5319aa2eec6898c211712341c5898c5b1aee39ec669886318de2e0c68f4ea19d42)) (q (ReplayFast.packedGroup 2 0x2d9455c8ddf1ec2275452a8a63169629945ed8e9d1bce3d540738cec97a32f4450c89bc9bcf26f45028de699c7338c4de4b4b937a2d2c50589e89ed7379c7b589bc9ec32d2c7b089bc9ccf379c73389bc94c7298c76e49ed9ce627b2532c6c91379385e70b85869ce7385c4cd4a6394c629947394a0b9bce) (ReplayFast.packedGroup 1 0x31c45778ddf1ed6275a638cc710b6e32ec6718b6f1572377c5a58bdb1ec227547338ab513da19545e88e17134d399e7338ce316de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x206040000000000040180012000004000040440000000040400800480000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x206040000000000040180012000004000040440000000040400800480000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b124 : plus l z d 124 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 124 = true ↔ _s 59 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
  exact peel_all [8,31,34,47,58,66,102,106,114,134,157,160,175,176,186,234,241,242,249] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b15,b17,b23,b29,b33,b51,b53,b57,b67,b78,b80,b87,b88,b93,b117,b120,b121,b124]) rfl
