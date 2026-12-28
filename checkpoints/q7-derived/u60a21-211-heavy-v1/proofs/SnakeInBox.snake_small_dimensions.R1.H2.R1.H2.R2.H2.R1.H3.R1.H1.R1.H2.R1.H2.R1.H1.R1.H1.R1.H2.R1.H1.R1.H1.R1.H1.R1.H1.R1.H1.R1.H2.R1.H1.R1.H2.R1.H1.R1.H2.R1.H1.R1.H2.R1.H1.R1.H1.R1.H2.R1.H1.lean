import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 88521357615247)) (leaf 123710025179297)) (.fork (leaf 444985893593) (leaf 4522489))) (.fork (.fork (leaf 136903762026649) (leaf 110510650499207)) (.fork (leaf 935920755438411884356153589818) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 7129)) (leaf 131407143362735)) (.fork (leaf 53823291506) (leaf 4505987))) (.fork (.fork (leaf 55531042021381) (leaf 66528440164439)) (.fork (leaf 4309361) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 464584073995)) (leaf 4358525)) (.fork (leaf 58384725) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 476933612333) (leaf 68725718491165)) (.fork (leaf 35737953558581) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 139105067180253)) (.fork (leaf 141303956250817) (leaf 136905775440055))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 757673105447744466510940487698)) (.fork (leaf 68725718556749) (leaf 4366867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 693292363247137775041065943048)) (leaf 439079592649)) (.fork (leaf 68725718556701) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 110511187370119) (leaf 113811198828687)) (.fork (leaf 85214231748619) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4276581)) (leaf 599)) (.fork (leaf 4325697) (leaf 116008879808643))) (.fork (.fork (leaf 4440533) (leaf 56711925)) (.fork (leaf 141304358985975) (leaf 114912724066501))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 437468783299)) (leaf 140200686117039)) (.fork (leaf 141304358969569) (leaf 66527500509225))) (.fork (.fork (leaf 4538779) (leaf 65424633258007)) (.fork (leaf 4309265) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 4538837) (leaf 87421577486363)) (.fork (leaf 53959077) (leaf 132504104607917))) (.fork (.fork (leaf 453979579121) (leaf 35738221977645)) (.fork (leaf 124808194449539) (leaf 4407755))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4366867)) (leaf 44535523123271)) (.fork (leaf 647) (leaf 136904298930389))) (.fork (.fork (leaf 132505178579145) (leaf 35737416605713)) (.fork (leaf 55530505150469) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4243805)) (leaf 250)) (.fork (leaf 57613155) (leaf 132506252353681))) (.fork (.fork (leaf 57056031) (leaf 66524279119913)) (.fork (leaf 812149115899509316028228730888) (leaf 14844950634499))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 836910939368709853920291733522)) (leaf 469282267927)) (.fork (leaf 50601672770) (leaf 54319569))) (.fork (.fork (leaf 53926305) (leaf 172)) (.fork (leaf 80823433846787) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4456945)) (.fork (leaf 931005867408065628105368862776) (leaf 455858856691))) (.fork (.fork (leaf 4276601) (leaf 70922862583841)) (.fork (leaf 46732801122309) (leaf 85221748859011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 123705863938201)) (leaf 45631544647683)) (.fork (leaf 464852542219) (leaf 55417431))) (.fork (.fork (leaf 4325659) (leaf 55827081)) (.fork (leaf 1059748007188411278803332268172) (leaf 47830836387863)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 85218258313243)) (.fork (leaf 52212482138) (leaf 141304358969585))) (.fork (.fork (leaf 4424177) (leaf 4440517)) (.fork (leaf 4456887) (leaf 62126769446957))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 87421711769627)) (leaf 55958169)) (.fork (leaf 44535523123217) (leaf 4538829))) (.fork (.fork (leaf 122) (leaf 26941189365777)) (.fork (leaf 4210967) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 58384669)) (.fork (leaf 59928820162629) (leaf 127008962797667))) (.fork (.fork (leaf 62125695672361) (leaf 121506840682651)) (.fork (leaf 911196408632676376074215096368) (leaf 4342101))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 86322064891931)) (leaf 58006419)) (.fork (leaf 4334095) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4227393) (leaf 822053845287149898848545570828)) (.fork (leaf 140204713140347) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 106115288703129)) (leaf 1109271653573455062324326301760)) (.fork (leaf 31339638497305) (leaf 4407707))) (.fork (.fork (leaf 40132468775) (leaf 57731139051561)) (.fork (leaf 141304358772929) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 125909316690019)) (leaf 454248047345)) (.fork (leaf 95115071037453) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 70927023808577) (leaf 57731139264581)) (.fork (leaf 1228113899115955198964373258352) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 31339772813337)) (.fork (leaf 4538777) (leaf 118210990497927))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 56498907)) (.fork (leaf 4587977) (leaf 457335431929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 66524279119897)) (leaf 136904298930377)) (.fork (leaf 34636696870935) (leaf 4243757))) (.fork (.fork (leaf 4407727) (leaf 476799378221)) (.fork (leaf 665) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 140204577906811)) (leaf 911196409186092209084383756336)) (.fork (leaf 58384693) (leaf 4407687))) (.fork (.fork (leaf 42682916941) (leaf 4374825)) (.fork (leaf 54494462076) (leaf 822053844696854088489839919116))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 99517815234611)) (leaf 58383297)) (.fork (leaf 56187573) (leaf 4473271))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 18143888220177)) (.fork (leaf 114912858284177) (leaf 140204444672215)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4522465)) (.fork (leaf 583) (leaf 4424137))) (.fork (.fork (leaf 4358513) (leaf 134702322573365)) (.fork (leaf 139103322218701) (leaf 46734412161093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 58039191)) (leaf 639)) (.fork (leaf 4587981) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 51809779796) (leaf 56351433)) (.fork (leaf 4276533) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 109410601984131)) (leaf 4596271)) (.fork (leaf 4456905) (leaf 4243797))) (.fork (.fork (leaf 44964896879) (leaf 136903761928345)) (.fork (leaf 54303183) (leaf 123709085556937))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 34637770743847)) (leaf 4358529)) (.fork (leaf 53008689) (leaf 125906229502117))) (.fork (.fork (leaf 4571523) (leaf 18144022437911)) (.fork (leaf 4391241) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 136903762026697)) (.fork (leaf 85214097530891) (leaf 66524816023605))) (.fork (.fork (leaf 4292909) (leaf 478410187567)) (.fork (leaf 58384717) (leaf 577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 18144022454287)) (leaf 114912724066449)) (.fork (leaf 127008828317795) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 106115691307167) (leaf 440690401997)) (.fork (leaf 807196751205662006868798095366) (leaf 51133264076869)))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 140204444672231)) (.fork (leaf 121509793800269) (leaf 460154348287))) (.fork (.fork (leaf 4325683) (leaf 66528306044981)) (.fork (leaf 29140078370853) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 732911281978543932467369508872)) (leaf 861672762837928402911926845468)) (.fork (leaf 96214716899371) (leaf 4440499))) (.fork (.fork (leaf 4292987) (leaf 62129722466349)) (.fork (leaf 615) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 4325655)) (.fork (leaf 48856629288) (leaf 137997233135739))) (.fork (.fork (leaf 106115691372719) (leaf 1193447346517305449837751713954)) (.fork (leaf 66526426865737) (leaf 4440501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 62125695688749)) (leaf 1143928535060736335292688089166)) (.fork (leaf 44535388905489) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 4243787) (leaf 35736342700049)) (.fork (leaf 58384761) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 85218258296859)) (leaf 56892171)) (.fork (leaf 1005271995260933923337441165334) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 134702591025205) (leaf 4235779)) (.fork (leaf 122606352326811) (leaf 123705863954585))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 47380054034)) (leaf 131407277777123)) (.fork (leaf 4276565) (leaf 141304224751857))) (.fork (.fork (leaf 140204578889951) (leaf 4538755)) (.fork (leaf 437603017411) (leaf 4358523)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 455590388467)) (.fork (leaf 18143888236565) (leaf 96210421899279))) (.fork (.fork (leaf 120407060602907) (leaf 18143888236557)) (.fork (leaf 4497955) (leaf 96211495673871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4555239)) (leaf 4530727)) (.fork (leaf 99509896388629) (leaf 4260217))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4506063)) (.fork (leaf 136905372803273) (leaf 861672761804897222335639683100)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 4407779)) (leaf 123709890928845)) (.fork (leaf 123709085556881) (leaf 134702322327605))) (.fork (.fork (leaf 135805190037703) (leaf 47245819920)) (.fork (leaf 127008023044231) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1228113899115955198962762645616)) (leaf 114912858317001)) (.fork (leaf 4407767) (leaf 132506789404873))) (.fork (.fork (leaf 48453926946) (leaf 4473223)) (.fork (leaf 4424161) (leaf 1143928535577249675704961974350)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 125909315919971)) (.fork (leaf 99517816021045) (leaf 4407683))) (.fork (.fork (leaf 623) (leaf 442032743119)) (.fork (leaf 55253571) (leaf 56875785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(monoC true 23 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 443777786579)) (leaf 43432789811215)) (.fork (leaf 53795217) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 97318390046765) (leaf 4243739)) (.fork (leaf 101716973494325) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4227381)) (leaf 95115071070253)) (.fork (leaf 136904298930329) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4424141)) (.fork (leaf 5014110) (leaf 4538849))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 130304812884013)) (leaf 141304224555201)) (.fork (leaf 139103322218653) (leaf 62127843418185))) (.fork (.fork (leaf 123708011454609) (leaf 4538835)) (.fork (leaf 1129071441495703231432567619656) (leaf 4243717)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 470758843163)) (.fork (leaf 100617059360903) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 130303739125805) (leaf 4522487)) (.fork (leaf 48934106603603) (leaf 139104664461493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 99509896421429)) (leaf 4260161)) (.fork (leaf 64328477483107) (leaf 69825364353055))) (.fork (.fork (leaf 56367819) (leaf 43488321625)) (.fork (leaf 139105067245805) (leaf 55531042054213)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 136901614280857)) (.fork (leaf 631) (leaf 85218258280459))) (.fork (.fork (leaf 132503030849709) (leaf 42414448713)) (.fork (leaf 4505993) (leaf 4424089))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4260113)) (leaf 111610833232003)) (.fork (leaf 58022805) (leaf 123708011454621))) (.fork (.fork (leaf 95111044505613) (leaf 950815326183454877938036244544)) (.fork (leaf 55401045) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4309293)) (.fork (leaf 56908557) (leaf 4309289))) (.fork (.fork (leaf 461496689413) (leaf 4243813)) (.fork (leaf 4309253) (leaf 68727732084829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 812149115899509319876720754696)) (leaf 693292364427837485998026178568)) (.fork (leaf 4276505) (leaf 97318524526737))) (.fork (.fork (leaf 54696447) (leaf 1064700371882249584611865968782)) (.fork (leaf 4555201) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 53975463)) (leaf 55056939)) (.fork (leaf 4588017) (leaf 47782756376))) (.fork (.fork (leaf 138003407790235) (leaf 55777923)) (.fork (leaf 4538839) (leaf 4243741))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 132506252353737)) (leaf 4210999)) (.fork (leaf 70926889607261) (leaf 5014111))) (.fork (.fork (leaf 43756789853) (leaf 55024167)) (.fork (leaf 4243763) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 53582199)) (.fork (leaf 35738356228129) (leaf 53689057392))) (.fork (.fork (leaf 54663675) (leaf 140200551833775)) (.fork (leaf 1015176725534081272640691126410) (leaf 4571575))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 7 5 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4440525)) (leaf 4325661)) (.fork (leaf 140203907735727) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 141304224686273) (leaf 4325657)) (.fork (leaf 141302345244833) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4555257)) (leaf 4489727)) (.fork (leaf 1158785629363652716749034520660) (leaf 4342021))) (.fork (.fork (leaf 140202833862871) (leaf 1158778375661147563935220793428)) (.fork (leaf 4407703) (leaf 851768033450251791294591041560))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 1129071441495734758279226654792)) (leaf 140204578889919)) (.fork (leaf 443643552467) (leaf 440556167885))) (.fork (.fork (leaf 4424185) (leaf 88521357615255)) (.fork (leaf 72019286728707) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 732911280207620468745741565960)) (.fork (leaf 83022322917507) (leaf 29139004497941))) (.fork (.fork (leaf 469013799703) (leaf 134702322065461)) (.fork (leaf 52822711) (leaf 1247920940039705221737177874552))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4211031)) (leaf 140202833862815)) (.fork (leaf 106113677861009) (leaf 4342033))) (.fork (.fork (leaf 42334217805837) (leaf 106115691372703)) (.fork (leaf 48934106505241) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 47832447000599)) (leaf 4571537)) (.fork (leaf 464449839883) (leaf 124808731320451))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 18144022454295)) (.fork (leaf 58186665) (leaf 4358445))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 135805726941411)) (leaf 461765157637)) (.fork (leaf 4374789) (leaf 96210421866511))) (.fork (.fork (leaf 62129856913489) (leaf 452771472107)) (.fork (leaf 86322065793051) (leaf 56154801)))) (.fork (.fork (.fork (leaf 4424189) (leaf 1129071441495734758279361364040)) (.fork (leaf 136901614297269) (leaf 4555249))) (.fork (.fork (leaf 4276503) (leaf 136904835899593)) (.fork (leaf 95111849811981) (leaf 4563499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 140203907735783)) (leaf 130304007577645)) (.fork (leaf 4243795) (leaf 53188935))) (.fork (.fork (leaf 4587983) (leaf 123705863905425)) (.fork (leaf 455456154355) (leaf 58384753)))) (.fork (.fork (.fork (leaf 4391291) (leaf 74225826193411)) (.fork (leaf 1228113899115946189564484649072) (leaf 96216999387271))) (.fork (.fork (leaf 107211712913411) (leaf 1228113899115955196763739390064)) (.fork (leaf 123705863938193) (leaf 4538831))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 931005867666333557036501762104)) (leaf 4596271)) (.fork (leaf 127007083520135) (leaf 38521659407))) (.fork (.fork (leaf 4391269) (leaf 681)) (.fork (leaf 4571527) (leaf 970595771292620742025836265480)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 24740957888517)) (.fork (leaf 123709085196433) (leaf 4555259))) (.fork (.fork (leaf 141302345474209) (leaf 451160662759)) (.fork (leaf 56171187) (leaf 35736342732825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 141304358904033)) (leaf 443509318355)) (.fork (leaf 4489679) (leaf 58384765))) (.fork (.fork (leaf 4292893) (leaf 435857973953)) (.fork (leaf 4497955) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 1262776220732490710621275799678)) (leaf 4571547)) (.fork (leaf 4473319) (leaf 17044242358287))) (.fork (.fork (leaf 4506083) (leaf 4522493)) (.fork (leaf 822053845287203943693542785036) (leaf 4489713))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 29139004465157)) (leaf 51944013910)) (.fork (leaf 44) (leaf 57252663))) (.fork (.fork (leaf 48934106603593) (leaf 38655893521)) (.fork (leaf 123710025162959) (leaf 95110776004621)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4473301)) (.fork (leaf 76425118900227) (leaf 4465183))) (.fork (.fork (leaf 130307497500845) (leaf 80823165411331)) (.fork (leaf 99509627953173) (leaf 140204578889967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4260167)) (leaf 1138976170883411369896697167948)) (.fork (leaf 575) (leaf 132506252353743))) (.fork (.fork (leaf 435992208065) (leaf 54335955)) (.fork (leaf 48933703852101) (leaf 99517816152117)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 55531042086981)) (leaf 4358453)) (.fork (leaf 4358441) (leaf 452637237995))) (.fork (.fork (leaf 53017886822) (leaf 46732801155093)) (.fork (leaf 4227353) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 66528305913909)) (leaf 445254361817)) (.fork (leaf 35737416622125) (leaf 54628696190))) (.fork (.fork (leaf 59930162520133) (leaf 139103053717709)) (.fork (leaf 792339658304644129070137081888) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 463241732871)) (.fork (leaf 473577759523) (leaf 123709622395033))) (.fork (.fork (leaf 42334217707533) (leaf 112711552966797)) (.fork (leaf 98416693764227) (leaf 4522395))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 46173003905)) (leaf 4407783)) (.fork (leaf 4571529) (leaf 51129237069837))) (.fork (.fork (leaf 58384681) (leaf 4260225)) (.fork (leaf 4506001) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 585)) (leaf 841863303177095435342177665044)) (.fork (leaf 132503030833297) (leaf 4211027))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 53746059)) (.fork (leaf 139100905971885) (leaf 46574649350))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 58384705)) (leaf 851768033450251791294591041608)) (.fork (leaf 1079557465668652625655670014100) (leaf 4456911))) (.fork (.fork (leaf 139104664330421) (leaf 742796666782183246296282071052)) (.fork (leaf 51129237069845) (leaf 57072417)))) (.fork (.fork (.fork (leaf 673) (leaf 106113677910169)) (.fork (leaf 62127843385361) (leaf 43433863553039))) (.fork (.fork (leaf 58384665) (leaf 54483429)) (.fork (leaf 54876693) (leaf 30239724216359))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 10 3 (by decide))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 57629541)) (leaf 46843117578)) (.fork (leaf 99515801968661) (leaf 24740957921293))) (.fork (.fork (leaf 4456857) (leaf 4555191)) (.fork (leaf 65426780905495) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 56138415)) (.fork (leaf 95117218521101) (leaf 26941189365801))) (.fork (.fork (leaf 88521357598865) (leaf 100615582834823)) (.fork (leaf 645) (leaf 4292891))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 56515293)) (leaf 653)) (.fork (leaf 136905775308983) (leaf 139104933028021))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4456919)) (.fork (leaf 1119166712108040132263515553860) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 53598585) (leaf 4407803)) (.fork (leaf 88521223397517) (leaf 54712833))) (.fork (.fork (leaf 4210971) (leaf 4456897)) (.fork (leaf 57088803) (leaf 97318389293101))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 68726792429613)) (leaf 4440573)) (.fork (leaf 96214716899367) (leaf 470624609051))) (.fork (.fork (leaf 4563499) (leaf 57269049)) (.fork (leaf 4243835) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 33538661785629)) (leaf 42336097181701)) (.fork (leaf 439213826761) (leaf 59930430972003))) (.fork (.fork (leaf 4325685) (leaf 4506087)) (.fork (leaf 35737416605737) (leaf 107212249784323))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 54843921)) (leaf 629)) (.fork (leaf 4522451) (leaf 56335047))) (.fork (.fork (leaf 106115288719541) (leaf 48185458718)) (.fork (leaf 106114751783085) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 123710025162911)) (.fork (leaf 105015642808479) (leaf 66527500738633))) (.fork (.fork (leaf 4489697) (leaf 4227345)) (.fork (leaf 132507192058031) (leaf 44535522664463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 53762445)) (leaf 955748349207967563039883952259)) (.fork (leaf 1134023806189555049689116655690) (leaf 4260119))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 70927023808625)) (.fork (leaf 35738356211759) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 841863304062557166928214392852)) (leaf 4227333)) (.fork (leaf 130303739076653) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 31339772813353) (leaf 132505178579089)) (.fork (leaf 136905372803303) (leaf 469148033815))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 51129505521691)) (leaf 4399639)) (.fork (leaf 45636067449) (leaf 43354087511))) (.fork (.fork (leaf 450892194535) (leaf 4227441)) (.fork (leaf 831958574674898568059919368208) (leaf 57990033)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 54680061)) (.fork (leaf 101716972740661) (leaf 56695539))) (.fork (.fork (leaf 105014032031895) (leaf 39192829977)) (.fork (leaf 965653078595662189055595044870) (leaf 55040553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4268551)) (leaf 35737953542169)) (.fork (leaf 136905641205941) (leaf 463107498759))) (.fork (.fork (leaf 55450203) (leaf 673482905652448238364382052360)) (.fork (leaf 138003407855771) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 56924943)) (leaf 4555235)) (.fork (leaf 120406926319643) (leaf 70926889607277))) (.fork (.fork (leaf 44535523156041) (leaf 4440451)) (.fork (leaf 4407759) (leaf 4440571))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1158785629363652716749034913876)) (leaf 4342043)) (.fork (leaf 57105189) (leaf 476665144109))) (.fork (.fork (leaf 4440523) (leaf 117110136316053)) (.fork (leaf 132507057627309) (leaf 57730333745221)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4227357)) (.fork (leaf 458543538941) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4243837) (leaf 70926889590897)) (.fork (leaf 98) (leaf 141303956119769))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4506057)) (leaf 58384685)) (.fork (leaf 137997233119323) (leaf 84122371432583))) (.fork (.fork (leaf 54352341) (leaf 136905641074869)) (.fork (leaf 100615985488007) (leaf 4473337)))) (.fork (.fork (.fork (leaf 4407763) (leaf 473980461859)) (.fork (leaf 68727597867061) (leaf 679))) (.fork (.fork (leaf 123709622493337) (leaf 4243789)) (.fork (leaf 4506061) (leaf 445120127705))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 123709085573321)) (leaf 99513654485013)) (.fork (leaf 693292364427837485998026178580) (leaf 51132995575837))) (.fork (.fork (leaf 4571585) (leaf 460288582399)) (.fork (leaf 767577834835439090877182820374) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 55433817)) (.fork (leaf 46734143692805) (leaf 4292945))) (.fork (.fork (leaf 70927023349823) (leaf 4424081)) (.fork (leaf 57730333810761) (leaf 5021876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4473303)) (leaf 136905775440087)) (.fork (leaf 58203051) (leaf 64328208916533))) (.fork (.fork (leaf 28039358603267) (leaf 4391281)) (.fork (leaf 130) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 458677773053)) (leaf 30238650343447)) (.fork (leaf 641) (leaf 140203907735759))) (.fork (.fork (leaf 4342109) (leaf 693292364427729395758477246472)) (.fork (leaf 66526426767385) (leaf 67626072694811))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4374849)) (leaf 87421443301511)) (.fork (leaf 140204578660475) (leaf 26941055115281))) (.fork (.fork (leaf 96214717030447) (leaf 132507191861423)) (.fork (leaf 68727329169461) (leaf 688339999733990172990103502854)))) (.fork (.fork (.fork (leaf 4276485) (leaf 1084509830362490931463398277174)) (.fork (leaf 4260169) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 56548065) (leaf 4571545)) (.fork (leaf 52229017165851) (leaf 4342041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 643)) (leaf 123705863954577)) (.fork (leaf 4530727) (leaf 58384657))) (.fork (.fork (leaf 57285435) (leaf 1242968575382764907674482425974)) (.fork (leaf 458812007165) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4456849)) (leaf 18144022437905)) (.fork (leaf 4309329) (leaf 123709890863261))) (.fork (.fork (leaf 55614063) (leaf 4358465)) (.fork (leaf 62129453998121) (leaf 625))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4276569)) (leaf 931005867666333555936184696888)) (.fork (leaf 68727060930605) (leaf 55810695))) (.fork (.fork (leaf 55530505183301) (leaf 53002939)) (.fork (leaf 54532587) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 792339655980340863884071403552)) (.fork (leaf 861672762837928402911926845516) (leaf 4342045))) (.fork (.fork (leaf 53205321) (leaf 57826173)) (.fork (leaf 40669405231) (leaf 64328745918563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 28 9 (by decide))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 140204310323383)) (leaf 1084509830362490931464203714614)) (.fork (leaf 55528894341157) (leaf 62129856700463))) (.fork (.fork (leaf 4325757) (leaf 123709622067353)) (.fork (leaf 593) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 138003542139035)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4432411) (leaf 226))) (.fork (.fork (leaf 70926889525313) (leaf 106113677893785)) (.fork (leaf 96217938911367) (leaf 4227369))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 141304224768237)) (leaf 123709622509769)) (.fork (leaf 4456839) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 861672762837928402911926779932) (leaf 68727732084845)) (.fork (leaf 69826572574767) (leaf 4522495)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4358451)) (.fork (leaf 58399683) (leaf 42951385169))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 127005875364007)) (.fork (leaf 1247920940039705215139034103928) (leaf 123708011454617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4465183)) (leaf 4276521)) (.fork (leaf 48051224604) (leaf 41743278143))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 85221614641283)) (.fork (leaf 4424149) (leaf 451026428647)))) (.fork (.fork (.fork (leaf 154) (leaf 671)) (.fork (leaf 437334549187) (leaf 62129722662957))) (.fork (.fork (leaf 67626206978075) (leaf 53401953)) (.fork (leaf 53778831) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 54499815)) (leaf 53942691)) (.fork (leaf 4235779) (leaf 472235418401))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 698225385127853240133640929290)) (.fork (leaf 24740152582149) (leaf 55630449)))) (.fork (.fork (.fork (leaf 4506097) (leaf 4268551)) (.fork (leaf 4424129) (leaf 132506252353741))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 55530236715013)) (.fork (leaf 105015105675311) (leaf 48934106112023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 10 4 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 106115557138605)) (leaf 62129454227497)) (.fork (leaf 457201197817) (leaf 4276531))) (.fork (.fork (leaf 4260137) (leaf 141304224751809)) (.fork (leaf 4358501) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 473711993635)) (leaf 4456953)) (.fork (leaf 88521223381137) (leaf 54893079))) (.fork (.fork (leaf 109411004637315) (leaf 43085619283)) (.fork (leaf 68726792233005) (leaf 87421577420827))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 137997098901595)) (leaf 822024830477183337389646970892)) (.fork (leaf 117111747322053) (leaf 123709890896033))) (.fork (.fork (leaf 94018647187587) (leaf 1247920940039705221737177612408)) (.fork (leaf 123709622493385) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 1138976170883411369896696709196)) (.fork (leaf 132505178595533) (leaf 48934106505287))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 133)) (.fork (leaf 464718308107) (leaf 649))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 69827109511223)) (leaf 120407194820635)) (.fork (leaf 4440475) (leaf 51272843340))) (.fork (.fork (leaf 62125695672337) (leaf 136904835915977)) (.fork (leaf 473846227747) (leaf 88521223397525)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 1163737994057491022557568221270)) (.fork (leaf 70927023825015) (leaf 48933972287513))) (.fork (.fork (leaf 53565813) (leaf 70927023825007)) (.fork (leaf 457066963705) (leaf 141304224686305))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 132507057823917)) (leaf 85214231765019)) (.fork (leaf 1143928535577249675705230868558) (leaf 29140078338053))) (.fork (.fork (leaf 58384741) (leaf 141304358969537)) (.fork (leaf 940910596906454227163330347068) (leaf 4522453)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4301323)) (.fork (leaf 4210975) (leaf 4292929))) (.fork (.fork (leaf 141304224751841) (leaf 91818415939715)) (.fork (leaf 35736342749201) (leaf 72018481422339))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4555261)) (leaf 114912455172233)) (.fork (leaf 57662313) (leaf 4456929))) (.fork (.fork (leaf 42145980485) (leaf 5218911)) (.fork (leaf 4432411) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4489665)) (leaf 452368769771)) (.fork (leaf 29138736029701) (leaf 50467438656))) (.fork (.fork (leaf 96210421899303) (leaf 4473289)) (.fork (leaf 4301323) (leaf 4342039))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 633)) (leaf 673482905652376172523805573128)) (.fork (leaf 66526426865689) (leaf 4260121))) (.fork (.fork (leaf 140203773452463) (leaf 5021748)) (.fork (leaf 56531679) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 139104127393965)) (.fork (leaf 112711552868493) (leaf 123708011454623))) (.fork (.fork (leaf 51407077454) (leaf 55990941)) (.fork (leaf 70926889607285) (leaf 34636696870927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 120406926254107)) (leaf 4522491)) (.fork (leaf 1247920940039705221736103870584) (leaf 4334095))) (.fork (.fork (leaf 62127843418129) (leaf 472369652513)) (.fork (leaf 635) (leaf 26)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4440493)) (.fork (leaf 4506031) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 141303956119745)) (.fork (leaf 57645927) (leaf 58219437))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 127005338427527)) (leaf 52231030431771)) (.fork (leaf 66527500738601) (leaf 99513654517813))) (.fork (.fork (leaf 49796268086) (leaf 475322802985)) (.fork (leaf 35736342732817) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 41877512257)) (.fork (leaf 55073325) (leaf 4391293))) (.fork (.fork (leaf 113811198697607) (leaf 139105066262651)) (.fork (leaf 45501833335) (leaf 4260209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(monoC true 30 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x286c2f48a1c9543286c1728a1c953f286c3918a1c953b286c32c85509537156c50d4a998b9e1df254bc5cf08560c1a54ac60714392a4e1a38a1c952300e450e4a8f90c62872546c5b914392a2e15d8a1c951328740148242925324a450e4a87943a17841214a8590522872541c59114392a061448a1c94ff1b6450e4a7d8836287253dc0f1143929e63bc8a1c94ef132450e4a7583562872539c341143929c650d85ed143929be50d82eb143929b63948a1c94d7287423d8a1a94d328741128a1a94cf287433f8a1a94cb286c1e18a1c94c7287404e8a1a94c3287441a8a1a94bf28744348a1a94bb287410b824294b72874337824291ff23fc50e4a59943a08cc50d4a5787a2287252ac0a91439294e4218a1c94a3168c50e4a4f853e2872526c6ed1439292e2e781929493209c2c780b2948f1b441284a13942612ec1404a43945628a423b87211056024c2668861143129163ba85a1090a28e426a83bf148a284c4f08a3305620f3c14082f509760fcc10f80fb1485291613a832f0501290e22881a294731d4c4f08a389483084433589cf13a61d6251fc1ed034528f63a98a398f56068a519ca0f110225344a582070282176450a4a3b9452236c46c88d3147623644698a33046e263c4c98a390a9528ee4228991132e08dc2a585e5012528e646b85e503ce28de4158a35899a2182519ca2905c2024c33685e5099a152c43089991463079c46b4a2f8a1613541df832f0501235e45788b10f2610cc03283ec943f28ac51488d108ee20ac26687210126286443081e700ca287c21988cd132608da50fc59308ee20ac26680930e42287a468ca2914561c8423b809311a2235c516c237131e152a515c593145306bc513c8b31162289c12c863d0e0a0adc0f3884500ca25ac2194a2787da22bc3c9896512ce10cc4228567056e18f2512c275065e0efa511c3b713362654446802b0a7228862a588cd046d287e2a58a191332218421981e700c9286e3fd8a1a943b157c50dc64d0729286650c88cd11aa08dc4c888449433152c4c78997046e233c4224a17875225243314a15875227e43314a13903228463df8a0f91020b5a506c46d0921282e0a2849094131f0c2484a0787421242502c4c10921280e19a84909403215c24849ff83ae12424fec491048e05c24fdc4910e8205c24fcc491061205c24fbc4df0aa127d60e1855093e70d6c2a849f1808e15424f7c86f0aa127b60d2869693d700cc34b49e990ba1a5a4f3c7010d2d2796222869693c717e434b49e18d2e08e41ed49df8d2e21241ed49dd8d2e1bc41ed49db8922063405b49d989220c6c05b49d78922005c05b49d58922225c05b49d38d2e1a7418349d18d2e0f8418349cf8d2e02fc18349cd8d2e1d2418349cb901e15424e4c2930aa1271e3708550938b06d42a849c38c1a15424e0c34b0aa126fe1988550937b154401682429377154442a8242937315441558242936f154421e8242936b154408a8242936715440ea8242936307ac05b49af870a02da4d6c069016d26ae40080b6935315b405b49a78be202da4d2c2f3016d268e39780b693430f3405b499f816e20fc39f499d816e0a6c39f499b816e10bc39f4999816e1e3c39f4997816e138439f4995816e071439f4993816e0d7439f4991816e012439f498f816e21c439f498d816e1a84183498b816e0f8c1834989816e030418349878bc615424c2c2df0aa1260e38f855093030c1c23a80b692ff0c1c0a780b692fb0c1c3e880b692f70c1c29b80b692f31d3c1834977831e0c1a4bac899060d25ce2f7830692e30bb4183496f860e1e2c000496d860e06f4000496b860e0d440004969860e010c0004967860e170c0004965860e0b0c00049638b5e05c24b0c2af02e1257e02e817092bb1fd40b8495b8aae05c24acc24d02e1255e34d817092ab0f7c0b8495382e222a4248495182e217fc248494f860205c24a6c171047612424a5c171109e12424a4c1710df212424a3c38f0485251603982429287202c12149418af2090a49fc267048524f635b82429277058c1ed49398fce0f6a49bc54907b524d611a83da92671a2c1ed493187b6139434b492f82e203f439f492d82e21e1c39f492b82e206dc39f49299116090a493c12f048524963d8824292471444121492183e2090a48fc647048524761c582429237201412149198ae2090a48bc2630485245635982429227090c02d85509223090c3f98550921f154c121490d848609242a8490b84860f742a84909848602e42a8490784861d0c2a84905848612542a84903848605d42a84901848602bc2a848ff8772090a47ec47f0e7d23ee3ef873e91f308a439f48f78d061cfa47ac3c70e7d23ce050873e91e320e439f48ef8b3a1cfa476c6130e7d23ae1a9873e91d321ac39f48e78b8a1cfa472c2c50e7d238e39f8071016d238639f8809016d237e2bb873e91bb1cfc35a80b691b71cfc06680b691b31cfc25880b691af1cfc19080b691ab1cfc01080b691a71cfc44280b691a31cfc16c80b6919f1cfc38c80b6919b1cfc23780b691971cfc218800091931cfc0838000918f1cfc3c88000918b090c15985509187047412148c18f4a090a45fc4fd048522f60f18242917718cc12148b986ee090a45bc019000122d600084bd060d22ce000836d060d22c60008059060d22be00087ef060d) (q (ReplayFast.packedGroup 6 0xff2523c2b1170e071c09a8269004614c43bb8a470cce29145be4a2593f20ea4512828098270d84608c63f05412d2e5a5873a981f2d240044c0d88062bf42a54c0b8d9a27cc1e5803a981313bc1224b638eea13545b183be97170f4c5c582f8980f199c0754c05863e023a5b1c9fd16c62524331828115fe300e197820704e92ece3a986430eea0a045d9860a98032a4c4554a3f947e06425fcc46917f12ff64b2896d17f92ffe4b3896f17fb2f045a04bfb88120e745fcc5290e26285a5fbc77513c20644140888f034620cc5fac60b03d92fce32580d097e3069c3d181e1168213144b4825097df09dc003894e97db1d4c2424be18a8e0b3c5f04beb97920efc26a8774976b16841e7848505621d4c5da864297d31db406e840b052e20dc452848f016a177429789e297cf2ba44554bb18ea62ec43214be588fa05ea5f1c4490d3d2f864e689cf13a22f1c5e8840497bf1464333835f01d629141284bdd947212125c2cb8504a12e0e28c8b8304a12f6e57b865697b3146435c81de97272e4c3ba4bd78e961a8c2464bd5810e0ea4507857e97a70cb40284bd1964616525e7c51907fa177c107805f011a221c317871b0eba1edc5b881190986093c1e28095178d2f36261830301292ed64fe866305021dd4389860b073a2ed25e5c4090cc61c4c1ce4bc988d2081c13a832f05012ede582850b07e60bd42d083cf090a0ac43a98bb70c852f1e21189bd01e92d5624f8b5496a705ac5a94a13942614fa515c20114552e1e5c3823096b72d6c2284bc58b3e0c0c0e54a1588d228525d6cbad0ed52f0e419888f05012c360d384fb165a2dac31884cd098a09445938b0d16252f061288bbf898a18c25dec30309852dde2ef842916ed2eee1978b9297730bd44ea82b1079e0d7c3db84a502312ede4fd83a905021dd4294860b176b10245d9c88f10652e161af8b849763182c3ba4baf8e360eba5d6c6630e26196a5b0cae716c12cb65968a2a97570f9c28f81a897530c0c2cf4ba7881228561ce85290e2628525d2cae10c312e8e1818806960b2c141404ba18cee1b325cfc26d0bc92e7608c805f08ba083c1fe85de96c72d8c1404b9b88ba0ff25ccc5df16ed2e5e113883a972b182c3214b93877e1352595cb2b0fd52ae655c876c96b3284c29f8b5897231d641b28b8f863e09925c6c26d021a014c2914b8b821a014c3dd4a1d95aa287250dc84110e528761bd8639143a03fc50d4b8995d606725c3c89b04b6049c5adcb5b1426087a5b8c08d0e362dc43ae4b858a322e0e07583fd1703177c3334b7f876e0b841368b6996d2148a5bec5df06be2dee28c83fc96f32d2c2cf4b77841e017a5bac32f1422021a5b9c7dd0db92dc628c87b707fa04642ef8aa9041e093c02f4b6f88fa171a554c85b155216b25b6c68f0de52dae415847708061eec5b4c0530e960434351848d07a52d9e1e9810d00a52d9618f812896c727ec1d48a258eea283c51284d4965b2cb41004b61931a274c4ec817696bf1fac5aec651015a13ac43b4b5b81f61dd25acc4d50ee92d5e57a83f096ab15345a9c84b039a174c1cc8a2a96a32bf4201865110ee13ac05687eb018618c40d384c509f61a8c24683d3021a014c291826d0bca20ac26688b3108a21840f38b2704a12d3e08c805f0f6e0ebc5a6c75d0e352c7e4e1898513b6275458f4b4b86061e0a5a4c42501ed2d1e59284d0963f16ac2678b1f02d12d160fc8b438e9605fc3518736968322bc3c983ed143e100c328887709d602b43f580c30e95277e4a8836e953b2a744ef82f70be60a5c41b86e5097e2a5c4bd897f137d2cfe45c8acb05a623c609b88f103ed2cf65868844967720ac23b8403167319443a58877018613ac3f580ac966f22c4457874b01861fac05684eb10ee19442018a1f14860fb42818793166b159c599c96508652cc64308a37165f13343368236965b21dc27580ad0fd62cae061874a96532bd43d7854710c9286617085b7068a1334415866d0bca2862593c96912da235a592c6c310592c8e18f839a96431f741864b1f905a1b0c4534b1d88fa127258dc29916331b0c0d04b178b3e0c0c0084b158606227a589c96f1166211251bc8cd119e152c42285e5146d2c4641584cc961f28a423b840302c92c3643081e6945705943b1815114552c2e1d48281141e2c2613a832e960f2bfc3314b05840e09d419783bf09aa1dd2581c4090a520ea2580c1a7011a1c6c3ae864b10e62104242850b14720fcc17a83cf06be14641fe85df0cce03ac1284aff91021762507ca0f02812846508808095fb1c845154a29812628a2513c77f144d2bee03c881295f315f41354af78d760ffa57ac0d30ebd2bce25b819895e30ca40134aef88e60532576c7cf0a692bae108866a95d30ecc0484ae7904e163a572c2870dad2b8e20c80ee95c30cfc01b4adf90be16d256ec2b50e052b6e225811e95b31e9c27f4ad783ca18da56ac37900c12b4e250818895a30c5c0094acf912617aa566c2e90e4d2b2e3ec85429593088c33e4ac782a6286a562c7d514352b0e29d8a1a9583086c50d4abf8ce6286a55ec5cf0c592aee2e783729573286c1c985509397272c50d4ab7896a286a55ac02514352ace4448a1a95630b7450d4aaf8e3a286a556c14b14352aae1298a1a9553286c3528a1c954f286c0c28a1c954b286c18a8a1c9547) (ReplayFast.packedGroup 6 0x2b428c87eb07fa030c2ef866701d6315427d87a312ca259c351869f08662114246856707a6043402985230f7609b417c8a2d081e29ec26688610a06169445c8879086e0e7c02686ef15a228ea5f5c469040e09d4586808d0e361d7432588730eea28bc1f982f502ca2974498895317d62f243a589c1138a270c48889fd05622ed44208b0106be121427d851917622ecc51e86a307fa19dc204857f02be12342ef88870d9a28541e9820f127a2a44086805317fa21fc5b585db032e021c34f84b90f462cb459b82f90b4a103c45c8c65136e26d456d83110bee0604317805f17721e64302827d0a5e19c407487dd104931966338c3a96d72c34046871b0eba192c439895317d627f41588841090a28f44e28bc9176219dc3668bb3081228543a58b0109f61a8c24683d3021a014c5fe816511622a2449e8469040e15fc52e89c1138624445b58b0d011a1c6c3ae864b10e6254c5f589fd056221042428a3d138a2f245d886770d9a2ecc2048a150e962c0427d86a3091a0f4c086805317fa21fc4b3896502be11a4103857f02ca2704632869f0f462cec0618a2716a631145378a8314ea2a0462b4c45961a023438d875d0c9621cc4a98beb13fa0ac44e28bc9108212145d886770d9a2ecc2048a150e962c0427d86a3091a0f4c086805317fa270c0b289c118ca1a7c3d18b370b4a22e42078a89127a2d541ba8a3904a20cf423482070afe29744888c45021e10dc40d839f0c52019c48782790d552dae17c8a2b0f762dac59688770806289c3d184eb14861a7c05685a518be1cdc45c8a3f009e10d4150881b041218a41b0890f0d8a1c32633c73314ca05f4525846b04b928fe43f896712ca057c4fe895314de29f453f8a7318af021c0bf868d04c212e42e685b3098e0ec43348837078a08bc2568883083a20c44d04c65938a2c34046871b0eba192c4398bc912a62fac4fe82b1108212145d886770d9a2c0427d874b0d4612341e9810d00a62ecc2048a1517fa22cc4588a89127a2d541ba8a3904a20cf423482070afe297453d8c6518892ff60b288b1151224f452e89c11222311c6248a1f0d3e100c0cb87bb05f229ec20788b310f231964e08911021e10dc631881b073e18a4377890f01be072259ac81b0c52243a521ca1f1486311c2818b3498c71e5c21b8277073e07cc37781c9009e23cc47388de98c313bc21b4bff886e13bc3774a3b950e27044e189110e1a1f142734b0d8e96069c27d86a3091a0f4c08680530a4605941368b55138227144e1891113fa254c5f88b0d14761a7c17c8409150e29ec5e48c51142a0ac43ba8bff12d209442628631166e030c2d287eb117202b427588770ca2100c62f8c61186223845298c6309ce013c6328959054606fc3e086e697ff2ffc5fe81a709f62dfc07988b3108a2c3417c8a7b11fe2a1c5a088d70c62079c6268035098a21842d2858d04a2133462b847113c212cc03b85c9053a1f9451f860b0cee1b340cb804f0dde0e7c21b840f10f128ee3a581a709f61a8c24683d3021a014c29189fd04da28ec4e0874b16aa2fc434f8b0d05f229ec54389c3122225a412884c50c622cdc06185a50fd622e405684eb10ee19442018c5f18c6139c6328437073e01343e2870c94772d0451d8631056200d4262858d04a211c425980770b920a745fb87e4988b163423884b300ee172414e87e50eea23fc4e2891110f213b4578840f0b1209fc56986cd010e19dc1308bb10c16121451f884102be12e4439864b0eba1c6c1d7805f188a09f430080e9044e162a632c8ff1222020c2764c63917223fc4e189110dde0a841cf8209086e0d84276865d0e19318645c8a7b11fe2a1c4e089c312221d8427386ef05420e7c104843706c213b432e870c98bf0fbc1bf8c3098bb1bac4394c5b8c961d7262cc8ff039d315e1f7837f14592dd65ba8280969b02343258b4c98ab28ec3a5826d0a46014c08683d3091a1a8c27d80eb04a130de2d0835f0a320ff42ef866713fa22d412880eb02ca13ec5a08631098a023438d875d0c9621cc42082b1147630dc3a54c5395c6273c4e8826e98a3252c4a68a14989f10345328586989b048c45983451089312e28583f305ea029c0e3813504d2008c29887770da2199c12885df14720ff424285190b420d7a624cb010f462d040b24c4787da22bc3c94c45810e10a425c88fc98872be4383840711f92c165828c41944a2c1a61fc63f06c130f626281e0987724c452d8879021e206c3aa85f5149629ac3994c3985c2266c4ca882b0cda17945104a33881224ac496894b129a28cc50a857f0482021c5478172986f1a8c136848d16cf2d9c2914c3595be21b44ba84dc98671d846124a2d85c220ac33685e5145930c623b8afd145228b25ddc281177628e2584ca3316120a0251ac9691682059251bc99d133626541708a37046e22cc3368a351089285e4fe89fb141f081c5078aff142d2d7e0618b5e985f2d543a54c2d884a0c4a615ca2908ee100c0b248fd87ae2a9c3f648f595b22a1c47a88fd09cd309656c8a87184930a6363855901c5309e57a89f3045a200c4324c258ea229f42734c23959e038a610c7a30d3d307e103857e983b27344e781c09837083c3e485df01d60ff41288519148a0d7a60cc297114a278a60bc13b1029305656c89cb065a12225bec3030e752f7e443832717be))) (q (ReplayFast.packedGroup 6 0x325e572836a992b2bb42294c9395da1eb2648caed0255323e565870c991b2b542634c8b959e1b1a644caf908cd321e57c8694990b2ba41564c83959e01d2575caeb0eb1320657580c898ff2bac0ca4c7d95be0d5263dcadf10d931e656f81c098ef2b7c0224c4995be137245ac8b507d528c657c887c988f2bec2ba4a1f95f2153a4c6caf901692fa656780e2941f2b3c13d4c0b95f20b42508cadf072130c656f880c96b32bd40624bdf95ea12a260dcacb03ed2c0657a86aa948724c43994b7f95961ee25c8c8e30e5528e6565845e92e32b2c28d4975959604da626cadf0c29314657a803a94472b2c0b44c3992a6220a615ca871855288656c8a20966324a45984a3395d228ca60ecadf18392aa65748aa891fb2be447e4a4b94b6292a4efca8913bd313e5678c4e967f249c59f4c5795d224ac49682fb14ae124a63acaf50579286647f8a8110f12cde08c87b70eb931a6212852498572b6402781fb09cd28b65fb84cd145a09b40b24b8d95aa1b5251bcad5082d23465af86310e96069c26284fb11a21a8c0f3848d146e0f4c5c6816498d7074c02b8a4f18d630a438a825f0d5e2ccc5df8b2d170e214c6388a4f03a630a457688b3185631a42818b370c62059450c899d133e27544eb89d90e9631d44228c5710c20bfc266868f18721bcc13683670a4604ec0298815021a288c1e980f3091a314462686a304a2235c27d844912ea25c40758a390d3e199c02f85df064e0ff431785190f32138c5e98b910885286652781d318522bb44298c71185631a459b816511b222cc1588a19177e23340798b7f08921a7c62b82ff0d1e1bcc1b3813b102a223429c8675046d28666288a19165a2e1c5df8b370c620944262808d14860594201811303a6293c52d8b01183603ac5ef8b5900be199c31785df0f320ff428c874b06be138c1e7844318620bd413a8a1107e6021c5ad8c0b13822ad45688821159a283c2df8ab5139625444fb83e9157e2fa2507ca0f08c206b43b48c15061a042c2aa838d095e2b9c4c6849698171a7c22486a3091a0f4c08680530f760be448a887915e2068c20786cd138a310c5a58c0a943313ec3d1869f14322ccc0b285031166259c4228861099a23343a586a3091a0f4c08680530a4609b4170866d0cea08da58acb150e75286650c826d0a46014c08683d3091a1a8c3a54b37966e0592615c113077a233411b8c2b02aa1a7a63ac74b034e131427d82510d4605945fb848d099a0f4c5c68c389837317c60d81a697e30c0c3344c2b977e2d545968b871856194443b84eb015a1fac4e188d914b611245f88c75143e28e43d180c30e95287e02f8501143e1e8c0b2874b0d46123439b83d3021a014c2918c4704da2eec48a887905c205fc33684cd17ee094407586670bbe0c9c1fe862f0a32138c2218a3115e231246188b59081e2844366808713e61c1c13982bd169623f2518c2b1133e28c250fc0c30e9528e662f820f0bbe0ff428c835f0b4212143e48c1b01d609445b18a38988f140417c8c470f76287c201816498eb2cb420f82a500be18bc639c327041d31c63b08917184931be0f78261142931b6221875d0c36192a635ca5b118200345254c6983a6293c2d284a7104223dc31385a5117224643864a3f95c6035a599c56704b222c45998c46982f1a3c3798367182d317e0118b2d84d2285e09a8a2f838e2e1e5c380a705ea28bc13a8a1707e62cb42854c57989615743a54b5596aa1d2a622c2f5079d2d7e3a58b5f161d2cee2e48bb980ee31962598a4788e230be2c68b5196a20dd46174c4b82362efe5df8c4b1762291a596cbb105612efe5b18c4a96a300d4318833d16a12d065a08631098a25bc1284b1382ca259c5894b4182ca259c5a04b51946a0942468cb2704a1290e4688a4296d72dac5df8b5096d725b41284c3382ca2594589cc470806287a5a8c16512ca2d025f8cbf102c92eee48a88ff0fa629d42764bf995f208fa5fbcb2703ce25bc43088b31089285633a8a350c6200d42c68471096601dc2e48995142a0ac414e87e517ee10245fc88530eea283c13a8bbb090a2104439864b0eba1c6c04681a709f6263c59381e712de1d2c0b28b7f16a203cc2a58c4d162621842108a350f4630cc34f4bfd92d2311c50f840302c92bfe547825f08cd30ce41883bd0d1a16944918c3297f32fe41ce4a15931e252c1d48a350c6200d42c68471096601dc2e4894d0e96198c50a8aff0fca14a42048bf6942b26544c886eb053a21cc158864b11b205943ae854b0e3602345a84a2f87e628bc3ba4a3d8aba0bfa5d8c94d12962c125dacafb0c9128a65148236947725f44bf850c98cf24c452d8a6718cd288654380d5122e072257ecc2b02ca100c23b8afd1056152c51388cd0d1a165c11b4b0f82ca266c4ca8403161e2bf45104a31946e28c262ac35707e12ece48b8a870e2e0d5c35581c9182330441c04b5381862d4a618c775160213541df832f05012cc647081be94330b841db80f31432311c12c85030246235c4b5899313322cc44224c5192de313459348dd94f62e2a5f5c92f12562504245844e961b21842814911938227144e189110e962c34046871b0eba192c43986eb0fca064403582810eea00f452e816517d6234c46c88db11ba3144618840908062fdc5d9888f0ca20944242809910ee168436684eb06be) (q (ReplayFast.packedGroup 6 0x35e45974de99232214c3138de7991e1f146c24de596f632cc6b68de515ce2cda6f2cb7b196635b40068b369bc335e46f04de3981a35dc4668a289bc3289c67d8ddf919a2e7a59dcc5d1676316c65988d09bbb1dcc6ce4ddb8a82277a6ecca951b392b9e4608a57198d2fee2348bfa995b32b460083d515cd375e5958b5c9bab32cc6e44dd390a611a46a18b03183e007c5458cee95d71b245754dd197022fdc6de888d11a635d44c78dc09b6736cc5e14dcf9af223644698dcc9b7324bc4958db91ad9373667d8a27131e2e7a6e5c8d9181a234c4c78d77145137260d38bc109f6371e5b48db69b8b2fdc67b4dc391a628a46de88d91ae62cbc5fb8b81173e13ec5b44dc19b7a23646b98cfb19fa2e7c5fb8b67170236ea6dfc94d1296307c5ea89f9160d25ae5f18bd716ce23644698b111b6b36d45cf4b0d961a25ac2d285b7024525ae4b3896b11ad36f651e8c169b7713ec5eb4db9824a24343d44db791b2234c5164db59af2263c5974db3929a252c2348ba6984b14145658923184a304c3864db1950e2b6419584e6963f2b2c4f98b1e965327c44e28b289487297431f800b148536be52e84ef1142290a6d6ca5f09de183c2e04ab992a2042c40f8ab89b572974408830f148536a652f881109ae17026d3ca5f0b0a01042e04da594ba13dc2fa8a429b47297c27b834d0b8136864a886c308162ae26cfc6c30cf2026a6ceca5d02de290a6cdca5f037217026ccc95101ba2ae26cbc9510b062ae257fca8515fd309e37b89c5184d310e1d5870918852fae32a88c117d536564c48acd05092bde57b85269b2723fc3104d9191fe21e25d2c92f1749363e4958aef0e4936364958aef08f1362e4958aef02ad36264958aef05cd2b7656e8338918f2b3446387469b0f2a1c56c804e9b0b2a1c56c83629b0723fc43c4d8191fe13b26bfca8715b207226beca8715b2139a6bdcad913961222570c9d115c2276c34248cb93a22b844ed822a95cf2b9c46588509493232c5244abd95b6273455e4abb95b6273455d4c4b8e9605fc625855d0bf92d4e3a58b5302fd28f63a58c4b14792db617c8b6d06ce118a515c2f9145602b42754b9f82ca2e7c2a54c0d981a059260bcc1702c935e60b2826d05c135de0b2840308ed35d611b868d0a721082513c2370d1a19b45134c3d846e14e40794c0398060a02603c28105c60a425dcc2b108862ee4420804a988b0ac41f98c449437286c1584b3b96760a741584a478232077c52387b701a1319663281f502312e6e08c8a2f1735285e50b857b03bd2fce0ef8bf3148d2cb6128862f165a0c9c6034c5f84a2017c62f87c901d52d56128869f187a2d525c0c251170203aa6b9c02b0a952eb65d683a8983f307c0434b87970e138c2214d718c36110a639c62f00be2cb46394d6f8c5e017c5a88887075d35b63178887011930be61782db0c5d2ebe02f8baf16a12fd63ba8bf50345284e3ba86cd142613525cacb950ee935ae3ba803d00d52efe3d581a296b72d6c0d14be3977e2f8a487c63f09ea243a525c63f07ea292a6b4c63f054d359e31f83809acb18fc37a4a6d89de0c645364d6389de031c5254d6189de07426afc4ef10cd3576277820c9ab713bc0ee49ff82161bf44ff49e38216126c4f14d59821622b26abc10b0a653556212858b01d1354e212818313c52a5e2128681152d354621280309a9f109415f4d4d884a0ed26a5c42507753526181828301d122d618185651169351e181809f152d237e055870b11bd3516055825d1495350e05588469a8302ac2d4494f90221d144a74d3f9022128c5364d3d90221e7448749df902211044ef4d3b9022116269cc81103d134de40885a69a6b204415149a18932120c4d04d3389320df445a4d318932056454b4d2f8932084a696c4990f9930e618f801d187134ae18f84f313fd34a618f841301d1349e18f86891341349618f86a91169348e18f80ba9a430c7c3f04d1f863e0eb25c8c58505de2e4268ec58503e6237a68dc585103934662c283709a2f16143494d158b0a1132689c4f70616253a688c4f7002a29b2687c4f70a2a237a686c4f703b6277a598c4f70f1a2cc2685c4f70eaa292a684c4f71121341e27b86989a0b13dc11e4d0389ee16ea680c4f7020933fe3468215051533f634683b7084133ee346882b144d2cce42285a5068a048a586c8450b4a2c345994cf98d861e6c4ff4cf78d86003c4f14aab8d861fe455549bf8d8612fc4df4cf58d86166c54b4cf38d86056a678c6c30b6133be37f89de99db045c4ef4ceb8c06277a674c0bd129d339e0bc894e99cb062c5364ce3912a29b2670c2a914d9337e0ec890e99bb10ec4874cdb82062cc266cc42d1661335e3738b3099ab136c5984cd389e22cc2668c7b311bd333e09888de999b116c46f4ccb8d5a292a664c4ab1495331e02b8a4a998b1d5c61c4cc3887e27fa660c08901d132fe0b089a0997b1f8c4d04cbb80c622d265cc257116932de2a28a96996b06443f24cb38e360232658c3e505fd32be1db80f2945721dc5154ae38dd20a5c3448427077a268261dcc67187530a65678c2895ff2be457f48f1959623c25f0cae317c130065748c00995b2ba40014cab95ea2192654caf50c11329e57a85bc994b2bd41a44ca395c609ba650cae30809327e57186be993b2b8c3b24c9b959e208264ccae500a9) (ReplayFast.packedGroup 6 0x69c36f8c209cef22ec60d4e73983a39cc5b38e771ca230747368a3d182e2fdc73a8e6a9cef05545894e759726300c5128b071792214c53e8917185539ce2138dc69cdb394460e8e711cda2d9c2138dc69cdb05545894e71922e2e4c51e8c17111a2f244298bf71ce22bbc7368d871b0a299c5328a7d19d624346698b2f1aea1d840d98d729ce30bf45c98c0312922c1c51e8c171792214c5b18a4506be2bb45fb896f13a625b44e6853d084e371c6938e4316ce0cdc1b28a7d17ae2aa46c384fb15f6069c0288cb3035a316c59b87151ae139be2a08e629cdb2e4c6018949160e28f460b8bc916c62fdc7028a131cd628f460b8a4506be2dec4298bf712de25b47368b6717ae13ec0d38427197a2d246138e63165e31c46b94e6d884e371a735c53d084e390a613cc271ad939865e38d6c9ca330745768e2913c22fdc4e989cd17ba16845e1835f16f60bf429e8155084e370c6e38b671cca28f45898c171c862f5c53e84fb034e32cc62d8a1b13ae27ec4fe8bfb10a6399c5838b03122e361c57d801f00a2307c274861f172e2c645548b370d5e380c72883251cc139a61e08a9319d5399e53e89171855398671489e11cc22f0a732c4271b8e2d9c2d0835f16f6370c4ea8a1b18b632cc0d384fb17ad398e52688c319a539866c38c2b160e300c58181971741397e6c3891d17ae2e2a72ec9fd13f6396e6018e539ca62c2a6e3cbf71cae2c4272cce591336371c50d4e5997ee2c445eb8b671caf2e7c4668dea9cab2f5460f8e5392922c1a721c88d1aea33f44668d72960b245c3b08d849c632c1c5814c1d877a20c433a8995148a0d7c5bd898f1b7a307433a89a5134e265451a8e3117ba286c62d8cb3034e13ec6108b051c7a38cc6574c1d983a391c6578d7916ce2c4c72188531c8939464e789cd18fa107c6244e4f9282185c5ab4e4d963631e2725c0ed12e1392671489e11b66390a723c98f132a29141af8b7b1b7a238451a8e3d1c8e308458981a716ce32cc5168c5b1c5a286c3138bdd17922e4a60ec98f132a29141af8b7b1b7a30745fb8cfd19fe35e471e8b671c8e2c4a60ec88d147a305a722c98f18e235cc51e8c169c8f2fdc7238d7916ce390c3138e4509f62f5a723ccfd132a391c53e8917132a29141af8b7b0c4e214c7168d7d1c821f1427d8b7f183a069a723cbc917262f7450d8c5b1966069c27d8e4118e2304c7164e45932a29141af8b7b131e069c6b68a3d117a305c7158d729c8726545e48b9317ae2f7427d8a1b169b2d340d34c1d917a35b26dece2913c22fdc46c8dbd12d637046d98d7314fa189c4298caf1c7a248c6be87c512e12c1671f8e4091ab2d9c6bc4e41931e2fdc5888b9f17ae2d9a71fc9231c5227845e18bf717ae2d9c6bc8cfd14fa38b431385cb0c3a2f2469b8c2b1b0e2f2c5f78197174238fc5a38c269c632654522835f16f6263c5768bf713a627345c98a3d1792305c3138853111a38c40d38cb318b6390471881a719662e4c5e48853132a29141af88e115da274c4e688d516ce2c4c53e8b710d5e2cdc554876f1a9638fc50989251856361c0cb8b049c8333f467f8d791ae638f45b38b131246390471e8b931792189c6a58e351c7e2e6459f8a129c831dbc2748aa9166e39045cc83f902862cfc6b88a130dee38e453d8b6c9c8325a43cc8e41043202546978ba9183939064918995148a0d7c4e889cd0db62f1c4fb88bd142a2dfc47d84151b0a2f6457d877b00a138fe4e889cd13e61bdc36d4b7194fa32cc62d8a3d17262654522835f16f62bb44e98b990f3238d43b78b7104be1c546b88e39123a2db271ec96f164e38ee4598b329c7313a45e488530bce30ac6c38afb00a206b450a8b0713ee307c55f8d9691ab189c4b78b271af228b465788d51c5a2cca71bc00d15cd38d63cc8e2e9c6328d427d8e31184138ce6bc8bd716cd38c64708bf717262f5c5e48b6710a635e45168c7119f938be5cb8d4d12d2307654c8c1c9bab29141af8a3518ca2cdc6ea8a1a9c5b246407689709c5724640768b7e9c5328d462e8b3b18b637525fac48b198d278665a89e117e9389e64d8e259aba1bba711c4a50e1e0142710c999132e33d270dca250a15385e490892516262e2a70ccc450a162e4c5e48167118238645298cc69c3323044598c450a16244c5c98bc902ce38645488d9d01ce284c6018949160e2d6c41e86cb16ea12e42c48af11512385c52e89b7148a09846638a4f1c36329c7108ae51c3d388670d8ca70d2228f45868b6d1af2387270dc78316fa386c47e4e1f8c4e246466e86c512e938766f5883119f9386e14a861119f62e6c6bb8b811b762e2a70ccb9317921cf44898b0b160a27c4509891b0caa039c62a4e17988a142c5c98bc90fd22b9a70ac4611af5384e4c98991152d384646988d9173e28a2707c32b1afd2c4e5f18bd698672ff46198b1319e938364c68b4b18e9382e6bb8c0d19f6263c3fe8a289c132bec7028a13138a381e2a38caa9c0b1c5c0cb8c409c072ebc62d85a114360d7c4688b7b1731380641887851bff2e7c5144b4f894a1e641278c7915521b245b04b9d9aee30344c78a28945f28bc0c085f717392d465a8800d09162d3a6e6cd791b9937f653d8d809bf72f0c5ca4df99b0237de32e8c8e995b2a4c6564df594fa2fa26f9cc8f1be319746f7ca7b1b0137b645c8c8e9bd7)))) (q (q (ReplayFast.packedGroup 6 0x248c45d8cd31b0e30ac4ac8c409d133a245b64ca197262f243138b63148a0d7c57289cf13a20b4c1388c8f14262f645648ca09cf339e473e888d187a3a3c70e815517c638d270ece7d111a39e461e8e8f1c3a2f742d0835f16f628642138dc29433286470e8bdd17ee39e46f58b671436316c65981a709f62f5a71ace7917ee37ac5eb8b66943339f45fb8e79165e266c6b98deb16ce38a44f08bc31cda214c4468c3d1d1e14f46388d749d2301446dbcb250c3d387673e888d1cf230f47478bf71ce239d429e8d749bdb2f345544e799cf20ef46f64e799cf20ef47474e79995e35e45b3867516253a3e5fb8c1d1bda38f47478deb16ce39e470e8bdd1d1e2bb46598c5b1cb22f8c637ccb318b616841af8b7b15ca1b7c3eb832d1b86286c4ea89d700a213a46a58e2f1cc208147014e1d9cfa2fdc7478deb16ce2d8c5eb8b1309f6069c613ccb3148a0d7c5bd8ae515da2fdc4b7896d0dbe1f5c65e8e431a9638bc5cc82050d5e35b473084a5166d3a3e7478a35184e2e4c4ca8a4506be2dec4d38ae515da274c4e68cb31c3a32cc62d8995148a0d7c5bd89a715ca2bb45fb89d3139a081406c8b9917b220c433a8e2f16261dbc2748b67155235e459b8cfd04be1c545ba8c6f1ae138767308219012a2ea45de8aa9166e34bc4ca8a4506be2dec5768bf7139e27344b488310cea2c4c5b38d791c3a1abc6db8b98984f069c33a8c209d1f28d47478bdd132a2fdc6598c5b143619d44b54e8f834e19d46104dd18432374404a4e8d975231226f6ce7d111a37b47468c3c9bdb2fdc6f68deb1d1e309c71489e117862fdc6f68deb16ce39b45978e3d183a2b945768e91147a309c5ee85a106be2dec5768c1d1c7a38e46b689af1352266c6598c5b1c5227845e18bf71bda37ac5b38e6d10a6248c73e888d15ca1e146ba8a7d1b0e2bec50c8b991c6a01bc2748a4100a235c42528715166d3a466598c5b17ba16841af8b7b10a639f46b98dc31d0a286c4ea89d7160a398457d8b250c3e0142747c1a709f62f5c5b34e8d9cfa32bc6bc8b671c92214c44688311c8a33fa63fc7171bab065c7184e39935626bc6598bdd0b420d7c5bd8ae5139e27444e68969040a036471c8b98984f38a44f08bc317ee37b46f58b671cda2cbc71e8c1d15ca2f5c27d81a713fe2d8c5fb8deb16ce2f5c27d81a7148a0d7c4918c1d15da39cc702c9af135a2d8c522835f16f62fdc6f58b6717ae13ec0d38b93180638a44f08bc31cda214c73e888d0f0a35d453e8c2b1b0e36c45838afb1c0a312c5128a13003e309c1168b75198b2d2406d8cc49ce726ac4d78cb316f62b944e789d1139a25a410280d9173238e65ec8b718f0a327c09e82031ba334bc5d48db7953231e24ffcb63148a0d7c5bd8b931806214c71e8e7d12de25b465e8cbf1ae6352c5a48e851ada398458283e91c0a27fc6138a129bdb37b46598c5b132a29141af8b7b134e28f471e89231c5227845e18c1d15ca2bb44e789d3139a36dc5ee8b931792214c4d3898f1c7a248c73e8c1d17ee20c47288dd117262f24429862718062654522835f16f6248c53e8d871afa30ac7028b071426289400f8b7114fa32cc62d8995148a0d7c5bd892315ca2bb4102831d1ada309c6b88b491c712dc65b88d6d0f8a39ca6e8ccfd1ae61d846be8a7b16d936de50d8db71b662d9c0e9885317ae13ec4188dd114fa28645cc8e2f0ede01bc5548dd504be294438a8dbf193635c45668c7f04e636c46254ded834e13ec5eb8b671c7a248c5fb8d79145a03b44188cfd18e20a8461f8dec9d1727444e68bc7185d3a2653d8d8298df31bc1a180509d0b189c49188bd01da323a740ca65198d28564e789d11426151c5948ca30ef62852730c9d1139a398250cce2913c232cc62d8a1b1b66044c6db83fb14322db25a3cb931792214c6018cb316f62b944e889cd05a608141388a131ada2f645828bc713e62d1c7044e5190a62fdc6bc8a2d18e233f2739c8bd191d307660e8e731ca23a047438e81119a39f46578d791ae62d9c4cd8bd7148a13ec1af81a716f632cc62d8e851966316c73e8e81119a32bc6b9899b148a0d7c5bd8e2913c22f0c6bc8b671cda26bc4d4888d15da274c4e6878519fe1abc18e8b371ae229042b98b191d053a165cc8e731cfa3a044668caf1ae6266c4698a1b17ba2e4c6018e2913c22f0c6bc8b671cda214c0e98a45135e26a44468e5115da1e1467f8a4d14fa326c3fb8d71148201bc717884d1426245c7424e879c5227845e18bf71c7a248c45d8e770c4e187443a8e6d16ce35e46e3894f0f0a33f24a7cd3711a6293453e8b311b0e30ac4ac894e9d0b38146c34e8395522bbc2528e631ad93a0660e8e511ce639f471489e117862fdc6f58b671cda189c4468c3d1cfe38f25d8cbb116c6286a73fc9231172306a73eca3d182d39e60d384fb17ad39467288b67162639cc71489e117862d9c7368e791c7a189c73e89191ced39f67398e2913c230745e18b671cda39e471e862717ee2cbc73dc971147a305c36f80ed1ae532862a38ca09cf3307451e8c17111a32bc61e88cd0dbe35ca51cc61716b125c64b88903147139b671489e1179236cc5c98bd717ba13ec0d38cb318b6286c4fd89fd17f5394660e8a351b6e371c4cd8e51183a39cc6bc8caf1c7a2fdc6f58627123239da728cbc917262f7450d8c5b1966) (q (ReplayFast.packedGroup 6 0x2dec5c98bc903a638d451a8bf7134e20c433a8c211626069c5b38cb31af228b462d8caf19fa38f46e88cb315ca2f745b18a4506be2dec5c98bc913a627341028a1517322dd45428df1166e0d3c5548e2f0edd374673089190b2a2c8c6e888b9194137465cc8e051ba139ee6378bdd17262f243138e7b0cea2c4c5b38d79145a32bc7168e3c9cf731bc5ee8b931792189c73e888d17ee371c5978c3d16ce38f473d8b1299ff371c5b38b130fae390c5278be915022db26f8c1d314a2308a620cbf7131e1b7c6f58b1316cd38161a7845708522cdc6b88b7514a21cc45428a0e98df31bc4c78bdd16c629141af8b7b17262f244298c031c6a39f444687851c0a31046bc8b6717ae13ec0d38cb31be233fc7438e3d15ca248c45d8a2516ea39c45ee8b63148a0d7c5bd8b769ce335b4738892315ca2f745c98bc910a6189c5b18a4506be300c16982711942323c5098bd90f7a1f144f98b731c123612738cb991c3a10a47384e0598de263c5ee8b63148a0d7c5bd8b931792214c3138c031cfa22345fb8deb187a2d9c71e8bd7124613ec7028a25034e2dd45bb8e7e9be32f745c98bc903a629346fa4b779ce608145bb4c6f97ba2e4c5e481130c4e28f473e8bf7162231bc4668d73173e32bc71e88bb1be131be5ee8b93179239f44468bf718de2f745c98bc910a620c47288b6717ae13ec0d389ff1c8a2b946598831134e2f745b18a4506be2dec5c98bc910a6300c71a8923144a2dd450a8e610b2a2c8c5a384011cf22e6416982711426314c5ec4b47812a2ef45728cb317ba2d8c522835f16f62e4c5e481d31cfa2fdc4e989cd1ba22aa45cc8b37168e35cc7418cfc9c8b391471e49ff97ba2e4c5e488531c8a38f448b8bdd17262f2442986271cfa2fdc7258d7319fa29f46be87c512e131be6f58b2f187a2d9c6b98e3d17ae248c27d81a718de2b944ff4c6f97ba2e4c5e486271c95314e2a38c529d0729446fa4a1595ca32cc5b18a4506be2dec4e789cd027e081406c8a1317322f6419284291892028c3748b731646285273ccc5b17ba2e4c5e4885303a62d8c522835f180639f4446842908ae0d3c5ba8d71166e29fc51289231c7a32bc67f8d730e6229445074a2594fe30ac6c38b07003e2892738cdd11cc1391673e888d195e391467f4e359c6a39c473c88e1164f05542138b1316ce371a60eca1b17ae309e62d8c2709f538d671a8e2913c22f0c7388e7911c2233446788d3183a2b945768e7d146a2fdc4b789d3139a2c9c5a68dc71ae62d9c6578e6d166622ec7418cb318de316c5f18e589d07069c4688c2114361f5c62d8e43149a334c5778e831c0638bc6e8876f1d162aa433d8c64969b266c36f8a1b169a3082613ccb3034d38d65ee8b631ce239e447088cd183a39f471a8b6717ae2c4c27d86df034e35cc6138a189c6b2f745b18a4506be2dec7388e7911c2233c60e8ae515da28d44b78b271af2371c65786df0f0a2ccc61088bb034e32cc71a85951ba22c8c5cc8919194128666578e3c9ce339c42d0835f16f6286471489e1178639e447088d3183a2b9457684271cca39ac6e38a7d16ce39b45eb885309f6069c6598c5b1436275c4fd89fd1cce2c1c58189171cde361c7308afb1d2139c650c8e7911c22f747388e751cd739f47358bf6943339e44698a191c5227845e18c1d1bd2234450d88e1034e13ec46a8be11c06233c593896f166632c45728a411cf2234c50c8e2913c22f0c60e8de911a2286c47081a709f623545f08e03119e2c9c4b78b3315ca2bb406c8bf312d2371c5eb8b66948329046bc89a91b8d290645d8b671cda189c0898df19246323c6f88b6c9353286c62d8c2f15da2fdc4d489af0f0a33f47178dd100de3a2c52084a517721c546324969939e27444e68969135e26ac5b84be198b639e447088cf183a2b9471489e112de2c9c59982d3040a09c47418c2f17e62f247368ba116ce27144f985471b8e26bc4d58c5317c23a3c3de48d5995e2f5c46a4de98b420d7c71489e11786233446788d315da39f44b78b271966316c50d899b13aa275c4fd89fd1cba35cc5fd8caf1666379e45d892310a6189c5bd8ae51bce22ec6598ae51c52278409f80d917422f642a38c5316460d940288afb1bd1379e7308b250c3e014457d8de69d0722ec1918a53198d28665ee8e7911c228645ee8b63148a0d7c5bd8b93179239e44668c1d15ca2bb473e888d13a627346598c5b1d0632cc5b18a4506be2dec5c98bc9022628f473c88e1119a233c60e8ae515da39f44e7896f12da273459387851b8e35cc65e8caf172e31a45998923117632845cc8c4915e23a22741cc411ae626a44d78e83135626bc4d48cb318b62f745b18a4506be2dec60e8ae515da39f444689cf13a627444e68e93135632cc5ee8b63148a0d7c5bd8e79183a2b945768923117639cc1698271194235b45098bd90f7a27cc4e285471d1e2f82749ce3d19fe1abc18e8b371ae22904037857318d22c6464f8aa917b212940cd8d6c9d072e64717876f00de29046b88dd11c6a38f467f87151d062cda50cc1a709f62f5c5b38d791b8e1e146204e3599662f745b18a4506be2dec5c98bc91cf230745728aed117639cc6b68e611c3b2bbc2528cd314aa2cda6e8c9cf139a25a46e84e8f96e607f46554c4197262f244298c03119e2fdc4b78b27195e33f45998a4d14fa) (ReplayFast.packedGroup 6 0x299c5328ddb19ad379e53e8d7c9d1719ec52a8b3094ef200c3d78bfa9cef200c3d78e30974f11a40cb8717174d2ff623489251b0e30ac0cb8ba6969b065c38b8bee9c7b247453d8c2a91ab300c096806d1ca53106601856f0a1e394a73ec4d9189131be4f88b27957e36824b5c96b1805371e6e38b429cc7230c731496b8f5e200c7294a3584be29445f44bdd9bde020c6be4cc5883a08b46624e6d9afa38a63e28c8e9b8f2eec5c54e6b92322fde0768c8e9c6b38d45fb8e6b149a371c71489e1178639b40e98bdd146a05546fa896a9b8f2fdc51a88e116ce109c6e34e6b97ee23847358a3497bb2f745c98bc903a62fdc4708a351c6a39ac5938a4d14fa308a6bac06d025a0b0472a4bf797ee35d46f58b671c5227845e18e6d10a628d47358c6f02aa25ac73e8b2f084e31c46b94d75877a28d2637cc6f146a39f44468bf71aea0ef451a4d75965e35d42138a3517ba2e4c5e488531cfa35cc6388b269c97245c53e8d8698df14f451ace35146a2fdc6378e4b11a631044cd8a1b18b632cc0d384fb11aa2f5c71e8b67117624646bc8b4d0f0a31025a6ccfd169a29346fa87c7129e197a620ce4b11c223344698c4118de38d473e8e2913c22fdc5888bfd16ba35cc5cf8caf16ce38f445d8919178639b431381d31cee2b9453b87d718de25ac73e8e4b119a35cc6578e3d12322fdc5888b9f16ce38a44f08bc31cda189c73b8c6f0a2e3a2c4698c5b1436379c4684e8b9966069c27d8bd694ef390c5268be919a637d46478a6f14ee2bbc4b58ac90f96270474585a106be2dec4e789d118b62f6450d89d711a2327c5e88e609d1732cc74581a7043213ec5f28b451829392e72586df18de30f471e89191cfa38a44f08bf7145a37ac5978b671ae603b45e18db71cd928b633a8e4a9b6f189c45c8c8e9c9731bc61e8e3d123239f44468e2913c22fdc4b58e4b131e37ac5b38bc31cda189c42987851aea29f46be87c51172323a725ce4b18de25ac2d0835f16f639f44468e2913c22fdc6db8c6f12d630f471e89191cfa2fdc4188a2d16ce392460e862710a635cc67e8a7d1afa1f1445c8c8e9b6f37ac5978dc316ce35cc5e18e6d10a631c46ba8c4116ce38a44f08bc31cda214c5828afb15ca31bc2d0835f16f6145c6db8a1b18b632cc0d384fb17ad36de4ea89d711a201446db8e60945b2fdc6bc8a2d19fa03b43b088b91849381e4f98e069c9731bc61e8e3d1c5227845fb8e4b131e37ac5b38bc31cf639b2725cc6f187a38f448c8e7d1c5227845fb8e4b18de25ac61e8e3d0b420d7c5bd8995134e26944188dbd1c8e286c62d8cb3034e13ec71f8e409c9737ac5978b671ae62f0c73686271c95310662086df1882309c4698c6f1336286c62d8cb3034e13ec5eb8b671af2238446a8e3d118638d45fb896b1d0e2b9406c820517e6380c3c28cfd12d2293453e834f17d2319432f867b1661398e52a867b19a5310661388c311c223346378e7d1c5227845fb8b111ae62e7c6578b671c7a2f0c7368c41184e23345fb8b11173e2d9c71489e1178639b40e98e7d1ae632bc71e88e118de38d47438e6316ce38a44f08bc31cda145c6f381a709f62f5a731ce43149a37d2620c96b18821f5c7218a4d1cc61cb46634c41919a2fdc5888b9f16ce38a44f08bc31cda189c48c8e769bcf234c2d0835f1966316c50d89d513ae39746f34c27984e31045fb8c27131e37ac5b38e2913c22f0c7368c6f176230f471e85a106be2dec71a8e7d111a23e410287851aea29f45eb84fb034e32cc5cc8e39069e37c459b48f992462fdc4c78deb16ce38a44f08bc31cda189c45e8c1a984f31bc61e8e3d117a38d473e8e2913c22fdc6138c6f187a38f473e8e2913c22fdc47c8bc31cda3a1471489e1178639b40e98e351cfa2fdc4188c1d1ae633f45278df49d0b2cbc7428d7291f3248c45e8e3517ee2d9c6bc8deb145a20c467e88f914fa23ec47b8d7d1c4a313a47ccc8f184a013447c8d5d189d309e4b586751bd62cbc5b38d73178639b431381d30fae390c62788f71232323a60ec995183939666098b0492d728d45fb8be3184225ac0d38cb318b6286c4ca8e5897632ec46138bd6987b39f44468caf187a35e44ca898f16ce35cc60ec8d9183931be6378cff13a627347398e3d12de1b7c5ee8b63148a0d7c5c98bc9146a30840d38b7b1ada32cc4d589af123222ec5728627139e274470e8e610b2a323c59187cb165125be4e68c6f19fe274c7398e3d11762b9447088cd17ba2d8c522835f16f62e4c5e48bf7162225bc4b68b9f197a2d9c6a58bd709f6069c6598d6d1c3a3982594cc9f17b139be3c48b369ce7233473e8caf11aa35cc36f8be2939b274c5728cff11c231bc5ee8b63148a0d7c5c98bc91cfa2fdc4b7896d139a38f406c813f142639cc36f87d7065a32f465f8e431692398c7378aef0cf62c2c59489f115722b1c5234e7393a631bc67f89cd1c7a08144708bdd16c629141af8b7b17262f2451a8bf718422c4c0d38b6719662e646bc8dc71ce61e141a78cfd166e19ec73149cd919a39f465788d51ae61b7c5f149d399fe2f745c98bc90c4e274c45d89191835274e67f88cd18de39f471e8caf11aa35cc36f8be29ba3293c4608bf49cf7246431388b9183533fe6378bdd17262f240e98a3d1c6a39f45fb8c4119fe2f746378c411cf62b945b18a4506be))) (q (q (ReplayFast.packedGroup 6 0x30f46bd4bcf97d21fdc64d4e5189f62da46f04df99232043c43a8df89c0339cc6598c5b0b4230bc50d835f16f62e0427d8bd716ce373c1af8b7b170213ec5eb8b671c0136c65b08c849c0323644698e00985f2b442d08c2f1ce632cc62d8e271b6239444698a1b179e0d7c45f8b7b1702293c0aa8c21122e37d43e3894f0cbd380e5888aeb11a623345eb8a1b16ce266c5cf48cf922a360a724c9151c912f3e4cf899d119a0d7c5bd8b8109f62f5c5b3899b173e2c4447b88d713b627644eb89d5179e1abc5688a4f02aa308453e8bb91c0a233c32f4e519b6216841af8b7b170213ec7398cb318b6389c7288c211c06245c53e8a87149e296c459899513362c3c5148bd716ce2e7c6388761054210d43778ca11aca36b46888e791715380e50d8bd716ce0ef42138e1095d7305450d88d917ae2d9c6da4c15932a2da46f54e5182aa36c24facdc51c2226644cb89f49b8b264c4c889f591ee235a5e7caed0d7a26144e18cb318b60d7c5bd8b990a0210e45118bcf0bf6229c0088715171e2c945d48d71099e1b244fa8c8118ee279c6e24db18b420d7c5bd8b8109f636c45eb8e731966316c4698a1b161e23345b3899b173e2c445868a19171536c62d0835f16f62e0427d8a4f14b622bc7398cb318b6389c6d885a106be2dec5c084fb1ce632cc62d8e51182a286a6d8cc21150e29f448b8db1132a266c5148bd716ce37ac5cf8b0d117227fa6d8ca1b11b22f5c5b38db5161a141445c8ba317d2326c3fb8db1191e1f143628de70542292c49d890e9b63245c2e5861d1a3234dc6d888c69cdb245c31388531cd92e8e48b87c70a5a34dc61f8e6c9b6b36d45884c158dbe0d7c5bd86751b8539165408915149e296c45988af03a6044c64d8be91b062eec3fb88c70f3e18ac6d48e79126e34444858cc69ca327045278cb318b60d7c5bd8995133626744cf89d713b22c3c5148b5d17ae2d9c5c58b9f1bd6245454088f7161a235c62988b9094e187443a804d1ca234d46858d5d16862d147228c2919362ab45cc8aed0fee2b3460a8d7117462baa713cdf114362ce45874c15913e3052629c919117203b42538c8e97ef246445c8bf69ce739cc7138c529c0b22bc3fe8a7d149a23346fa8c9b0fee1abc46388cf0c55389e5e08b2b16ba35dc5888b4111ee389c5868a2516d6235c1cb88bf149a234c6178a2b150238145e08b2b16ba35dc5888e27161a03e45124e0596aa1ff45ff8b5306760b547028e0317ba25b446748b581be2cd25dcca4d122e1ff445f8a45054217dc525495d8ac234425eec915021e10d45ee48cf917e296c46789291a122cc46c4895d1b6f368c6884e05930a270c21c8501144617ec4538d2113a638145928ae11b6e27d467b4db7917e1e042678adb15de36da4e9c87f13a5389e5e08b2b143228aa64acc95126e28c250cc9190ad222fc52d8a4d125228645dd810f1a6a342c30e8c8f0d8a24ec59a4a19950224642b488bf115e29344668e83191e19746c087971a6a34643e38b469d07293446685cb009a34646ae8b4698a72f046294d95946e2e340458d9498a7314c4c78a291aee38e45ae4c539ce628546298e83139a2dac5a08a1511ee235c6eb8df1143214047018e27122e29f463882a11aca16246c14e27981a2cac5ae4a19985e261c6f888d115a22ffc5a982d51432245c53e86bd1386293c63887611c4a0a8471387f71aca2b345dc8d83116a16247014a19981a2cac5ae4e8396aa025c6eb4c53961a314c45c8919094e39ac30e88751a6a293c68589cd150224dc6c14c53981a2cac5ae4b4f869e2d3a73cc9351b052d1e5f48c9b0fee231a722ca811b061d6c61449ff81da1d846124e5195022eec2438d350f8e326a650c751090e389a45ac4390d92288c45a80109c4b29f46388e251851389e53e8e271af939ce7398a251c1232845e08dd7142a0a3c5864bff94f624545dd8bff1b6139fe581801f183d38265e08a47948e33ea650ce73144a39cc5e08ca10b2e375a5bbc5b305aa25bc6ab8cba9ce322ec48c8c8f0d8a294c52d89291a122cc44b68b3512be3622512c8cd17822ca24b7c5b312dd38b652b896c9b3f297c6cf4e0581ca07fc6924dd79bae313a650cb551782273445c8e1d07de30345958b5c9c5f2ce46274a159622291e6eb8d7696532ce460649cd965628aa55cca5705f6331a739cbc11ce62ae45958b5d139a134c5944ab9931e313c71c8b5c92db0bec6854bb18da62ec2594c8bb16aa0dfc5e08e1d165628aa70ec9191be61f140418c8f1bfa318402649af82922f2a522ca731b6125be16a8b8c9be722e453d89191afa0a846b28c3f1be539ce5e08e8516562d740d989cd9aee33ea4e9c27d1a4933fe4f98c74989f35dc51448f791662cf2742cbc1161a2c445958b5d1aed2c364598b0c9be32ce46e54c2f8b420d7c5bd8c2f1ada316c4688a1b1b962d745e08b2a9c732f0459548f995a238d25d8c27112e92b9e0068ae698cb2f644b4c6d312e92fce4268b989d0f1b2c613c9451b39390658c8aa89c7f23fc0898cdd033e3602723caa1171936f648a89a58b1230ea73dca8112420e9c6c14c1d95023602724ca830cc2360a6dbca4b19b128b669c861c9b330fa46cc4c3d981e31d2730ca6301aa037c59a895f17dd2f4653d8b8a93a3251c67749cf8c3a21d469b8b3114ca361a6edc5411186) (ReplayFast.packedGroup 6 0x35dc67d8bc1165630bc7478a2a9b7335dc627856919f537a64a28cdc948b245c5224e739caa29fc6c38c2b1ce53a0e741853d1bd13a7e48a8a7b0ec235f2478ca2916d22e7a74cc9e918a137a62d0835f16f62e0427d8de91c062c3448c8e27178230bc4608e9907b2189c5d588f1185e16841af8b7b170213ec6f48e03161a3a0c7138bc11d3e3a62478cb99040a122c4788db9198e286c529899514522f5c5b38b9e9d3f13ec7018e9f15be2b4448c8e2709f6230408986270b420d7c5bd896f15a2246471384fb0226189c4ca8597143630846e58bd7171637dc6fe496f9b86286c4ea89d9161e2d745eb8b8b17762b9c6478b4312de19746fe8c209bcb2d0c5ae4e839bd2389c2d0835f16f63a647418de51436372c6e18dc10b420d7c5bd8b8109f62f5c429811315a2025c61089171bce020c74a8b8a9473250448d8a389bcb37a42d0835f16f62e0427d8e031d3e2f5c5878e99185e23047138bc11d0626544ea89d916ce37846e88b99175637945c54c9f86d2327a566c4d9158632126f2c6bd0a02293c08981d306be24545408c1d198e37945698adb15a2326c5f48bcf159a2bb46b88aa90d922c6465c4e839c4e2f0465985a106be2dec5c084fb1c06189c5868e83165216841af8b7b1702265450d88d91b96370427d8bd714822e2a594ca2917ae2d9c6f08c53173d29065688e449bd3316c6598bc1144a375c6f48e09051e316c6598a251cca2c345e08de91c1230bc74c8a4116aa189c4608ad110a624644e68a7b191e2ca46be4de998b632cc7328e991bd22c345128e929bd3316c6598bc10c4e314c6068b2b16b9397e53d8e5e9d333a6429e8de89d333a642d0835f16f62e0427d88e1119a30346f48a4717ae2d9c6f085a106be2dec61788d31676286c5c084fb17ae32d46b58c0713f6389c52988cd12522b440aa8c21175a2e2a523ce9918b632cc5124d5b98c235746ad88af1502291a5d6c91714fa230452d88af1d3636dc5ff8bcf193630ac6f388c7175a037c27c8947121d3a267448bba9d4724544d24ea1928e34f274fc5a106be2dec6e28dc3143626744cf8e9d91ee235a74ccde90a7a37a42d0835f16f63a641de8dc29d3337a474c8cb318b6389c2d0835f16f62e0427d8a1b132a2c3c5148bd716ce2e7c6f0815518422a1c53e891718e236dc5c54e75949e230473a4db7854235945dd8db69d37293c460852d0622292a74aca7d123a360274ccde91d323a526d7cdaf00cd3a665e0828f1bad3a5e35e8a229d2b38247498de895932e5c63b4e939782375c5278c2f1182025c5aa8e9305420c445254e9398e22ce46064db7949e296c45982a1086a359473c8db69bd337a47498cb318b616841af8b7b170213ec7018b0d1d0624645298c2f11862b24102848b1a1621d45688c1a9593234c6598c5b1436267c4ce88cd0b420d7c5bd8b8109f6380c47b88d7181a2b442d0835f16f62e0427d8bd716ba30bc5c589190b420d7c5bd8b99024232cc62d8e2711a6286c27d88c30fae308453d8bff168616cc16a88fb1836323c5728ac89d2728946f448fb94a6230c469887511f615045984e83985e233462d85a106be2dec5c084fb1c062c345eb8b6711c237846068e8f17152dde5578b769d1f24645298a5b118624a42b48a811d1e2a04457861d1d0634d45dd4e8f991e19743628d8119bf337c744cd0b021d37a66f48cb318b616841af8b7b170213ec7018b0d1d1223642d0835f16f62e0427d8bd716ce2e7c6e18e8f106233ea744cde91966316c2d0835f16f62e0427d8c2f143626545148bd716ce2e7c7448cb318b616841af8b7b170213ec7018b0d1c4e3a4c6598c5b0b420d7c5bd8b8109f6380c5868c2f1182389c30e88751a6e1f5c6108be114ca0c446854e9399621f5c6104e899966316c50d8995145213ec5eb8b67173e37846598c5b09f6380c5868a4f1182314c43a83111a153a3e65988d915a216841af8c2f118224645278c5b16f62e044578e270622342c21a865f0c5619d46108a7d148a2d1a523cbbb168d25be2d98ab319662cdc54d8b7b173204843c48c8302660b2458c8d57190a2a8c5a2896e9bd337a45238bc1161a29045aa89a9139923ee2e5861d1a6e30ac5f749a5891623044a289a4965323ec5944b719182003452b8d0a9353304c6068b2b16b925a648c80d912d129062cb8dd699630fbc5fb4be192321d841f78d7c982729ec48c876107de35f46098bf69bd32f0450a4a479782291c7328b0d1bd22d745e08b2a9bd330bc7338c0c9ceb122c5254e9197822caa66fc9191836323c178865d19be31846c04e679182293c62988750622342a732cbc11429358e6b18cde91e322f410288f092db251c66e4bdd96e63142650cc8f11f635f2739c01f1c6130166028caa9c0329d47004e77929a252c73b4c05981e35ea6f9cc051be538063e98c58985f30bc29e8e011ce632cc62d8995133616841af8b7b170213ec7018bd716ce389c5868ca10fae30ba650cc21180a2c3445c8bd7161e38745c54c0587de0dfc6ff4d9595b6331a699c9f3079631425d8c9191761319648c8ae508ca3192564c9db13ae2b243698bd901ca34cc09e8c9e9ca3187469a887514b636046c1819f126624dc69e8a691a1530be2d0835f16f630bc7008b81132a266c7284d1f96862d1468f8c051b29253e3088abc987b)) (q (ReplayFast.packedGroup 6 0xcdc20383a5171e320274ccc5d16c623c472e8ba1158630bc5f68bbf13ae275474c8b191706276456189d5190a2a6c60a85bf15a239325c1c9e71ab21e5415280509d33317430f8e5d174224f46178c15178634d408989d713aa3a64578853d170e2f5c27d8c5f0bee367453382a517a639ec5688e5e9d3331742478b6311e239745d08ac317da2efc60a8c87080e1b0429e88da93cf2fe44f3898c970f34d40898b0f133626545b38b8b1bc22a0473d48db927a34d446d84fb18be17dc0738b8714d636725c3c93d1a6a044c58780e71b3a299c73d8b8b170e28f469a81d3161e266c4ca8b8b16da3a646254b8797ae2e1c5c184fa91b734d40898b0f16ba2f5c5a18b8b14ea2bae490840f1b0539ee4908d829d33378444e831d191523de60b8c5d147a30bc5b188f117da2efc60a8bc31cba34d408989fd13f627644ea899f133a266c4ca8cf511ae2a5c6a384d1091e23dc3b7809514362aa45b38adb17ae13ec62f8c371caa2b0c6428aa51536390c74c8ba11cf62db274cc3ab139216ac4f98e99190d30de62e89851a6a276c4ea8a8d1b921b2c5d08c270b5627cc2674c2f982a14f46eecd3511a2266c4ca8ddd1c4e317c63984fb11820c445eb8cc716ce293c6f04e278bee044c48a85891b06299c5328b3b9b3a24346634ddd947a266c4ca8b6d1bc234d45878b8b17ae13ec62f8dd11659327e69a885313fa27ec48b8e729c9b31745e18d3502262d7c4cd89951cbe24946108b1318be2d9c73d8de0924b34d442989fd13f629ec4924e5f947a34d44298b0f13fa27ec4cd899517162db45898de114fa249260ac8f11a6a214c60a8e5f16c623c45f68bbf18ba02c45c088f117da27f44fd89db13ae27546fd8e5d17f6214c39e8c150a0209f47268c9f18ba2d8c4788bed177e397454685011c9a2b6c1278b2d13861af44a28c271bba2bc45d08c7707960f240518b1d16e62cea64fc24f1caa2cb429786bd18ee1ba45cb8b2309d2327c0288a1715f61c1c51c8ba09cbf317427d8bd70a0202c45b18bc317da34d44298b5f161e275c4ea8bbf04fa393456d8ddf18ee2e5c2748bd300a22e2c5688c2115f6397a50dcb111336265472b4d3598ba27f44fd8bfb17852fde4f4850c9b9324f45468ddc9bbf317472e89fd13f62bc429786651caa2e84546893d1b3928e63b38a38982b305c05889d713aa267c4ce899b132a33d446b861f11ee2f4c0288b1115a214f457d8e431c962f8c5898c1516ce377a59dca23137a3142726c9d913aa39345544c5b93e232aa70ac9c11c292e565888dd516ba35da6ebcc451726142a512ca251782375a4f0cb6b1682235c47b8bc11429317662e89e111e22e545f64c17947a305a62ecc5d18b632cc59d8df19b9237c24e6c9cd1bf22dec5c084fb181a2f5c5c549cd9bf22dec5c089cd16f62e0427d8bd7119a19d45c58c4e939b30844e64df996f637e45fb8b7b170234d45bd8b8109f62c4450d88cd17ae2d9c33a8dea94372e7c5eb8b669a6b308450a4df9970213ec7198cfd15a233ec5868df9122a03b445c8c8f0c3a21d469a8a1b14c22994685891511fe24dc49d8d93033e2cd250dc9151ca137565958b81184131f663e87a118ed37e65cf8bd716cd2fde4588b0d14322fdc6fc8b0c97ef22cc69a8d65199e18745868ad117ed37e648a8a811b062b4445c8a4f1bf224dc6854bf59186294c5fa4e69928e39a24e8c94712aa36924d7c4691cfe307c4fc89ae951f307c5478b031cfe0f044e849ab887226144d58a22924b24946158dd51b0d383e5398e0e9d231ac45fd4e8594fe30ac6c3801f17dd328649183ef194123c64788e8513fa3a4450d85a106be2dec5c084fb17ae389c6178c3716ce2bac5688dcb11b6236436f8c2117fe2e2a575c7851b9d23c674885a106be2dec74289fd14362e0427d88d911a623c41de8aea97ff29f448b8a87149e296c74d8bff19362f3c463879f1a3234d46d48e7919c52bae7428e910b420d7c5bd89fd14362e0427d88d911a623c457588311b812bae2d0835f16f63a144fe8e911436234c5c084fb15d62c3446c88f117ae389c6178dcb1716236433a8d5b18413a4662d8cb31cca3a447478427161938f648b8e3c9d1f246462d8cb3178230bc7478b55150e38e4529837f165623ec66f8b389c73316c6598e91131e313c71c8b5c9d1f3a442698c5b19663a444c78e8f189e38e45ae4b39965628aa4b7c96f19f53a4662d8cb31cca3a445868bc1144a375c61788c1051e38245278b3905420c445254b39978228946eb809716aa31c459c8c0c995b0f046564e9198b632cc5e089cd18b632cc5128bc11bae3a4470489a90b2e2d52748cc2f1d222d747338c0c9d0704b45d04e858b420d7c5bd8e851d062e0427d8cb318b6380c6fb8427161937de7418df71d0935c637b8c749bef16841af8b7b170213ec4cd8cb318b6286c5eb8b671b96389c61786df18422e2c46988e31ab61e146e64d5b950e293c2828cdf1ab6013260ec5dd13193a1674284271d0538f653d8a53125223043fe8db71ab638f46be8cdb0106150460e8bef0f2d25be59c8d769bfb293c6634e859d063a1448c8bc1185e37f44948a5316563a3c2698b5506fe23ec66f8a2a9bfb3a0c5e0898f189e2cac5ae4cdf9182246464786c50cba296c53d8cdf1bf923ee47d8a7b14553a3e5e08b2b16ba) (ReplayFast.packedGroup 6 0x33dc63fcba9024231fa5eecc5d15022d8c4788e5d17da34d408989db13aa360c5df8af1081e24dc5d08e45118a230459689c5079627cc0888bdd099d32de4cf899d19ea123c65b8ab913c62b0460e4ab98d8214bc47e4ddd98ba2f0c4fe89fb1bba395455c8e4d182e29944cd8995150223445b38bd709f630dc72185991392317a61bcb81179a34d458688b9198e06045cd84d90bee317a468cbcd1a6a23444cd8995143610a46f08b0d020222e45178cc69c9b317451e8ab914ca27f44fd8bc31bba39545878b8b16da2f5c27d8a1b179a2c3445c8b811a6a331c72682fb0852317a726c611173527267138d3495732ae44e48d35022624546c149c9947a2c3c5c58b6d17ae272427d4a239a6a044c586891f1b052ae651e8bcd157231744fe89fb1786377472a8429179a162462f84fb17ae2d9c50d8a2316192ae65b68a1b161a288e5878a23117234d448f89371266331c5348e3e94472e2c5eb89c909f5377651e8aed179a266c4ca8ddd17ae13ec5118a83150a2db46f08a1b15722c32511ca3d15da37745eb84fb144631745768e4d1785288e5b689c89bb32a0c69a811304fe360a4e4cbcd14362c345768d3503a6266c4ca8ab91bc2293c5c38be8957322e45c08d350dc606ec62f8ab917352e1e69a8627133626542b48c531bfd377662e8bc3161e39345c54bcd98ba2f0c58789fd13f62f345768ddd170e39545c58e4d950634d418289fd13f62a3413f8c89181625845838b0312ae2c7e48a8a60970f37745878b87163e24545c54b879bba2c3c5c3858917152e1e62e8b87126e2d8c4788e5d1c9a2e845f68bbf075627246ee8b67179a276c4ea8dd9130a27cc51184cf07962f726ecc9371bba2d9c5e68a23179a23442148c7297bb2f743384a239a6a266c4ca88c11c8a0a546f04e45949e331a5c3cc5d1cba39343488ba0963f2c3c5c58d350226360c5308a65121a24ec6634a6194b6044c6c18d9314ce29840cf8d9d116e3372726cc5d1bba2f0c69a8b0f13fa27ec7268b8b163e2e1c72a4b1f9242044c5418d82970f39346ee8bcd052a2e1a726cc5d13fa27ec5e187731caa2f34214829515a205547264ddd98ba2f5c27d8b811bba2e6c72e8b1f17422f345e18d3513fa27ec73d8c5f030237242148e549cf72a5449e873511b7039c6ce4ddd98ba397458f8ba117ae13ec5e68bc31a6a27f44fd8611069e395462f8c9f8bee372258fc691163d30be5b18c2e963f31745eb84fb17022f345e18d35163e27cc4e48b6317ae13ec5c08bcd11e22fb464f87070c222e6c6ee89f3130a34d44ed89d5164a2b9c2674ddd89a230bc63a4c9f98ba327c5e14b1f965a327c3088ae7173525b64fe89fb1caa29fc4b68149160e39fa4b6c917150e34d442989fd13f628846bf8b0701be25b45814c2f87562efa64fcad102aa327a5e6cc5d1786276c4eb89d5179a30bc3488b1f17ae13ec596898513e6133c592861f00a22f4c5688707193d2c7e4cf8b67143622cc4ce8b3d11ae2f344788b630d2227245f68d3502262c3c4cd89951716245458f863b0a0237845408d83177e24dc6ee8e7b11b52c7e5e6899f143622cc4ce8b3d11ae055461786bd1a6a214c5af899b132a2c7c568853d165a37846108e9f1c89327e64f8b12985f2f343488c2e962f140435e8c77162e288a617cc5d179a27240aa8ad116c623c45f68bbf13fa27ec5e18e7b1caa25146178d35161e2d7464f8dd516262e6c4518dd904fe2e2a73dc9d713aa0eac383805109d2072c5a48b7d194e27a447e4bcd98ba2f3472e8ba1127a30bc69a8113161e234473d8c5d1cba2e8449e8c2f1a6a2e6c61b8c5d179a39745d08b0f081e039c62f84fb17ae2e2a61bc1811bb139ee5c08b9909f6039c5eb8a2f1b3a299c73d8b8a979b31745b188f117da2efc5e68439186e14bc47b84e91cba2e8449e8c2f178634d45878b5d13ae27545e98ad10a7a397c492840f1baa2e6c0c08dd891ef267c4ce8b97152e140463fc27d18ed2f3662e8e5d174230bc5e18d35161e2d745af893d179a31fc0aa8c211baa2cb45cd88a31bb2103c47b4bcd98ba305c72e8ba1185e34d4429899b132a2b440aa853d179a2f5c58984fb1c962c145c08b2d1ae62e6c7318a26979b34d45878b8b182b24f448d873d0226103c580820b1b2523de62e8e5d17422f0c587815518fe2c4c5c54c7f93fa27ec63f4c3798ba2f0c4fe89fb1caa317472e8ba112362f0c69a873d13fa27ec52e893d1b921dcc61b891b1a6a1cf454485db160209e445b8cdc986f2c0c5838e998a560d5c5804c2f98ba2f0c72e8d3513fa27ec4ed89d913aa30bc74c8e55186e3a6447b8c2f130a30544ed89d913aa16ac4f988db15b62aa45e686da986f2e846e48adb06222aa43b78d4b054a2f1a46dcc5d147a27f44fd8bc31caa2a3469a81131336265446d8af11b3a309c482890d0d7a2c7c31d8cc714ca293c6c18b6d1bc1236e62e89f30b5627244fe89fb16c623c45e18e5517da2efc46d89f30b562a344c28e5d1a6a2c3c4ed89d509a22c942678c37184e317c13f84fb17ae2e2a46dc3cb18a13a666178b6311e22fb45df89d913aa2b0c74c83ab139216ac4f988db13e616ac4e483ab0ede2d243838c7491b7321455287071c193a6662e8ac311ee2d8c4788bed177e305472e89d913ae27545d08e99154a2ac455b8c8511b6))))) (q (q (q (ReplayFast.packedGroup 6 0x6c40b68ca9141223f2641c6b1107a12e46548b4b11f9391e7238c829caf395c58849899312262c5c64c17988a142c5858b929baf23c46278bd7171523c64668bd7171630325f6cbed11e238d65688e34936326c42864e5b94fe05245104d7394fe35fa571cae3189937a652e8de899ff044467f4b2f9ae62cba729cc030d6219147294a23928a288a706cabf13e23832631cc610dde043c5438c63116a35fa5e6cbcd1cb6375a5d0cbcd1bad38665e68e1898bb2e8462e4db39b6631724d0cbcd134132f65e68cbc9a4f2f346934d73982e35ca51eca3d16d9330e5e68cc29a572f346954cf9979a33e265fcbcd197d31165e68c4497872f0c62e4ae3979a2b8a47cca7b123a360a741cc5d17923a0c5fd4d7598ba2f0c6ba8ba118822dd25e6c8f91799376645c8a7d1cd92c3e58780d904e231ca587ca17173208146b64e5d91720b4c60d4d7193e635c25e6ca3d18ba2f3472e8b0f1bb22e2c5b68bd7143613ec5868b8112da2e844938ded12ea317451e8ded179a37645b68a1b161a39744b68ba111722c3c5c58bd709f62e0469a86271336265459f8b9f14522fd45968bb10e1e285a4bacc5f15ca22e469a862712ea21ec3698a169bdb28f462e8e5d12da2e846ec8b6d14362f3458688b9161e2e2c5eb84fb1a6a189c4cd89951bda28f462e89fd13f623c45e18c9f1caa2c3c6ec8b8b17ae13ec5c08b6d14362f345868ddd133d37b662f8ded167e331c5cf8a531451267e62e899f143622cc4ce8b3d11722b3446b8b6317862fb44ec89d5177e14bc6ef8adb030230d45cd8e410531377e45c8d35198e377c58d8c3692db28f46ec8b6d14362f345868919147a25b46ec8b6d14362c3c5c58bd709f62f345868ca1147a31744b688f117da27f44fd8bc3193e39545878dd917162f5c27d8b81185e267c5b68a1b1166267459e8bcd161a22e446b8ddd1a6a189c4cd8995159a2f1c5c38d350ca6080c58c8ba9186e365461a4b87970e2d8c4ed89d701ca328c0528bbe970f285c06c87cb165a323c4e28b870e0e30746f04ca198be37b4650496d947a37645b68a1b179a2c345728bc7147a37645b68a1b179a24645864bc7917234d43138ad1183537b66ec8b0f17162f5c27d8b811bba276c4ec89d515b6122c17d8b2d173637b45e34ca1917234d44298627133626546fe8cc71bc229945298a29173e32843eb8b12993f28f462e899f1bb22db450d88b3133a2cf45e68b0d1172235c5b18b0f17162f5c27d8b811bba23c472e8bed1a6a214c31389db13ae27544cd8995177e327c62e8a3d15f237645b68a1b14b62f3458688b9161e2e2c5eb84fb178634d44cd899512da1e6462e8a3d16c623c45f68bbf1bb22db450d8b0f17162f5c27d8b81179a2c346ee8bc313b227544e4809517522ef46ef8adb03022aa24e4ca3d18ba37645b68a1b15f22f3458688b9161e2e2c5e18d3510a627f44fd899b132a27246fe8de10fae39ca4b6cb2d12da0c445898dfd0fae378264fcc5f193e17dc5d08cc707962ec45328a53142e28a4311808519462e7c6348ca109d22f4c5894ddf933e286c459899d167a235c13e88b91a6a266c4ca8ddf1bfa31dc0908de09ce72c4c56889231ce527264ed89d515b60c445e34dd998ba2f0c4fe89fb1bb2377469a8b1f1391376672a89151bb131fe0fc8d7a94472a3413f83111b392aa65548b9a963f24dc49d8b1e93932f345b188f117da34d44e48af11446286c5b38bd709f6389c5df852f18bd27264e48c7f18ba2f3472e8e43081e1c1c5d04e43982e34d4089899b132a288c7218a811206391263fcbcd1a6a044c63f8c5d139239742078707174131fe7138a2314362d9c5eb84fb18be31fc53389030226331c5358a651b3a24146c149039206360a700c9151c0131fe62e8b6311e22fb45df8e5d1a6a309c6ce8c7f127a2e82511cd35161a288c45c8e8098ff2cb44e283cb13e6044463f8c5093932f3469a89c9161a247c45c8bdd126e331c5348a65126638fa5eecbdd139223445e68b0d1172247c4cf88b3133a2cf446b8d3502262d7c5118d9314ca29d453d8ad3198e2b6c0c088f7156e23c45f68b0f16ba048465b89d913aa278a65bcb9b1702375427d8b430b6632dc0028d2d16de320c55081f9171932de5b18ab9177d23de62f87d7184130de4ec89d514b2295c6428b9a959b34d45618b9b14ae06046634bdd93922f745e68b0d117234d45408dfd126e288a5eec8d1179a2c3445c8d3513b227544cd89951bc22d9c5eb84fb1702317c5ee88b91a6a2b345328937198d2b3660b8af1132a266c6f08b67117234d4429862713b2275449b8cc714b2294c52b8a27173635cc5618acd194203845898d59156a26325eeca2314de29946638adb03022e6c4f1cac3155203846ac898d13ce17744f148d1979a2c3445c8d350b12288c53285f7198d272650d8b6717ae13ec4e48c1718ba286c5b38bd709f6397469a8113133626544688bd709f624545ee48d19c8624544688ba1081e30dc47b8ab711e22fb45b18cb702422efc2978ab904fa2b2247bcc4b14ea360a4e4c9c918bd2b265648600986f2e0469a873d15ca24f45ab887b0c2e285a468c84d138a23c45f68c2f16c62efc63f83cb194d393656089ef1c1931fe4cf899d051a1e0c63f8d30983b04444f98ab7133e267463a8e0d051a13443c18ac11a62) (q (ReplayFast.packedGroup 6 0x27c46d98afb08d231843778e5b183e2afc5d0835f16f62e0427d848f1b4209545e88c4e93df263414a89ee92130ef458649ef99f62e2c6bb4de79cfe318437780d5122e346c5688de71c6a044c5e48db317420d7c5bd8b8109f62f5c478878519f62e2c6bb4e859cfe318437780d5122e2b446c24e7f82262f246d98d1b178631843778797150e2f2c5f78e7f122e3a144f789591212044c6d9879717de27bc4af8959122e2f0c63086ef021e2a1c45a8c610dde044c6d9879717de27bc4ac8ad1160922d663188e911da36145fe8a631169242662e890902262d344748c969213318c5688b0493df245c0898bc91b661e5c5f78bc318c21bbc6b289ef18c61d844848ced15a238d40898bc91b6627bc6318d1b1cfe2e841af8b7b170213ec5eb8baf1c6a044c5e48db318c6318437789170ec235f47428bc31796346c73f8ba106be2dec5c084fb17ae239414a8b931c6a2d343588bc91b662e841af8b7b170213ec25c883d11fa18045a4895b136e329c3488bd11aee2c446774baf975e38d40898bc91b66318437789170ec235f47428b4d17862f2c3588ba106be2dec5c084fb009a0a54488822d172612e447e860116922f446538d7715ca1a445888e2b16192ebe67d8b8b1aed33b662e8ba7127e33b26a0cd7712d32c445864cef91722c32472ccfb171635da4f7ce85122e39fc0898bc91b661e5c5f78bc31796346c54389ef1c6a23840898bc91cfe36cc5d0835f16f62e0427d8bd71d0a2f0c5e58b671af20dfc13088e519de2e9c62e8b9309720eac41e89691c6a044c5e48bc317963a1413088cd1a3636cc5d0835f16f62e0427d8bd70f062df447e82951716382a4b4c95b136e329c3488969161927be4f78113178631843778d41174e24fc5d78bfc93df317464b8b4d97920eac5c94c979c6a044c5e48db317420d7c5bd8b8109f62f5c64b8e3504c223840898bc91b662e841af8b7b170213ec5eb8913136e29741168b9309722d344f78c61009a043c5728691161a22ec59a86c516fd27be653878316fa23f45c5829513dd325e64b8b929bcb37946bb4c9784c212e441e895b0f062df447e829519f62e2c6bb49ef9aee33ea5a6cb671af225a667e87851cad256e4e28ca499df318437781131b661e5c5f78917121235044a18cee9213299c4aa8d7e91cb044c4728db30f2e2fbc54385d1059a0cac6d38a911a8224240874e85922e044c6d9879717de2f0c63086ef08d235040878a87135e307c7078a7f15163a146d38d7f11e6318c47288e9121334444848cee98c7044c6d988b10f2e22cc68e4baf94ce33ba667cab719f62e2c6bb4e7f822636cc3cb8bef1cfe2a440898db30f2e2fbc6678a4d14fa3184377810f0f2e2a1c5228e4b1b4e2564688890719b5333e08988b11b6631843778d6518e2333a73fc113116236cc6b287510ffa333e4598cce9b47296c5278d1091df0eac64148f583de2afc55b829513cd2e365e489dd1725346e71a8d1b02262f24630804d1b6611a468b8bc317962e345d0835f16f623d462e88ef14ee368c73f8295172620f425c83ab11fa260c3008b99169239945d78c83136e329a6d1c1131786346c68b8469160636cc45988b114f6247447f8c610dde35940878a871afe383c3b08da3199e294c688895b18c52ebe5bd8baf0c461bdc3488bd912d235ba4c1c84d141123d60898d1b1a2e11a45e18b03174e23d2477c1131b66346c5e18d1708d22c0c45988b11aca318447a895911de38d40898d1b1a2e11a45e48bc316062e4c47a8e7f075636cc5d0835f16f62e0427d8bd716ce35e45c68c610dde238c6098c711bc2382467e8dc517322c3413e8429109a260c58b48ef999e294c45f8ad119b523d64a188b3116229ec47f81131b66318a68bc9f917962f0a68dca7b123a31843778ad1185525a64b48b0c971b22cc45881131b6635940878b8d14f624746b2803f18c2013437787971a36345c0898db3021e32c463888f50ec23a7c6bf88ef169a27bc2fb8589134a325c726890d1b4a2a545488a491712324a726cd65007e1e5c68d8d17022636cc0878e2d1b7a2924649894317112e366678a53117e17dc6854b898d9e2e244b08bee992f35041ac8c610df630c45088411192d27be6d9801f02922fba4a6c92b125e113a718cbcd1297252c4a68e30977f0f2c43f8d48925b247c13f8a831b053a5e2808e969bf727c409689c718e92fb65f68dfb16ea36fc5d04a558cf629545f34e7d849e39f2465c2cf014a32a26d8c8fd131a101c5528db0965f234c46c8b2e9b3f27041e58cf913e204b465248c997762d0a574c87f04fa3552631c91715b2318a5d9cad915ea2eca656c94b195936de48a8a811b6d31ae5678ae918d5315648d8af518a9381e4e282cf1c0d387645c8e1c9d0f2a340b38e869b5b23246d64da79192369a4c5c98b1b3d26064c088ca95c326045704a49925a29225c9cbed17262efa509ca130a1539765c9850a97a32f5c5e84b1793862c5a71fc9151c7d38363228e0c980b271c6024d33938a34ca6dec5f71b79249e4938e5c9bb314146ec4969917a25a26edc9471bb5383e48b8e0e9bfb22e46fe4e8b91863a2a637c64518dd37be48e8dee941338d42cc86b1141226dc4f7822d194e13443c18cf716fa2e32504ce35156e16643588c83141230644e28e4c971b12e447e4a098d62) (ReplayFast.packedGroup 6 0x2dce67d8121088e2dcc5c94a09922e2f0c2348d871b0a392c53f80d519f6307c5e58b4d141137ce1bf8e0b0a7a2c325b9c27d10fe19945b9493f9c6a2d34472835f16f62e0427d8bd7178633ec6678599141238345fd49cf917e273a6c4ce3511c62f24472835f16f62e0427d8bd71786362471a88e311ca0d7c5bd893f1792103c62e8111138a2bc45b58bc308d22e345c9827f04fa34cc60f8783177e12e45fd8df318b524fe6b68bc116562d746b18b9c9b132e2c5158d77173a2cac58888bf178232cc6b68d89022210e462e8b0d174e0dfc4e78c649b13238c5b58bc91b12294c45f88af14fa1ff449b8d0b086a197c3158a45168d362667d81211b122e4a4e7c61d1a6e273a6c4cb6b04fa2bc41cb8bc9178611a422389d303621ba46998c7718ba16643b98c1e96e734cc5b98cba9ac7294c45f8a7b122e346c5438a5b1b02067c49989371ac53a0e0888bc9169234cc5c94a499c6a2dac4b38965179223941af8b7b170213ec5128de3197a35b45ae8b491baa245c5248dd71d06103c62e8589173204446998b92949338d448b88e506be2dec5c084fb15e2375c741cd1b14f6360a5b5ce3511ca0d7c5bd8b6b1d0629246ea8b9516ba39c673f8de2949338d4472835f16f62e0427d8bd718c61f5c0aa8a489d0b2a0448a8d82949338d47418a4916d623941af8b7b170213ec5eb8b671b663a146fc88e31432379a5e8cae10f0137ce5e18469157e09fc60f4c0f938208b470a8c0f1949395e472835f178611a45468a95183e040459b4c33822234ca5fbc89f17e200246a789c103f2175c5fb8a369d0738d4472835f16f62e0427d8bd718c62dac6e28b95131e36cc2cb80971bf12dae71a88e506be2dec5c084fb17ae2dac63149ab938626aa524ce3511ca0d7c5bd8b8109f62f5c5b38d791bc233f473f4c93927a2eca5b5ce3514f62dac472835f16f6324c5cc89171a3635b45e48b8109f62f5c5b38bc308d223e45dd8d8117262bc42078ad3010609fc62e8c1f138a29244f98111079634cc14684d10f063a0c6798b251866395c6f98b5d161a2d0c4c28ab10d8235243b88ae10f02033c7068c8317f52dfe71a8b7e97c335dc6f18b111b8938765ae8de29cb30dfc6f34c939c6a23941af8b7b170213ec5eb8b67192639647428e1d1bce313c5f082a1187e32c25f0ce3511ca0d7c5bd8b8109f62f445f04e1d9c6a23941af8b7b170213ec5eb8c931cb23a141bf8e1d18c538b6529837f117634247168e711662273c4ac8d88958b2e4c730c4b917f5273e43a85cb122e2a1c6d98d871b0a39844e74a63854230fc73884349c772f245e18afb135e2e9c62e89c513e61bdc5a68c749d0b38d4472835f16f62e0427d8bd716ce35e46578b0d192e3a144cc8e3b11ad39665e48e5918ba039c5318bc91cb2317407382a1158a24fc54885f714852b165e48e5918ba245c5e18ba701ce0a846b381091b662fbc1ab893d1601298e5688a6291db0a846b3843517862e9c48b8a87127e2c0413c8a5d1522243c4768d0c94c738d45e18ba7122e2a1c472835f16f62e0427d8bd716ce11a46c38b051b0a299c5318de701be051c06a8d17160624fc58087ff1a1a23b459a4e599c6a11a45e18b6b15be324c72c8b49051a3a0c2688cf1164a30cc472835f16f62e0427d8bd1158a2c0c6b68a8719662f5c5b38e9d15de129459b8a9315a214f46f086af14a238945f48de707461f1c32f8b311a6e241c5228d119b4e344274ece35178629dc5b58adf1cb22d242688cf119e62c942348c3311ca0d7c5bd8b8109f62f445628bfb160613a46b685ab13e6261430284cf15b62b843bd805115da3a743088c1f135e2a344a186cb1682322274ecb8d15792d066d28624958b23941af8b7b1ada16ac4f98985178629dc1f48d970c0a2b145638abc9cb339645b5ce3516d62d047328e9c9cb31a445e48bc314ee270c472835f16f635b44f98cab07962e4a649ce3511ca0d7c5bd8b8109f62f5c5b38d79195e264c4c888d7192638d45e4899313222f0c6e28b111aee23941af8b7b170213ec72c8c5d17a2245c5eb8b6711c2379c3b08a49169a26bc6bf82a1187e27846b68cb31a8e1e0c4b8827117b229dc7034c93877a38ea72cce3511ca0d7c5bd8b8109f62f5c5b388e11bce264c46b89911af232bc5e18ba7077a38ec1f78e5905a625c25c4c93d17bd25c671a88e506be2dec5c084fb17ae2d9c4708de701da0fbc4b84a499c6a23941af8b7b13c235b44c989911a8e1bdc726c783179234cc5c94b7f932626446984e839c6a26644cb8d309d2319147484af595ea2f0c0368e8299df346c47c48e5979236cc5d04c63971635dc5888c631b8a313a5d7ca2719fa37125c2ce35147a38446eb8ba1170a13ea676c427077a378a64bce57161922d671a89411baa28ac4908b57027e2e5458649ef96b62c246224a1398ba284c5848c449d0b265c4c88b6996d2395a4a9c95317f62f0a62dce350dee27cc3d783e91b2e2d246a98c7513ca316a631cb8b11e235dc4cc899716223a726f3cdb51b8a28a45cf8e7f9332265c74e4dff884e0ef46ff4d1b95a238d40898bc91a3611a45e18e7f18c21bbc72d8c1f1b662e841af8b7b170213ec5eb8de718c631c46678e85174e31745a68afb12a62fec55f8917185627bc71a8de702262f245e18e7f12a62fec7428ba718ba))) (q (q (ReplayFast.packedGroup 6 0x239472685f7122e263c5e48bc31b662bc45a68d8918ba30345d3893d1ace2bca726ce4d0bee245c5e180e7174e24f4621835719262c045338dae9887245c2fb80e717862e9c5f7893d11c222cc4588db308d2345c5818a911b562bcc6664e4d98ba1bdc726883116fa36246218d77181a31b467d831d149e38925f7c93d1b66359e08482a11ace290c5808a9106ae2fba579cad1160928562978b9298232f243328b929d071e643538a87130e2dac52d88e506be2f245e184691d061e643538917130e263c5b58bc9178611a449e8c111aee30345888761142a2f244c386a7182235dc588898f181a2f0c5d38799122e2dac472835f08d22bcc1ab861717962f645c9891103fe03943bd887f193a04f41018c69163a35242748e97102e281c25c8051161a20c460f8aed07de29cc3b98ad71b0d285650a8c1f085227fc1508c3f106233ec6298b0d162e09f45c94e8398ba27144f98a771d06393463a85d509a206c46798b2516461814267824f15c22e4c59b81ff01ca151c5df8a57152a3274505834317f62f2c5938c1f15ee29fc72d8ad50212344421a49ff98e220c467d4c119c6a1e6449e8bc917862e9c5b588e506be2dec5c084fb08d22d746088e3517862e9c472835f16f62e0427d8bd70ec228242078b8a9823304457983570c2e2f2c5ec8b9303fe03943bd887f193a080c6348d4909d2205c50384b900a22d0c60f8aed1c1e1dcc56b4c119c6a2f0c5d3891711ca0d7c5bd8b8109f62f5c5c58a7b081e304250acbc3174e29fc3b98c119afe30445804ad78dde358453f8a8d1911362671a88e506be2dec5c084fb17ae2e2c56b8d8894eb263c53a88311c6a285458688b916562d7460688e506be36cc4b789ff139929d65958b5d19d9292671a8b6b14b62f24472835f16f62e045e184691492238c1cb8a7511f2292253acb551baa30845ca8cb31ada2d745ce892914a629d45a982cb05aa0cec4f28b0d14322abc65d88e316ba2e7452988bf171a24645e48bc308d217dc685810f145616247248c3b183e250c49e8b0318ba2afc4e28c5a99772e640908a2b172609f44e98cbb16ee1ed46ab8a5f191a391c3608e57183e24b45418d6519c9286653a8b5313ca2c344718b5d173a25bc50c8a2a93cb2dac19d88e506be2dec6b68397179206cc4b789e511c62d745ce8a53117e17dc685810f1456162474249e5973214044d585fb13a62e4a53ac8e506be2dec6b68cb314ea2e644718b5d173a294c45f85f71d1228aa53aca7512de29d44718bc916ba2e745b58b9313ca24044e2811113e60f2c628828d163a26ac5868a191455240662e8a2b1776103c630804d00ce043c4f28b6b17922e4c13e88e316ba2e7445f892914b6259c4b2891b127a2cd413c86c516ae2b944808b0d0a0228ac52988bf14323a245868adb15c526ae28089aa920336e464749e596d62f245c9887f04fa238c5ae8b9d117e24a41cb8a5b15e219944f28a2b18ba24547428a19127a043c5868b35138614044d589010bf62d944d88d2494eb2dac4718bc916ba2e7445f839711ca0d7c5e184690242111c53a8af1145638040878c61009a2e4c13e89d30a5e19942fd86e9183e31744d58a8d127a2c346d28c6515b606047378c7894eb2dac223812111c62f245ae8b9d14a622fc1cb88e506be2e4c13e89d30bf61ba44d58a2b161a245453a8e511d12319456d8c4c992703546494a739c6a23941af8b7b170213ec53e8a731bcb379467d4a09922e2a1c06f81471602296c45988b11b6615ac3ff8d1d117e2cd2748ce91178523e671a88e311f2282456b8b9d1ac6238c56b8b9d14a622fc6bb8e3b11ca0d7c5bd8d6d173216245158e0b14c629f43c28cfa9c172c340d98cfb1c1629f45fe82a10dde292c6ae875b1be9358e5e08d631671282671a891711ca0d7c5bd8b8109f62f5c5048b111aee36245c54a099c6a23e4504891711ca0d7c5bd8b8109f62f5c6628bc1173236245c58a2b1aee2ee453e878519f52ee64718b9d1aee2ee453181b316192ee667d8e0b17fa1bbc6ae8bb91c09331648b8d1b167229ec6c14ad79c6a23941af8b7b170213ec5eb8b5d17162cac2c48b99178138ee71a88e506be2dec5c084fb17ae2c447328d77173216245c54bfd9c6a245c472835f16f62e0427d8bc91786361c6158d7d17fa291457d89af1c762f2c56b8c5d198a2d0a531c8bf122e0dfc5318e2d1afa21d47144d899a363622504ce35122e346c472835f16f635b45e08b391b1329ec6c148f99b1223e26f9c1ef164d23e671a8d1b11c623941af8b7b170213ec5eb88f9171628ac6bb8b9d16562c445e08cb31ada37cc52988bf1622346c47c8bc91786239450489af174e38ec62e87830dee27145be893f084e2e4c6218a7d161a31b45d18bce94132dac52988bf1622346c47c8adf122e0e5c4718bc9141223941af8bc915ca044421c8c5d161a2e245168c64941328245888b6b1a32273c45f8917150e296c64786c50f8a3614150893d121d34665868501130a26ac4538b251a32294c45f8bc308d20a8421a88ed14962cc45818adb15de27dc3024d199c9606cc67d4a0998ba282408482a1086a1bbc68c8a4b1aba357c6b08adb16e627145b58bc9169a24fc6fa8b9315da34cc5bc8c3496e72dcc2348bc3183e29fc5438a5b115e326c6fa8b4715fe2f3c546895d1929) (ReplayFast.packedGroup 6 0x22cc5688909116236cc5828ddb1a1d2e2653a8941122e23941af8b7b170213ec5eb8b8906ae2c045ac840f027e2e2c6bb8b1119da2c325c4ca75062224246d98d13171229d451c89171a722f245e1840f1b66344c5e58a75118222c46808ba51282340c472835f16f62e0427d8bd7172624d468683c1199a11a45e18773183e103c5788a75128205742848bb511ca0d7c5bd8b8109f62f5c6318b39178232cc5cc8bd9166e10a43cc827d0ef6388c5e28e7c999b2d6409f8b8b1aee2c446768b0c9a7329d44a0890915223692484c43517922f0c4848c5d174e34e45688b049a732f244848c5d11ca0d7c5bd8d39173a2e0427d8bd714ea2f0c5d384351182296c45888b31b66333446f891719d223746bf4bb5978609840f78bfa9cc32f247308b92921324245a68d391166245c68d8a87178629d44588db308d22ed447f8a7b1c5603543b08d17199a2c0c46089471a7a21646c04e2b976a29ec21a891715a235f2484cd39116610d448b8a75116236cc4aa876111be333452d88c119d13796472835f16f62e0427d8ab7156237925dac8e506be2dec5c084fb17ae34e421a8bb518e22e2c5ce4bb59a7222cc48b8a87178629d44588db308d22ed445e890901aa1d8468b8ccd1606296c4a380df1a7924264848bb515a234e443a8435122e23941af8b7b170213ec5eb8d7d12aa29bc7158b8b173933a648b8a8714ea36cc06a80df1d4233a2715c29514ea22f45e18e2b15ca081453688e506be2dec4c18b991b4129b65fd89c51c192426472835f16f62e0427d8bd719f62e2c6bb4bb591ca0d7c5bd8b8109f62f5c5b38d391af22ed45138cfd12112ed65da88e311ca0d7c5bd8b8109f62f5c5b38cd58a7a20c464b4bb591ca0d7c5bd8b8109f62f5c5b38db51b9a14f45864955978611a460f89af1ae534e621a8d3915a2291269ccd39122e25545e18d39135e2e9c57c8513086a245c68d8a7514f62b446158d7d176a251c2a08d8111fe29d44618917150e216469e8a5319ad2556568895514fa23941af8b7b170213ec5eb8cd511ca0d7c5bd8b8109f61e144784cd599f62e2c6bb4955978626bc5d38af914ea230c2898435150e30ac5da854112aa3352730c295178623d473088fc99ab296c5298cd519b6369c5364d39886a2b446ed4d45971635026edc917178629d42348d871b0a376c06a8d1716052e2648b8bc314ea19540738ba717112f8653a8915134936f655a8e14948729d424584691786319c68b8b031516251c3658a4298cf254c3658a7511ca0d7c5bd8945151a059c6d284351cb6319c4608dbd070e28ac5d98dd49d33246c74c4c679a2e1b2c6338a750d9631543124c6798ce2a344b04c6794ea122c46086cb128a319a62ac94518a92e56472835f16f637545ca8be092c332244b08c0a9b4320c43c28a24958f2b1c3a68da0976723941af8b7b170213ec5eb8b671765273668b8a7512820d5c2348bc3139a307c2958b010ffe29d454683111b492ece3eb86750dbe378262aca8d02ce369271aca8d062236924e6c1ef139a345c71a8c55139a345c53a8941176638d41888abf1a2e23941af8b7b170213ec5eb8b8b145635dc6ea8cfb179223941af8b7b170213ec5eb8c6306ae2e4c13e84291a89315653a894111ca0d7c5bd8b8109f62f5c5c58a2b1aee2cac4608cfb1782293c5cc86550916315469c8cca9c9b23941af8b7b156a37545154d4591ca0d7c5bd8b8109f62f5c6318a4f156a2e2c6bb8b1114ea230450a8941131a18045cb8d450a0e2d5c572813f18ee14045864a159792285271ac9cd1a2e29d44a08bb3145623941af8b7b1c6a3752704cacf09a62bf271ac8e506be2dec5c084fb09a6165c6eb4bb381aa2eca512ce3514492e5671a8b949bab38d46ea4df99c6a37e2732ce351cc9388671a8e209c2738d47094d319c6a34c2596ce3516592e0671a8b80983338d460c4cf79c6a33da6a9ce351aa52a5e71a8a9698bf38d462f4cf59c6a33d25e0ce3517812d5671a8b54916b0c4453a49cd9786345c1ab8a751282273445a806718c2360a45acb01174e1f5c45a49cd94ea250468b8357139a2d5c5808bc3174e04fc4608d83021e382452783111a15382671a88e506be2dec5c084fb17ae2d9c6bc896f19fa30840aa8b0c916b29d4472835f16f614f445a4be196ba39fc5f049cd80ce31846c14a4993ee368253ace3514ea29244e68ad911ca0d7c6d98e090dbe2922704c7d71bf129d60aa8a4893172cac5ae8b9c939b292436f8e35149223941af8b7b170213ec5eb8dd717162bf471a88e506be292456c8db3159e025c4e64d8b92b2362a555c98b1555292671a8a49131e29d45e08b5516562d746068e651c1231c41508c3f18a633b45864e099062382253ace35149223941af8b7b170232cc6b68a75184239345e48e83142a2f247418c1118ba2bc448b88e1178611a460f89af14fe24f46498d17141211a45e18c1f151a26bc150843515ae374c5218d090e72363a504cd7f0ec22822726cb99122e23844598bc9178622c46d984690bee393460f89af0d9629fc5468bef08d22f245e18e4d183e29fc36589af17261a9c48b898716d623944e289f314ee1bdc1e58cab09a206c46798b251646133c57081ff010a2b4464e8d8706862b5c00d8c6c97df317449e8bef1b5635fc3b08ccc9c9b2f245c98917131e)) (q (ReplayFast.packedGroup 6 0x2e64365848b070e30c25d9cd9b135e23941af8b7b14562ecc6ea4d9b9c3a043c2348bc31b36307a70ec8e506be2dec5c084fb17ae387471a8d17149e29d446083111a15345e67d8b8b1aed38d62348bc3183e29d46a18b03128e09fc71a4e1d94ea11a45e18c1f1a862c0c4a38e1d04fe38d270ec9af11ca0d7c5bd8e1d159e2eca70ecdd5145537ee2348bc3183e350c5818a75128e23941af8b7b170213ec5eb8c6304fe366c71a810e9b3709fc54189151b0533966cd8ce49a87350c13f89af11ca0d7c5bd8dfb1c3a350c13f89af11ca0d7c5bd8d1717922e4c6a18af1171231744f889c715ea0f2c6528ac709a1345e6ea8a2a9c3b23941af8d4304fe38746598b37126e345c5bd8b8109f62f5c5c58d7716222e145868ba71c1233ea6fdcdd514552e9e52b8a8504be22d25c2cbc901f2025c5c248b594ea230432f8875116622c46d98c5319922fa4633c5691a39345e6a1827f135e23941af8b7b1a2e319c472835f16f62e0427d8bd715662e2c6bb8cfb149e22d2633cdd51455345e5e48bc31712317453b8d4304fe2bc468b8c6713e222cc472835f16f62e0427d8bd716ce29d44588db31c3a32cc5cc884d174e271c6fd828d09a22f945638d7b02aa2cdc4d68ad10cea3a2c51a8c971a1e14b445e891901da30fc6474d4394ea25146a18e3514e922d653a88c1116a342a58bc27d162d38765e08b389a87350c5e08b39021e24545418d829a872f245c48c5d1a2e319c472835f16f62e644268c1119662f0c53b865f13e2350c5d38dfb09a22b1c59b8a3597662b445428a34974f26bc472835f16f637545154d43821e24545418d8297132e2408789af1a862e9c7428e1c974f26bc4e88ba69a87103c4d789d11a852e265c48bcb081e27425e5cb891796246c53a89411b662a4468983571602019c63089cd1d0a2eca4e6c9d11711369636f867514492a465488a7512820c446d24c5597ca33025c4cbcb123629d44a089af11ca0d7c5bd8bc308d2375452d88c11712307c3b98c5514562a0c4e68b0315122a2c59a8d0d0782281c0338c611abe35847428a31191216046484a079236250413c8b0098ab11a45e18b89183e1dcc62a8a74971326bc5aa88e506be2dec6ea8bc3171226bc6a189af11ca0d7c5bd8dd516ba2e04610891b139a2e9c5408a0712dd2e265fd8b89135e23941af8b7b1baa2d745ca8b55170230843008b971a8628544d788e506be2dec6ea8be1145528565cc8429142a2e9c5da8a7511822f2c48d89411d0a293c6308d0b00ce2b6c5ef8ae518692ed6503896e97132e245e48bb50852285447e84b917252e265cc8be11455350e2078ba6940f1e144188de2979726bc472835f16f62f2c20789d11baa28aa5e5cbcb12a6246c4e689af140e2e9c4e8cbc90cea1b7c5c24a0795023876472835f16f62e045d98c2112de20c4472835f16f62ecc3c28dd51c392f2e57d89af178629d46d984691796344c2ed8c1f140e27445e48b93097223941af8b7b15e2103c6a18b9908522e2447e4d4397822ce24e8c31113a12e260028ba717ca36f25d3c8e506be2dec6ea8a2a940f36cc6898a7501ce059c4e84c87931a281c64349af91662f245e189af17862e9c5c449af98ba26bc5da8a751a86230c4668909122e23941af8b7b170213ec5e18db308d22d345a88a5312aa29f471e87fd16622bbc2a08c131606344c30f84d10e22123c4fc89f1157e30ac47e898d12b60a844f48ab11cea2f6c4788a2b09962cac0288bf3178125566a188e112aa24246a18b511a3623941af8b7b170213ec5eb8c25199e2eec6f24c25996634145298b4d176a29d4461898d091e304c5688b3092ab2f04512878512dd26be4d7895498272f0c53a846915de15046378b0296a318442148a75118623941af8a5316a2342a6a1c909116622c46d98d0f1a8622c445989091b66343c47188e506be2dec5c084fb182630944188dd6984b22c445989091b66343c60988e506be2dec5c084fb17ae1d8453a88bd01da309467d8b8b1aed350e4718d4311ca0d7c5bd8b8109f62f5c5b38d791a8236dc6f08cfd077a2c326a0c8e31a8136de5438db718e134166828d0711ca0d7c5e18a7508d22b0c55f8b371606003452b8cac9a8323941af8b7b170213ec5eb8dd717160ef46a04d4391ca0d7c5bd8b8109f62f5c5b388310a7a325a4aaca75128a25541508d4308d22f245e18c1f171231744848a751b6623ac6e988cd121234244a48b051ad236344848b7114e935a65c48c670ec2238c1508d69187e042468a8a7f1212340c6808917150e29d44588a5d151a23041888b35151e1d446298da31b4e20bc2438a1d005e2e4431a8ba51932113a547c8e506be2dec5c084fb17ae375c5c58d77106233ea6e9cd171796344c6e98a8f1516290c5778cd711ca0d7c5bd8cb317322cdc1a78909109a30445e48bc314ee29d45c98311107a369413f8ddb194e09f43c18b49175213a463b805112e6282c6a44cd797822cac5ae8e65054230fc6588ced161923ae4aa8909116236cc68788eb1a6e335a653cca7136e32a26edc8e506be2dec5c084fb17ae318a582ca7f122e346c13f8d8299af29d44618a5315a2335a475c8eb054229d44618311149525562348bc3183e29fc484891714ea22c46d989551cb6361c3b08d131a1e251c54588e91a192e265c485071a86) (ReplayFast.packedGroup 6 0x2c7c5408e4515d6230462e8d6f0e0e1bdc4f98d971906330a59bccc311ea25ba4eecbc913ba32cc59b8bc9062228ac6a18cfb17022e646bb84fb1c4e2f5c5c54b37945e350c5c08d6d173213ec7138b37134a2f2452b8a951cf62f9c62e8aef1ae21bdc4f984d119e22c9455e8605118a331a59bcb3706be31145eb8b8b1b9528ae5e483111ba22e646a1cb9b14ae26945bd8b9b06be2a54622892b17cd2b161828bc89c131cf45e449a584822f22574c3d9179129d64298bc89c9b044c5e44b9583a62f22506c6271791396621c89851d2d38562b78e1498472b446114d71938a35c2491ca7f1246235c4798e5899ab1e1466a49af931e371c6dcca5b1792189c6278d77125222fc5888b0d1b72246466e86c5191d292615c8a489cb72f244298c0316ea396c5834df397da37cc60b4bc3970213ea585c9f91615393e5e4873d1c9d28ce5198bc29297252c5e14e319c622f0a73bce771785395672a8bc297ab2f545e14dbf9b7e2f0a6cbcabf13ee0fa46cb4bfb8a1e27046bd4c1f955a31fa46bca7f1246361a643cdbd156a227c5be8c869b8b2f243138d77181a2c446e28cfa9d3f2b4474f48f39b0e23cc6bf4b339666235a4d6c9ad1af537166298b0c9ce335dc5888dc51ce131fe4e08c7e9cc312e413088fc98e32f244298c709b032f2408989151b01371e5ae8bc90226371a748cb811aee13ec5ae8dc797ae371a5a6cab101b6287a54bc999132e2a5a65ec96512ce32f26d2c9ef172528ce52b8a3291cb23947438bec92d335dc67689689b772e2c5968dba971314bc4f78b9296872f5c5e4811316ba2e2c7008b42948b2f244298a4497932f245e18b8918ba36945a68e911cc22d2460f8bfb13e226bc5e48b89138a31724d7cca507962e4a60fcbc91712317460f89af107a2e4a4d7c9af141a2e545aa8e611c9a24545e48b8918ba36945a688e506be2dec53a8b9315d226945cc4a0d941a38246d28bc9171231747488bc3158a00145f28d431b7a2fea562cda5156a2b1472689151b4a23941af8b7b14ea10a44d28b989c132f04595896f16ba3822730cbc9171231746d28e91178600243008e611a8636f45fd4e61941a2f245c48c5d1b4a3a445a689af11ca0d7c5bd8b81184239844b74e4d9c9a350c5154e4d97862fec7268a2b935e23941af8b7b1baa28aa726cbc9171231744e38da5135e39347488b4d11ca0d7c5bd8b8109f62f5c1168dbd181e1184004889f1366353c5c98c1f18c62efc43f89770a1928364d788e506be2dec5c08a0d18422ce45e48b8918ba2c0c4a98da51d222d345a989f118ea23941af8b7b1d3629d4751884d17312c0e5e48b89138a31725a9c9af141a23941af8b7b1702308459c8bc317f62d4c2348b03151226bc5068b95149e29d44608a5b1d3632cc6d288b311ca0d7c5bd8a811d462e647448a711586341459b810f11462eec5258ce49d13307c5e48b8918ba36947488b4d143e18045c9883d15d12d4e4d78a0d149e29d446088e506be2dec5c08c211b4a2ac47268b5306223a224a9c9af141a293c53a88c111ca0d7c5bd8b81184236944a98ab11c9a2d4c1888e8892a71e0c5be89af141a23941af8b7b1702308474d8da514ea2b1459c8ea308522e62506cbc9171231746d28e91178628346d28ab517922e2462e89c71d222d34004889f16922df44a989f1157e329450f89e91725254e6d28ab5113e2df45628aed17922e2462e8e9b19663a445a68af9135e23941af8bc314ea11a45fd89531606251c60f8a1f14e22b0c59b83c114a2228c5f387f11a76311c4ef4a0d9a8636f45fd4d439b4a2ad45e48b8918ba3a445a689f9157e2e4c6a18bc9172636945c48c5d13e2271c7488b4d13d232942688b4918de01ec5064d43943e18042478b491b3d307e5e48da509722e4a562cbc9171231746d28e91169a2b145e14e9b97922e2462e8da51d222d344d78bc317822d545958ab516ba3a6c5e08a8116713a6e74d8aed183e227c5be8ac4983f369455a8bc9171231744e38e911af626b433a8de29d37293c53a8e9b15a22fa2562c98d11fa2afc5624a0d9b4a2ad45e48b8918ba271c7488b4d178600243008d7b131a23f455f8a0d17f536964d78da508d22f0c60f8d43160638741638bb3149e2a14411865f0c4a22bc5458a7519b633446648dfb0d96066c6058a1119160ccc56e4dfb9c3a2f245c48c5d1bf611a45e18c1f1a862c0c1638bb31862336c5278a85199222d46cd865f14ea230452d8a8b15122fec45988e506be2dec4588db31732351460883c117ce1fc46048d3f141e36a26d2cda516a93516472835f16f62e0427d8bd70a023512664cbc9171231746fd84691786307c6a18b031c3a0b1c5d98c3119b6293c6cd887514ea23045fd88b311ca0d7c5bd8b8109f62f5c4588db304be0e1c6088b990a0233245258b8b1aee2c445868c531a3a15042b48cd899a32f245c48c5d1bf611a45e18c1f1a8638741638bb31862336c5278d9b10ea29d44608bfb116623941af8b7b170213ec5eb88b11b66334412f838718222e642808cc9171635dc5888b0d1232314c6338c1a99a32f0c2348c1f1c3a2ecc542865f149e2b445f44cdb862229d2507cad1141e336c2438cd0982323941af8b7b173230445e48bc314ee32cc59b834f172620f413e8ca716f231da618c8e506be2dec53a8ae5109a)))) (q (q (ReplayFast.packedGroup 6 0x313e62788bf14a617dc6634c838dee27cc3838be5190623f4718848f07d231ba5f2c3ab1b4934ae32286b11c61321e4b38965131a321c002848f02da35646958be513f22fec5938139134e32fa643c56f190d236e3328da491ab2354096806d12962e82613c311184d2cde541827f119d2c265868c711b6938be5438c211c5d30ce3328c329b97249c3008da511a623646e58b09166e2e241d58a13124228f45c58bd709f62e0462f85f711b639ec5388b9b0c222fe455b8dff116d2cde3008b37085223f25aacbed1cb6007c58549279b4a365c25c8e309c1322dc62289611247065c38b896e92c3245c4b08b0d1bfa248c5328a5311e637324b0cd7919fa31c472587fd1b69248e45c8cc6916f373c4738dfd1619383e5898e0f1895372649e891b14b637243b988b7160209e466e4c23951a17dc59d86cb1b9e36744a18c16972b2e546114a7594ea248a46bca7511ad3a7e53a8e9e91e729d44794d7394ea35ca467ce4d119d2b1656289609d33382474c4e0f94ea383a464ce4d119137a66f48bc89cd339a45e44e459c8a2f22713ce271791309e6138bc89447288c5e44e879d0e2f226e4cdc9179139ee73d8bc8963f2c7c5e44a0d941a249a6eccdd9179138067268e009473382451c4e959c9a3a52724ce4d1c9132c65068cb09bfb37f45e44e6d9cda2f2271fce3f1791387e70f8bc89c9729d47254def9c9a37ba5ddce4d1775331e6638bc895cf2b9c5e44d9d9b3a2f22669ccd3179135b66b68b5498e731cc5aa4c6b98d62f225eccbd919652e665cc8b5495ff2b1457f4ce199c22f22675cceb1791337666e8bc898b3393462c4beb95d22faa6c9ce4d1b2536467268d909b0f29d46c34d8594ea3612647ca0d191d360e7268d8299132b146444d7f94ea35fa6beca751af926964d28be697d32e545f44b599c122d625efce0917bd25665748382960338245804b3f941a2cfa62bc9a51702317c5cd8c5714ae0bec60b8959180138567048a751792245c5438a5d1602051c13c8d7f19ba299c45b8d9c98ab057c25c8b89156a315470a49f591ce27d24fcce0912a227e44f88a1313ee35bc5f6877312263a645838dbb176d35be5aa89a513e2284c4fb8d6f161223d44de8a0515da0a543088b39145e386462f8b9909f62e6c5eb8a9514aa2e2c58b8c4e940b28144b3896511ea36944f88a1313f235bc6018b07140628044898a2117ae2e2c6768831162d33b66f1878519da36e258bc98f077a37124deca0d140a259c4b288f51b4a27e46b78c03160e27c45098a03140226f44898b8908522c5c5108bd7171635dc5888b0d199e314c56789bb1819333e214896712ca333c67d89e7000a1e1441889a09377263c6dc4a2194ea28844dd89b9000a123c5f28a4517c62ad463f86df1556268c4d04a2193ce29bc55a8be30e2e2882502cbc911ea28f450289f91ade300c58389f1142627dc7388a971c262e2c6eb84fb165a0c445228b130fae05546f08dfd192d23d64f88b57142528166d289f91ade300c58389f11426280c5008a0504961dbc30088f51ce238dc738842913ce291455c8ab516262f8c6318b429c6f38dc3088db113ce29145788ab1156a2f8c5a14c63881e318a47acb551792369430089f1142627dc5018a0111ea32145528a5913ce184459c8a2f1182331a642cb5511ea1804274876f049636944fc8d6f18062c1c4fb89f11426246c5018a01140a244c71b86111b6232144f38a4515e22d845588ab517c6258c5a18ae500a225a41a18b0e91eb369430088f513f235bc6018b0713e2284c5018a01137a244c5c4842913ce291455c8ab516262f8c58b89af1b8a30a45a14b1781622c5a71bcb55179235bc58489f713e2284c59c8e19173238dc5cd4a4594ea246c06a871715a23612495ca7513ce2ae455a8c4b17c61c5c7074d6f93e2284c4fb8913174236ee6e5892f16ae36ea497cae9125e24ac6b74b3996aa2f246b68b3918e537c6704891b06ae1c5c58049219c9a24842078a7b1b212ce673d8b9a9a6318040028d4f1a5a28ec4c48d3097832f244718121198e293c5298dcc96772f245468a4f0bee1b2c59d4b57979224f448d840f14c1258e7048bdf12c62d5a659ccb316ab2d545e08b3916aa37c45688a4492df25bc72e4df197822d546f88ce714ea245c4c58ad11b0d339e53a8b55122e2b446be498b9792037c48b8a5b150e262c45f8cdd14a603544ab8ce71b5a24e46704b3994f62ce25aacb551cca03e404b8a249ccb39945868ad115d628347328b0d15a222e45e08b2b16ba39ac5ce498b8ec2262a63ac8d518e92bae5068bc9123222e452d892914a6331c647893b0d8a337263bc0b10a0231da473c8d311b236d2614c40f171525be6018b0b160d38be4948e2e93bb264c4c88cf4929b2ba44a64b379cba2cdc5ca8bc91cba2bb43ed8611052a27745e0896f149e2ce458f8a811c8a30a45f488e7131528de3608a3691b72f2449e85f711b52cde3008e61166e07bc6614b37966e18047308aeb14560d7c5bd8b9917922e0427d860119862afc6cb898d1ada37445eb8cce94572ba46228e31125624bc6e581ef1716365c5eb84fb165a25146b7c8c106221902575cbc90c0239847138c5f173213ec5bd835f188a38c46e58abf03de26345588dc6966f37c45e08ba116720d7c5bd86011cc22cdc5e48e4d1c4e) (q (ReplayFast.packedGroup 6 0x25044974c279bc6329c5c58bd709f6309c5964d7398e6284c49e8de3194e35cc52e8be316022fb452e8be318e6284c51c8923125e311251cc96314ba13ec62f8b891b4a2e0467d8c73142628e450b8a6709021dc470786c10bae2ac46948cc11aaa05b450f8d2d157e2d346614d73965a13ec5eb8b8a969712043b88d28960331cc5098773160129766f18ca717ae2e2a533cde31716329e6398a13127a329c5338c731426103c58f8d9c9493369447e898d09722afc7184ca798e6284c20788ce984f31cc5098773184d235e3fe8de698e7378c6d283cb18e639dc4b188d717162f5c27d8c5f109a329c5a48b2d128a28f46bc8caf1166292452e8b4b11820c444978ba1188a35cc58986df1446386c33a8155125232f45138dfd1325288e6f188d717162f5c27d8b2d1b4a0f2c6398e7712c6317c4268ca709a22e0471889f9158e2b9c5cd4d7397da2a1c48b8b5519ba037c6b948d796962cdc5f64c739b4a2d2c5f6896315e219946138c729493378c5a58bed14922fb446b8a231479235e6f18bed1b222e2c56887d7106233543c28b1311ae38444664a49965a13ec5eb8b3717152c5658a8a1e969724c45a58de317ca271473b8da50796292427d8dc715621b042eb8ca511fa173430080051a6235546968979191929264b18c5f14922cb25a5c963085231cc5cc861115ce2e6a652c9c51cee369471883cb13f22afc6528b4b131929265c48cfb1b4a0f2c5248da51d1a0f2c4e28b8919f627e465284d10f0633c46378ba916fa23f44f6884d18921d3455d4a499c6212e447e8601169221346534e8d9b4a2e2467d89f3022223bc7188abf1d1a0444300848f16922e5c5248ca713d63122746c8fd13da27a465384d10f0629247464cfb929607bc1308e309883252c6208afd174125ae5958b5c92972fb44a58e77142624f46228e7714261dcc57d8e9912de2a246e4494b9bc6252c73b8a1312d62fb473b8a1315f62a1c6e4496b96262d5c5c54d919506245413f8d909cef39dc4b58ba092c7258c5098cfb1cee394a67dc963142633ec5f28e8699f733ec5eb84fb1702257c4a6819b142e2b944b18a131302258c5098b491cd227cc4f88b23198539a65a484e909a239a467d8bd709f62e044af894d0336285c5638cc30ef62c8c711861111c9260665380a51b492c8e67d8bd709f62e044af894d0336285c3bd896314261a1c0d88b2309a233cc146820515ca260451f8ca303fe01f429083f716fe2c3461c8b2f13da2d6c6224e6992be33ec5eb84fb17022b9c5cd494d929a39a4622896f15f233ec6278b13122e03545688d849cd333ec5eb84fb17022be44af8e69173625344a88bcd12c6284c7438be51ca638643088da5107a39845a5895a95f3253457c8951179a33ec4b18a131d0e2f94729895f1c3231145eb84fb15be2d6c41e895b0f062df47308aed15452be64b18a13129a3a1c5f28af91ca6257c70c8c45182e2d6c4a2816715de24c47438abf12c6284c5f28e5312be386456f86f71b320fa462d8d971a4226d46a58b491aa2232c4ad8ae113d21b6c4a78c8295df0f2c4ad84d11be62bbc46089589d0f257c7438bec9ca72e844b18a1312be394c7438bec929b257c460848b128a25324b1cde319f6313c589895f01ce250432a8e1712c62f7c0cb896f17d63112466cb55174133ee6f18e2717152ebe6bc8baf19fa33ec4668e7f173d257e4af8e491426039c49e8b3f14ba2c4c5438df11a56065c4b78c4511a623644908a3d1b6a37fc58688b905a6387a695ce49167e2c4c509893d01ce3852580c91b14fe032c6bf8147160139266d28adf138a0f2c7248bed189e2f94695895f17ae13ec59689f3194a0a343c18b491a5a2df46cb8bd709f6369471884b9169a23f47078aed0c22315a551c61118ad2d362eb8b4d156217345518a369c93378c7248de3189e1b2c5468af912322e2c5898a7f16aa2e842fb8d9d121a28f446c88d311ce37fc5868ad11cd939267248c4f1626245c53f8ad11b0d39267248b8a92331b2c48a8a831b21257e6f18e271715269652b8181152a269265fc96512ce32fa669c46113822ab452648bb88523982526c89f17e200246a78b2102be175c51d8989197d24a6470892915a21f5c0aa8de1192e293445d8cd312be246452d8cdd0d8a323a5e1cbc316cd2d765ae8de297872f0c5eb4d7797362e625eac45517a9378e6f18d77159625a26f1c8310f0a378a6bbcd7716222c3467d8dc51bfa263c49d8db8984f2a346134e4f8ece393a627cc4f1c4e2e2c5eb84fb147a2cfc4e388d5154e2ad45598bed13322cb44988c5b1845266646a8ab51d0e2fb246ac8d5141a266246acda50bee313c7138b8b17ae13ec5c08b3f11aa271c59683cb13e6303c59f8c4f1c4e2e2c5eb84fb165a27cc6d283cb147a235459d86f70cea30143eb81391bc1303e5f68be5181e329471884d10f062afc5938b7d15de158c4c68b9b15da2a5452b89a493332cfc4728be5128a369446a89c7125e0f2c70c8ca5181e13443c18e3116fa2afc593807b1319283659f88e513e62f946d288d5138e0f2c6078ca51c622d246cb4b3f82aa284c5ab86df0cea1f5c51e8c971bc22cfc5068569173e28a24c9c9931332265c5994993992e264c4c88b32929711541c4894a95fb15bc287894a989f313c4c78afd189e263c56780971b89) (ReplayFast.packedGroup 6 0x35b25c0cb7b17012e2e5c58de29b872dec6e14bd992c62f625cccb7b17312d165a28b5c992f2dec6f18b8109f62f5c5c549519bc62dec5c084fb17ae2e2a5eacbd512a20e2472a4baf96f62e0427d8baf17ae2d9a653cca7192e2f265e48cbd01f22f2265ecb7b043a32f461689c1170213ec7138b1f173239646b688c11c8a2f5c5b38de097932f2465f8b2116f62d745c084fb15f635d25e4cb7b179223045c084fb15f62f5c5b389311c4e2c7c4a28b99178226bc6f1800905ee274c6e349af983e134c4d7498d931a23f455f8ac119f212e46a94bc996f62d745c084fb15f62f245bd8b8109f630545568ab3126626ba60acb7b027227045c084fb1af600242f9889f17e230545bd8b491ada2bc44988b5719fe33dc6f1887f191933fe5ba8cff18b930562c48b98979332fc5908d75983e232257dcafb1aea30545e44c8d9b8e0cec3608c8c992f2dec5c084fb1bc62f5c5c54ca7994e325c62f8b571ae9325e5378ca698bf378c5bd8b8109f603e465f8b21183e2d0a537ca6f16ae35d2537cb7b170213ec5378bd716cd29be48a8a6f18be325c45c8d9315a219746474c5f922a317c4868a61179129be53788ce98bf2dec6f1813913822e0427d8d7b00120bdc4988e27163e2e645e08b4313a70e5c19d89d31aa5329e5bd8de3170213ec5eb8b8a96f72dec4b1c35f1bc6258c6538c5f09f62f5c6438bed166e2e2a653cca71756284c62289f516ae28f2622cbab188a284a653cca71756284c6438bed1236364446c8097162629fc0658ad11b0d23665d58a131b22311446c8ca711c22d5c51e8db5161a20c46e78dd90cea2c4a653cbab1426329c6c88c4511a623645ab8a3d1c22239c4d585010bf6229c0088d2316322ea407c8b1315fe06cc6e648e79756284c6228b57147a38443c28bab142631146c888e71c22373c5868dd90dbe2c4a57fcbab1426321c5f680cb1b222f5c27d8b810ee6329c57f8b4f173531166438bed0ee6311449e8e9912de2a242ed8dc89b23378c6438bed1b222e2a5d5cca71756378c4598b8b17ae13ec5c08a3d1af2369457688db194e04444f98c8717da2714619828d09a21e0c58e8cf3164a2ea44718caf11c2261c4ee8e9717a209f456d824f18fa2e6c0908a57198e22e45868db519fa2a146354caf9b4a329c6198b49116628f465e8e11116628f46578d2f1bc622cc5c58bd709f62e0465389f30222236c5768da5186613446798b250f062ea44c28bd1049e2e6c6438bed150a097c5288ad117d134be29e8bae995f378c62288b3171628f46578b130fae378c4598b8b1b4a329c619828d190e28f43c18ba91a5e2f5c27d8b8115da236c0888bed175e2a6463d824f1cb9238e6d28ca718661e0c5d4828d163a13444598a3d15da236c08888e31c4231246da8c35117e294c56d8cc6989338844d5827d186a2c3463e8adb11722f025e8cbd11891397672e825f173522ce6438bed04fe2a0c4674caf9af232bc4598c8717da27d44c98ba116aa29d2576cde315da236c6538111190e2fb4371834f1cba31145198b9b170213ec5eb8b371715397672e894b172a321c5f68a8d04fe2b14644896f12ae2c7c6ce4b959bc639744a58c8717da2a345c58a3d17ae13ec5c08b9b172a2c4c48b8e5b16aa23cc5858c89128633ac11089371bfe25825cace5d12961b7c33a8de114a22e524a5cde3194e27cc643894b17da29bc53f8a7915062a145c58a3d175e2c4c62589c718ea30f45a4851d0cea32f25e8c77117a1321e6f18c8716562e2c5898ab5188235dc4b18bd709f6317c5c48a4902aa18045cb8d4d1ab2329c3cc8a3d0cea1f5c36f8cbf192e378454c8c7b15b637f2595cb5d1aee321c6538b2b12c633ec62f8c21156a36945ab8a1313e62f9437b88ef138e38347184cfb971235dc6538da519f62d5c50989f3190535de6f18b5d0fb610a46438b2b12c6317c6108ab509f62f5c5c58ca717762d145ab8a1317ca30f64f989c70dee30f2643cde312c6321c57684291aee22cc62f84fb17ae2e2c4938ad514f6245c73b8a9514f623fc48b8a871bde295c4d28ae719c223a40418da91afe061c6c54e779cee35f2493cdc71bc539de0418dee990f321c5098be5194e27cc73b8da51907320c49389e91692256a6bbc611085235da643cde3190e24dc6d28963081e2e2c5eb84fb18be28f45788ca7085233ec70b8923188a27d46e5827d172e31da70bcde319f6258c643840f17162f5c27d8c5f085224dc49e8da5170228f45788ad91c2e329c70786c10bae2ae4300816d172e2d2c50b861716b201fc66a827d18ed335666a8e4b175d31de63b8c7d02423822725cc7111ae392a643cde316ae28f46438c4513ea2364469896317162f5c27d8c5f1712329c49e8da51c2a09f457d8dcb0f3210a45cb8c7d186a37fc0908adb1c11321e491893d1c2926b671085f31359329e6f18ca712c6321c62f84fb17ae2e2a643cde3190e2cb45d08c03194e2e2c5eb8d73184e2fb45c48c4118e6284c49889ef162a2cb46138bed171235cc6208abf179a36f444f8b7d11752c5658a8bcd160e25444fc84291256180424781550fae35346a88b971be62b1c54c8abb0c9e31ea58acab51b7a12e458a4c87965a2e846b98c2717da2ad45c48c4113de10a413e887f190e315455f8bcc965b378c6398a13194e2e2c5eb84fb165a))) (q (q (ReplayFast.packedGroup 4 0x35b44b389651cb217ec0d98d269173325c6e18b8109f62f5c5b38ab51c5e22e46f588bf15a223fe48e8a7b11fe35f404180df18b224cc66e48b994f62c3445c8cef126638fa6e1cdd5156b2e0427d8ab517ae370c6df8afd11a62dec73f8b8b1792317c5374ab5956a2f5455a8b7512a2329c5c989c115e224d449b840f18ba2e0427d89ad09a6334c5ae49ad970213ec4d68aad1b8d270655a8b75172627046538b8109f6254448a8e01123e2d0c5a28baf183e2ab426985d7149a00242f9889f1caa353c5f8898919ea25fc51d897d079612044fb8c5d17b2393c6b6497d8be633d44be897b05ee2ab44e089cb153a26fc60c8a9f17ed334e60f8cd3001217cc5a48d9e956b16fc55a8951194e2da46c18935126e08744d6cb8109f627044d68baf150223fc5dd8d8115a6293c722890b117e33845148a5f1d22347c17b8c1e9b07329c4a88b691b0625446538ab5138226b456c8df90b3235ea6c1c589173135ee5c084fb17762da45788d7a96d32da448f821d175d247e54088ce96d32e0427d8ab5138226b45b48b0d123e360c53288b9163e331a6bdc9c1156a2d146bd80090be6227c5be898c96f72dec5e18dea96872d0c6f14dc79b8e378a748cb7b1c9a3a425aec8c916b937565bd8dd516b937e64b18df89a3f347c5ae4d6d96f6) (ReplayFast.packedGroup 2 0x2ad46e1896b184238bc5c084fb17ae2d9c74f8de715a222fc47f4dc3992e370c48e8b81156a38bc45c88c114f637a406f8ad11af922e645c8c971bc2270c7138b989bc322e45c084fb17ae2d9c6f088b9170213ec5eb8b67192e370c48e8a7b1d2a31c40418d7d0ffa28a42138b9e9bc3109c6f049c39386)) (q (ReplayFast.packedGroup 1 0x2d9a470c8e11baa2e0427d8e33161233f46e68cb116192c266ea88e11bb22c226eacdd50cea2ad2470c8e1156b2ad464b8a8304fe233a55acb81192e) (ReplayFast.packedGroup 0 0x2e041de8ab497032e044188ab497032e0427d88e117ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040200000000040081060000000000040461000000040400800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040200000000040081060000000000040461000000040400800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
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
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ _s 47 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ _s 47 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [5,8,34,47,58,66,96,101,102,106,114,161,162,168,175,186,225,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b29,b33,b48,b50,b51,b53,b57,b80,b81,b84,b87,b93,b112,b117,b121]) rfl
