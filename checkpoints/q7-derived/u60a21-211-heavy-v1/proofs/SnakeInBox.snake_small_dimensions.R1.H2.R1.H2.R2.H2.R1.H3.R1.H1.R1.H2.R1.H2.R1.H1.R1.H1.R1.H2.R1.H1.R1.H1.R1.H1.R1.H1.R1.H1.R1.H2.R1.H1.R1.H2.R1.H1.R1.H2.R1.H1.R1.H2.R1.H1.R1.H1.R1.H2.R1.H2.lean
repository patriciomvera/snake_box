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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4489645)) (leaf 68725718556749)) (.fork (leaf 4243837) (leaf 58384695))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 1158785629363652716749034913876)) (leaf 56138415)) (.fork (leaf 58399683) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 141303956119769)) (leaf 4522491)) (.fork (leaf 57105189) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 48453926946) (leaf 70927023808625)) (.fork (leaf 635) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 42334217674757)) (leaf 123710025179297)) (.fork (leaf 55528894341157) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 57285435) (leaf 103916265447477)) (leaf 4301323)) (.fork (leaf 4555201) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 46173003905)) (leaf 85214231765019)) (.fork (leaf 4432411) (leaf 54319569))) (.fork (.fork (leaf 44535523156041) (leaf 18143888220177)) (.fork (leaf 35736342732817) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 67626072694811)) (leaf 124808194449539)) (.fork (leaf 673482905652448238364382035976) (leaf 4276553))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 87421711769627)) (leaf 4456945)) (.fork (leaf 88521223397517) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 117110136348821)) (leaf 4358529)) (.fork (leaf 96214716899371) (leaf 55417431))) (.fork (.fork (leaf 55531042021381) (leaf 48185458718)) (.fork (leaf 4309265) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 58219437)) (leaf 439079592649)) (.fork (leaf 137997233119323) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4555257)) (leaf 1064700371882249584611865968782)) (.fork (leaf 1163737994057491022556762914902) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4465183)) (leaf 42336097181701)) (.fork (leaf 631) (leaf 66528440148023))) (.fork (.fork (leaf 107211712913411) (leaf 693292364427729395758477246472)) (.fork (leaf 58186665) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1084509830141125496230477217846)) (leaf 54876693)) (.fork (leaf 92918464454791) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 1228113899115955198962762645616)) (leaf 4473301)) (.fork (leaf 4211023) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 1247920940039705221737177874552)) (leaf 629)) (.fork (leaf 45636067449) (leaf 58384657))) (.fork (.fork (leaf 4571561) (leaf 136905641074869)) (.fork (leaf 123709622493385) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4292891)) (leaf 127008023060679)) (.fork (leaf 1134023806189555049689116655690) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 47832447000599)) (leaf 24740957888517)) (.fork (leaf 138003407855771) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 643)) (leaf 861672762837928402911926845468)) (.fork (leaf 58384693) (leaf 132506789404873))) (.fork (.fork (leaf 140202833862871) (leaf 62129722466349)) (.fork (leaf 812149115899509316028228730888) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 123709085556937)) (leaf 911196408632676376074215096368)) (.fork (leaf 58203051) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1262776220732490710621275799678)) (leaf 1129071441495734758279361364040)) (.fork (leaf 935920755438411884356153589818) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 141304358904033)) (leaf 4407799)) (.fork (leaf 439213826761) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 117110136316053)) (.fork (leaf 4210967) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4571575)) (leaf 120407194820635)) (.fork (leaf 70926889607261) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 53926305) (leaf 56351433)) (.fork (leaf 141302345244833) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4374849)) (leaf 123709890928845)) (.fork (leaf 18143888236565) (leaf 99513654517813))) (.fork (.fork (leaf 4489697) (leaf 136903761928345)) (.fork (leaf 4456887) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(monoC true 20 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 66528037642341)) (leaf 132507192058031)) (.fork (leaf 453979579121) (leaf 4440517))) (.fork (.fork (.fork (leaf 42817151055) (leaf 110512261243017)) (leaf 140204444672231)) (.fork (leaf 136901614297269) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 56875785)) (leaf 51944013910)) (.fork (leaf 35737416622125) (leaf 4342033))) (.fork (.fork (leaf 4424185) (leaf 43488321625)) (.fork (leaf 68727329169461) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 822053844696854088489839919116)) (leaf 58006419)) (.fork (leaf 57662313) (leaf 4440565))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 138003542139035)) (leaf 4309293)) (.fork (leaf 101716973494325) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4268551)) (leaf 653)) (.fork (leaf 29138736029701) (leaf 476665144109))) (.fork (.fork (leaf 135805190037703) (leaf 26941189365777)) (.fork (leaf 122606352326811) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 87421577420827)) (leaf 139103322218701)) (.fork (leaf 113811198697607) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 123709085573321)) (leaf 67626341195803)) (.fork (leaf 46734143692805) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 121510330736797)) (leaf 140200686117039)) (.fork (leaf 4473319) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 138003407790235) (leaf 4325717)) (.fork (leaf 114912858284177) (leaf 62129856716879))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 1124114240803434059977488121926)) (leaf 136904298930377)) (.fork (leaf 58384725) (leaf 139105066262651))) (.fork (.fork (leaf 128108608430249) (leaf 4260225)) (.fork (leaf 458812007165) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 120406926254107)) (leaf 250)) (.fork (leaf 1228113899115946189564484649072) (leaf 472235418401))) (.fork (.fork (leaf 120407060602907) (leaf 53746059)) (.fork (leaf 54494462076) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1138976170440675999679115264076)) (leaf 58384717)) (.fork (leaf 141304224751841) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 119311441666201)) (leaf 31339772813337)) (.fork (leaf 583) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 97318389293101)) (leaf 469282267927)) (.fork (leaf 136905775308983) (leaf 4260119))) (.fork (.fork (leaf 4292987) (leaf 38655893521)) (.fork (leaf 69826572574767) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 140200686117047)) (leaf 639)) (.fork (leaf 99515801968661) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4407779)) (leaf 435857973953)) (.fork (leaf 37934560485379) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 69827109511223)) (leaf 4571547)) (.fork (leaf 4424133) (leaf 43354087511))) (.fork (.fork (leaf 88521357598865) (leaf 475322802985)) (.fork (leaf 54303183) (leaf 688339999733990172990103502854))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 4292989)) (leaf 66526426865737)) (.fork (leaf 457201197817) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 42145980485) (leaf 33538661785629)) (leaf 125909315919971)) (.fork (leaf 130) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 68726792429613)) (leaf 105015105904687)) (.fork (leaf 132503030833297) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 136901614280873) (leaf 65424633258007)) (.fork (leaf 4522421) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 123708011454617)) (leaf 114912724066449)) (.fork (leaf 1079557465668652625655670014100) (leaf 97318524526737))) (.fork (.fork (leaf 4440523) (leaf 4506063)) (.fork (leaf 4424149) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 137997098901595)) (leaf 4227333)) (.fork (leaf 931005867408065628105368862776) (leaf 4407707))) (.fork (.fork (leaf 130303739125805) (leaf 46732801155093)) (.fork (leaf 827006209981051255601953816590) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4522453)) (leaf 4497955)) (.fork (leaf 51407077454) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 455724622579) (leaf 118207768879239)) (leaf 671)) (.fork (leaf 132506789388457) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 34636696870927)) (leaf 4358525)) (.fork (leaf 66526426865689) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 136904835915977)) (.fork (leaf 123710025162959) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 767577834835439091427274276902)) (leaf 1143928535060736335292688089166)) (.fork (leaf 136905641205941) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 585)) (leaf 58384669)) (.fork (leaf 55530505150469) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 140204310323383)) (leaf 55958169)) (.fork (leaf 120406926319643) (leaf 62127843418185))) (.fork (.fork (leaf 4440533) (leaf 88521357615255)) (.fork (leaf 4309361) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 107212249784323)) (leaf 98416693764227)) (.fork (leaf 70927023349823) (leaf 56498907))) (.fork (.fork (.fork (leaf 4563499) (leaf 4260113)) (leaf 470758843163)) (.fork (leaf 4424129) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 69825364418639)) (leaf 461765157637)) (.fork (leaf 127007083520135) (leaf 69825364353055))) (.fork (.fork (leaf 4538769) (leaf 1247920940039705221737177612408)) (.fork (leaf 4424161) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 96211495673871)) (leaf 4530727)) (.fork (leaf 1247920940039705221736103870584) (leaf 451160662759))) (.fork (.fork (leaf 70927023808577) (leaf 35737416605713)) (.fork (leaf 48933703852101) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4506057)) (leaf 4456953)) (.fork (leaf 121509793800269) (leaf 139104933028021))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 43085619283)) (.fork (leaf 4227353) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 140202833862863)) (leaf 48934106603603)) (.fork (leaf 4358513) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 141303419248833)) (leaf 455590388467)) (.fork (leaf 99517816021045) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 72018481422339)) (leaf 110512261111943)) (.fork (leaf 1143928535577249675705230868558) (leaf 4243757))) (.fork (.fork (leaf 95111044505613) (leaf 472369652513)) (.fork (leaf 51129237069845) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 461630923525)) (leaf 43432789811215)) (.fork (leaf 4440475) (leaf 4587979))) (.fork (.fork (.fork (leaf 4587983) (leaf 4276581)) (leaf 767577834835439091427274276886)) (.fork (leaf 70926084153425) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 53762445)) (leaf 4596271)) (.fork (leaf 1158785629363652716749034520660) (leaf 55810695))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 681)) (.fork (leaf 5014110) (leaf 119311441764563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 4440571)) (leaf 4309253)) (.fork (leaf 4276505) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 55450203) (leaf 136904835899561)) (leaf 87421577486363)) (.fork (leaf 4424105) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4473303)) (leaf 58383297)) (.fork (leaf 88521223381137) (leaf 141304224751857))) (.fork (.fork (leaf 70926889525313) (leaf 4424117)) (.fork (leaf 55401045) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 85221748859011)) (leaf 46843117578)) (.fork (leaf 50601672770) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 123708011454609) (leaf 5218911)) (.fork (leaf 1059748007188411278803332268172) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 54843921)) (leaf 18144022437905)) (.fork (leaf 105015642808479) (leaf 17044242358287))) (.fork (.fork (leaf 4276601) (leaf 4473289)) (.fork (leaf 53778831) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 118209782145159)) (leaf 464718308107)) (.fork (leaf 4571573) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 66528305913909)) (leaf 74225826193411)) (.fork (leaf 112711552868493) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 46734412161093)) (leaf 87421443301511)) (.fork (leaf 68727060930605) (leaf 132506252353743))) (.fork (.fork (leaf 58384741) (leaf 440690401997)) (.fork (leaf 106114751783085) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 141304224686305)) (leaf 4587989)) (.fork (leaf 4530727) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 56367819) (leaf 112705378295877)) (leaf 4522389)) (.fork (leaf 593) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 693292363247137775041065943048)) (leaf 53942691)) (.fork (leaf 123709085556881) (leaf 4260121))) (.fork (.fork (leaf 55614063) (leaf 950815326183454877938036244544)) (.fork (leaf 141304358772929) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 46574649350)) (leaf 52822711)) (.fork (leaf 44535388905489) (leaf 54483429))) (.fork (.fork (.fork (leaf 4489723) (leaf 127005338427527)) (leaf 136903762026697)) (.fork (leaf 55073325) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4260209)) (leaf 114912858317001)) (.fork (leaf 641) (leaf 53188935))) (.fork (.fork (leaf 112706183635021) (leaf 18144022437911)) (.fork (leaf 4227373) (leaf 861672761804897222335639683100))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 457335431929)) (leaf 4325661)) (.fork (leaf 140204578660475) (leaf 4456873))) (.fork (.fork (leaf 43756789853) (leaf 812149115899509319876720771140)) (.fork (leaf 665) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 29139004465157)) (leaf 4571537)) (.fork (leaf 141303956250817) (leaf 51132995575837))) (.fork (.fork (leaf 4374801) (leaf 106113677893785)) (.fork (leaf 4407703) (leaf 4522495))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 123705863954585)) (leaf 4440531)) (.fork (leaf 812149115309177476872504115208) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4292893) (leaf 1129071441495734758279226654792)) (leaf 53582199)) (.fork (leaf 83022322917507) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 48934106112023)) (leaf 141304224555201)) (.fork (leaf 4235779) (leaf 51272843340))) (.fork (.fork (leaf 4391269) (leaf 132507191861423)) (.fork (leaf 86322065793051) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4538831)) (leaf 140202833862815)) (.fork (leaf 48051224604) (leaf 4243813))) (.fork (.fork (.fork (leaf 476933612333) (leaf 140204577906811)) (leaf 4391281)) (.fork (leaf 48934106505241) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 57629541)) (leaf 30238650343447)) (.fork (leaf 128108608643271) (leaf 29140078338053))) (.fork (.fork (leaf 67626206978075) (leaf 4522493)) (.fork (leaf 135805189939383) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4538773)) (leaf 56171187)) (.fork (leaf 4571529) (leaf 4407751))) (.fork (.fork (.fork (leaf 435992208065) (leaf 53975463)) (leaf 4522465)) (.fork (leaf 140204713140347) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 106115557138605)) (leaf 140204578889919)) (.fork (leaf 99509359501333) (leaf 56335047))) (.fork (.fork (leaf 35738356211743) (leaf 4473223)) (.fork (leaf 767577834835439090877182820374) (leaf 88521223397525))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 577)) (leaf 58384685)) (.fork (leaf 4456839) (leaf 136904298930389))) (.fork (.fork (leaf 4538779) (leaf 96218610196615)) (.fork (leaf 100615985488007) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 58384705)) (leaf 85218258313243)) (.fork (leaf 4473335) (leaf 59930430972003))) (.fork (.fork (leaf 4292909) (leaf 4358465)) (.fork (leaf 57645927) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1257824460501553204927940493436)) (leaf 99509627953173)) (.fork (leaf 1119166711812874212685653246020) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 135805726941411)) (leaf 136901614280857)) (.fork (leaf 85214097530891) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4563499)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4374789) (leaf 62129856700463))) (.fork (.fork (leaf 55530505183301) (leaf 4325657)) (.fork (leaf 35737953558581) (leaf 4260151))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 625)) (leaf 443509318355)) (.fork (leaf 4587981) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4407727) (leaf 4243805)) (leaf 831958574674898568059919368264)) (.fork (leaf 4358501) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 443777786579)) (leaf 136905372803301)) (.fork (leaf 4456905) (leaf 4456911))) (.fork (.fork (leaf 96210421899303) (leaf 4227441)) (.fork (leaf 114912724033613) (leaf 55531042054213))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 119311307448473)) (leaf 134705812644067)) (.fork (leaf 106115691372719) (leaf 4571545))) (.fork (.fork (.fork (leaf 4227393) (leaf 56515293)) (leaf 106113677910169)) (.fork (leaf 56908557) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4440501)) (leaf 4342043)) (.fork (leaf 693292364427837485998026178580) (leaf 24740957921293))) (.fork (.fork (leaf 4506083) (leaf 55024167)) (.fork (leaf 792339658304644129070137081888) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 140204578889967)) (leaf 1138976170883411369896697167948)) (.fork (leaf 4243795) (leaf 4424081))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4473257)) (leaf 141304224751809)) (.fork (leaf 85214231748619) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 18144022454287)) (leaf 55056939)) (.fork (leaf 437334549187) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 55777923)) (.fork (leaf 141304358985975) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 66524279136309)) (leaf 132505178546321)) (.fork (leaf 53205321) (leaf 53401953))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4276569)) (leaf 135805190037671)) (.fork (leaf 473577759523) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1049843277800703140339202981928)) (leaf 4210999)) (.fork (leaf 443643552467) (leaf 95119232573485))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 123705863905425)) (.fork (leaf 80823433846787) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 128107668906181)) (leaf 4407783)) (.fork (leaf 140203907735727) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 54352341) (leaf 4489665)) (leaf 41877512257)) (.fork (leaf 4342047) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 66524279119897)) (leaf 99513654485013)) (.fork (leaf 4588027) (leaf 4456855))) (.fork (.fork (leaf 53565813) (leaf 460288582399)) (.fork (leaf 139100905971885) (leaf 95110776004621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 103915728511021)) (leaf 57088803)) (.fork (leaf 141304358985951) (leaf 4522487))) (.fork (.fork (.fork (leaf 51809779796) (leaf 85218258296859)) (leaf 139104127393965)) (.fork (leaf 4497955) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 62125695688749)) (leaf 127005875314855)) (.fork (leaf 4588017) (leaf 57252663))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 452771472107)) (.fork (leaf 1119166712108040132263515553860) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 649)) (leaf 45631544647683)) (.fork (leaf 117111747322053) (leaf 64328208916533))) (.fork (.fork (leaf 139104664330421) (leaf 673482905652448238364382052360)) (.fork (leaf 473846227747) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 125909316690019)) (leaf 91819355463811)) (.fork (leaf 4260169) (leaf 4505987))) (.fork (.fork (leaf 54663675) (leaf 4440451)) (.fork (leaf 645) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 53286355050)) (leaf 1015176725534081272640691126410)) (.fork (leaf 42334217707533) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 53598585) (leaf 437468783299)) (leaf 473980461859)) (.fork (leaf 655) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 64328745918563)) (leaf 131407277777123)) (.fork (leaf 4407767) (leaf 4456929))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 85221614641283)) (.fork (leaf 1228113899115955198964373258352) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 469148033815)) (leaf 4440573)) (.fork (leaf 575) (leaf 57826173))) (.fork (.fork (.fork (leaf 4325659) (leaf 109410601984131)) (leaf 4268551)) (.fork (leaf 4325725) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4555261)) (leaf 111610833232003)) (.fork (leaf 4325697) (leaf 141304358985967))) (.fork (.fork (leaf 118208171532423) (leaf 4456919)) (.fork (leaf 66526426767385) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 14844950634499)) (leaf 965653078595662189055595044870)) (.fork (leaf 4489679) (leaf 133))) (.fork (.fork (.fork (leaf 4358521) (leaf 931005867666333557036501762104)) (leaf 1267728283084220674327277207680)) (.fork (leaf 123709085196433) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 35736342732825)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 1005271995260933923337441165334) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 109411004637315) (leaf 742796666782183246296282071052)) (.fork (leaf 72019286728707) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 136904835915945)) (leaf 955748349207967563039883952259)) (.fork (leaf 44) (leaf 4522489))) (.fork (.fork (leaf 106115288719541) (leaf 4243739)) (.fork (leaf 101716973658265) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 464584073995)) (leaf 4596271)) (.fork (leaf 4506031) (leaf 4440499))) (.fork (.fork (leaf 56548065) (leaf 4424141)) (.fork (leaf 136905372803303) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 4489713)) (leaf 98)) (.fork (leaf 4210971) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 51129505521691)) (leaf 970605442699177659059233914888)) (.fork (leaf 101716972740661) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 68727732084829)) (leaf 851768033450251791294591041608)) (.fork (leaf 58022805) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 4571585) (leaf 114912858317003)) (.fork (leaf 132507057627309) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 123709622460577)) (leaf 35737953542169)) (.fork (leaf 64328477483107) (leaf 4456897))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4456849)) (leaf 35736342700049)) (.fork (leaf 105015105871919) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 123705863938201)) (leaf 56892171)) (.fork (leaf 52212482138) (leaf 440556167885))) (.fork (.fork (leaf 132503030849709) (leaf 66528440164439)) (.fork (leaf 4407759) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 114912724066501)) (leaf 4588031)) (.fork (leaf 647) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 980510172086854270676569718796)) (leaf 792339655980340863884071403552)) (.fork (leaf 4555177) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 812149115899509319876720754696)) (leaf 66526426882133)) (.fork (leaf 4522497) (leaf 120406925860891))) (.fork (.fork (leaf 44964896879) (leaf 139103053717709)) (.fork (leaf 615) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4571571)) (leaf 4260177)) (.fork (leaf 139103322218653) (leaf 4276531))) (.fork (.fork (leaf 140203773452463) (leaf 1242968575382764907674482425974)) (.fork (leaf 131407143526567) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 836910939368709853920291733522)) (leaf 96218475782191)) (.fork (leaf 62127843385361) (leaf 141300197744801))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 47245819920)) (.fork (leaf 123705863938193) (leaf 1143928535577249675704961974350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 127007486189767)) (leaf 4587977)) (.fork (leaf 47834058006599) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 633)) (leaf 1143928535577245169356555534414)) (.fork (leaf 458543538941) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4522395)) (leaf 121510330736837)) (.fork (leaf 141304358969569) (leaf 463107498759))) (.fork (.fork (leaf 450892194535) (leaf 55827081)) (.fork (leaf 437603017411) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 92919001325703)) (leaf 136905775440087)) (.fork (leaf 106113677861009) (leaf 442032743119))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4227381)) (leaf 4407803)) (.fork (leaf 4473315) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 58039191)) (leaf 101717107974313)) (.fork (leaf 464449839883) (leaf 125906229502117))) (.fork (.fork (leaf 53017886822) (leaf 141304358969537)) (.fork (leaf 822053845287203943693542785036) (leaf 51133264076869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4243741)) (leaf 40669405231)) (.fork (leaf 141302345474209) (leaf 4227345))) (.fork (.fork (.fork (leaf 54696447) (leaf 54499815)) (leaf 106114751766697)) (.fork (leaf 4227429) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 5021876)) (leaf 673482905652376172523805573128)) (.fork (leaf 53823291506) (leaf 41743278143))) (.fork (.fork (leaf 134702591025205) (leaf 172)) (.fork (leaf 54532587) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4342041)) (leaf 123705863954577)) (.fork (leaf 1049843277800734667185862017064) (leaf 95110776053773))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 119311441764553)) (.fork (leaf 136905372803273) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 140203907735783)) (leaf 1049843277800734667185996464168)) (.fork (leaf 68727597867061) (leaf 123708011454621))) (.fork (.fork (leaf 130307497500845) (leaf 4424073)) (.fork (leaf 127008023044231) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 438945358537)) (leaf 1247920940039705215139034103928)) (.fork (leaf 469013799703) (leaf 4243789))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 99517815234611)) (leaf 1084509830362490931463398277174)) (.fork (leaf 861672762837928402911926845516) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4342101)) (leaf 822024830477183337389646970892)) (.fork (leaf 44535523123217) (leaf 121510599237781))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 68725718491165)) (.fork (leaf 1129071441495703231432567619656) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 673482905652448238364382052364)) (leaf 1084509830362490931464203714614)) (.fork (leaf 464852542219) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 55531042086981)) (leaf 110510650499207)) (.fork (leaf 51132727140365) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4440525)) (leaf 131407143362735)) (.fork (leaf 70927023825015) (leaf 4473271))) (.fork (.fork (leaf 4424177) (leaf 140204310323415)) (.fork (leaf 96217938911367) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4358445)) (leaf 105015105675311)) (.fork (leaf 132506789404841) (leaf 478410187567))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 458677773053)) (leaf 463241732871)) (.fork (leaf 58384761) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 86322064891931)) (leaf 4399639)) (.fork (leaf 57613155) (leaf 4587991))) (.fork (.fork (leaf 136905372803241) (leaf 5021748)) (.fork (leaf 24740152582149) (leaf 4506059))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 139104664461493)) (leaf 4260161)) (.fork (leaf 99516339658901) (leaf 470624609051))) (.fork (.fork (leaf 4571523) (leaf 54335955)) (.fork (leaf 139105067245805) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 132506252353737)) (leaf 911196409186092209084383756336)) (.fork (leaf 132505178595533) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 58384665) (leaf 56711925)) (.fork (leaf 4506061) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 55630449)) (leaf 46732801122309)) (.fork (leaf 623) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4506097) (leaf 4292941)) (leaf 4440493)) (.fork (leaf 53959077) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 55040553)) (leaf 454248047345)) (.fork (leaf 56187573) (leaf 4260217))) (.fork (.fork (leaf 122) (leaf 827006209390692394298373619726)) (.fork (leaf 4243763) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 62126769446957)) (leaf 693292364427837485998026178568)) (.fork (leaf 34636696870935) (leaf 39192829977))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 56924943)) (leaf 55433817)) (.fork (leaf 4276533) (leaf 1005271996146404661023355322390)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 118211393151111)) (leaf 103915996995637)) (.fork (leaf 4309329) (leaf 54628696190))) (.fork (.fork (leaf 42682916941) (leaf 698225385127853240133640929290)) (.fork (leaf 68726792233005) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 13 4 (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4538849)) (leaf 35736342749201)) (.fork (leaf 100617059377319) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4374829) (leaf 7129)) (leaf 4227357)) (.fork (leaf 141303419248849) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 88521357615247)) (leaf 931005867666333555936184696888)) (.fork (leaf 128106594902153) (leaf 4334095))) (.fork (.fork (leaf 57056031) (leaf 125907840344261)) (.fork (leaf 940910596906454227163330347068) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 44535522664463)) (leaf 4292939)) (.fork (leaf 95115071037453) (leaf 58384765))) (.fork (.fork (leaf 94018647187587) (leaf 123709622067353)) (.fork (leaf 35738356211759) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 47380054034)) (leaf 452368769771)) (.fork (leaf 76425118900227) (leaf 38521659407))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 99513654485043)) (.fork (leaf 457066963705) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 97318390276241)) (leaf 70926889607285)) (.fork (leaf 461496689413) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4243787) (leaf 132507057823917)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4210975) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 125908377215173)) (leaf 123709622509769)) (.fork (leaf 4489725) (leaf 4440469))) (.fork (.fork (leaf 49796268086) (leaf 57731139264581)) (.fork (leaf 56531679) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 127005338443943)) (leaf 114912455172233)) (.fork (leaf 127008828317795) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 841863304062557166928214392852)) (leaf 57269049)) (.fork (leaf 4432411) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 99509896421429)) (leaf 1109271653573455062324326301760)) (.fork (leaf 95117218521101) (leaf 4538829))) (.fork (.fork (leaf 123709622493337) (leaf 4235779)) (.fork (leaf 99517413531813) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 454113813233)) (leaf 45501833335)) (.fork (leaf 53795217) (leaf 55990941))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 473711993635)) (leaf 54680061)) (.fork (leaf 4243835) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4366867)) (leaf 96214716899343)) (.fork (leaf 136904298930329) (leaf 5014111))) (.fork (.fork (leaf 4489613) (leaf 53002939)) (.fork (leaf 4571527) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 99509359386645)) (leaf 130304007577645)) (.fork (leaf 53008689) (leaf 51129237069837))) (.fork (.fork (leaf 59930162520133) (leaf 476799378221)) (.fork (leaf 455456154355) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 141304224768237)) (leaf 132506789159081)) (.fork (leaf 100617059360903) (leaf 47782756376))) (.fork (.fork (leaf 134704738771141) (leaf 132505178579089)) (.fork (leaf 4407731) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b625a9cad7062a2b625a8cad7099e2b625a7cad70d8e169a5a6cad707be169a5a5c62b00e52d264508ad6968f16c456b4b4584ee2b5a5a1c62b12752d06315851a967f18ac2358338967b19cc56c4b3b87122b6259cc04115b12cde4868ad8966b185456c4b3385ce2b62598cad9006209aa4e4c9c915b12cbe56c864304d52cb64698ad896571d6456c4b2988b62b62593c81315b12c9628c8ad896470e0c56c4b2195ae194456c4b1f95ae0c6c56c4b1d8f622b6258dcad909a62b5a58ccad910fe2b5a58bcad90de22b5a58acad708062b62589cad9017a2b5a588cad911be2b5a587cad90bde2b5a586cad9057a2b5a585cad9122e2b5a584cad9048209aa583cad90dba09aa582cad904b22b5a581c40f15b12c060628ad895ff23b456c4afd8bf22b6257dc2c915b12be63b68ad895ef18ac0d84af58bc6131428086bd043e1fcc09987a110460fbc0384af18ea209d2567cacf0a160a9a579c80b0bee136c4c7852507fa2bcc5678a8d15de0b6c20682a70646142c219824902262bc2579c29b06e60a9a578c499038d263e3f48a8d131d2bb611d86d914f629fc3f7498f9096071a577cacb125e27bc4f6823102ba18dc568499395c6264c4c8898b15de26444c5898f04ba28d451c8aed0b412bbe4778a37147a09742d0864701652bb656a864704262bae46a8ae98a3a242a4c7cae3061e02cc36d86470a3a16844858a3f04262b5256dc55f0a4a0ff41b982a695ab25944b3882d08ea01f4216498995ca2b8c4c484cd11aa14743d380b315aa242c109807d15b611d44c28a3904b92b6e2f484cd11aa147405987a715b526265718ae50f4e13340598989131e2b9e12e8a350b412b962f48ae383a62b864b4896715c209fc356878905c6084c477807d141611d2570c42d12ca20b45028a0708ea23bc2df82e30d592b7e14d837307f92b762d0898504b92b6e2d08ad5147e242c23a821300f92b5e4538ad695b316dc56bc6bf07a92b5656a8985131a097451b88ee95ab168451a8a3d04ba261c4774ad387d227ac3674ad187d22ac43674acf918e2b364308acb925e0c02564c4bd09d12b1e0b084e8958b218c2744ac3846613a2560c6cb09d12afe1f184e8957b0ddc2744abb91fe13a255cc60309d12ade0fd84e8956b13a4136818e956713a43e8818e956313a419e818e955f14cc2d34aad83ce169a555c39b0b4d2aa602885a6954f247c2d34aa58a261c2a551c1c90e152a861bd870a953f00ec3854a9d92061c2a54dc60b0e152a6616e870a952f1dfc3854a9589161c2a549c7170e152a46211870a951f19843854a8d8e16097c20d4a8b8e1623cc20d4a898e161dc420d4a8789d206a40694a8589d20d440694a8389d200640694a8189d225240694a7f8e161c4c19c4a7d8e16108419c4a7b8e16035c19c4a798e161f6c19c4a77917a169a53ac2b90b4d29ce3b085a694e304542d34a6f903e169a536c5270b4d29ae0ed85a694d319e42d34a67871a169a532c0490b4d298e1ba85a694c3169c01b826a94bf169c23f826a94bb169c419826a94b7169c0fc826a94b3169c349826a94af0f240694a558102034a529c8af01a529462e280d2949f00740694a4d8cb2034a525c32101a529263de80d2948f102c0694a4581a623a43e74a4381a60b143e74a4181a611c43e74a3f81a620a43e74a3d81a614d43e74a3b81a607a43e74a3981a60e743e74a3781a6014c3e74a3581a624843e74a3381a61c6419c4a3181a6109419c4a2f81a6036419c4a2d81a61f8419c4a2b8c8a169a514c30d0b4d289e3d285a6944b0ce426580d294470ce40b780d294430ce443a80d2943f0ce42c580d2943b037c19c4a1b89e60ce250cc1ab0671285e4a58338942b194c19c4a13863a0ce2508c7b30671283e19c88250001283619c81e10001282e19c83930001282619c804d0001281e19c861f0001281619c82ef0001280e303818e94030b5c0c749ff80da063a4fec89b031d27ee138818e93f31c440c749f7883e063a4fac18f12ba13a24f9c18f0cd213a24f8c331031d27be0c7826109d127b60c788f909d127ae0c7877709d127a61e7826a93cf022c13549e5917209aa4f1c5d104d52786146826a93bf1cbc13549dd82fe106a4edc88b083527662cf841a93af096c20d49d58dfa106a4e9c41b0a721c2a4e8c18f022e1f3a4e7c18f10421f3a4e6c18f0a521f3a4e5c18f03ba1f3a4e4c93904d5271e0a4826a938b213c13549c38aca09aa4e0c8b304d526fe2e4826a937b0a2413549bb84d601ac2d349b984d622642d349b78b5609aa4dac26b04de169a4d9c26b0fa6169a4d8c26b032a169a4d7c26b0cce169a4d6c26b0196169a4d5c8850f9d26a612787ce934f1bd43e749a591c61f3a4d1c67f0f9d26861ca87ce933f246c3e7499d85e21f3a4cdc7cf0d76034a4ccc7cf0112034a4cbc7cf116e034a4cac5cf0f9d264e3e780e901a526463e784fd01a5263e3e7836301a526363e7802701a5262e3e7893301a526263e7830301a5261e3e7879f01a526163e784c101a5260e3e78473000126063e78121000125fe3e7882b000125f613582df0b4d25ee09b826a92f3210413549778aa209aa4bac20b04d525ce351826a92e30edc135496f86b200024b6c01f000125ae000850d067125a600083ab0671259e00080690671259600088950671) (q (ReplayFast.packedGroup 6 0x1f72679cae3099a110c0c04cf18f0e2fc2677c41716b62242674cb95165e33a2676c7470b5a03f2675cbb31556094c458891099d31f9c594853a99cf2e2c07e4ce5907e1c52671c2310bb133860b487971125337e53c8a7b03c933761608959151d336e5c4874e99b3054c4614cd794ce2e5453b89531036137c394891099ab2e5453b837109bd311619987c895e30b6c62581eb029a0a3c0158587101e2bc436a8af318892b7e55883e915be0a9a669c3a119a31abc1654c15982a1f22667cc13001533362218bbb0b41332e01485af123931fe0b48c7e99932f9c0f84c9582d23252617c80b0a4a30bc1fe4cc78daa0412662c35f015930be55a8c2f13d61b3c1538bbd19870dcc118829a99832cec4af4cbd896a32f260bcc1711ad32fe22483e1197b15fc3cc8ad29977202c54681af054e24fc0e388dd197319dc10b4cb78d7a03aa65ac2530ac132ce14e800913e132c63f484da994b167417b8ca4995f323c1fe8525101532b65d2895e995724fc05c4ca989aa066a653c48f0e29329653c8a7b14fa323464c84449947263c26d4ca18ae21cc41024c5398a6202a64fc7dd0e36138a64ec0a307d22b2c2ec4c9b86e2017264ccbe10bd5325e2b8843d0c7e08e403880a9126e1a743d087f310aa30ec099851104e6101405a8c8c992b0a940274c9388921b3c648c79907c1323e25a823105360dcc1534c779782157c21983230bee103426d82db0fd231dc3594c8d88c629840864c2189de3082572c18715c92b3e56785949897312c12b4c27984e1262568c4b515a131c663887fe9917237449f82a698f731ec48e4c89800611943354c8784ea321628a86a099070ccc2884c8188ca000a61fc63f08d230fa63fc807009d31f61b98c5298f7101c60c889298f32ee42954c7795660fa4153880b0afe19dc224893f11b931d63d083ee98e712943984c718d9e1e643644c6f818231b6092833a985b2e8c6164c6b884e15d40e74c69866617d2633c44915a30f842bf879915a131965ce868498c70ccc45a4b43943e2d0a5e0cbc1054d3186374874c98bf0a4c3234c5d826601c42528239087a18fa617cc2f054d316e252843c98b318fc61f4c0198022b845f886fe98af09344724c558cee1aca629c3fd0a492fe65fc888e98a32dcc4014bf1969a2fc2627c35f05153136149812700be15da56ccb9115b12b5e475892295b30ef43548ad902322b5a625c94f05020504613cc27159e092261dc0a90f4230ec3f94c498c7e1b52623c3f5061e0a4c61acc350aed311631f839f188715c421e4c41982a17d261fc23900e12b361b98acd014530f6441875c987715c442a843d026618fc61b823904e601c261cc4d50c4530de4808b5d0c0930d602f87dd024e1c6c271841098671044093805e98630d7c0a14c2f95660fa456fc80b15962b7c2924c2d946629fc54281969857223c614c6c1019214fc4934c278226202a612c14306be0c92611cbb3086130862d18ae591ea07cc31683d915c9307e5dd84430d82249c29f80c9111e036c35081cd0a2a153c38d84e30822049c02f85770526191c46a851d12d223bc485821317d609d260ec13300e221541f78c1b8fe61e8260cc4d50321305e3a182c297bb29a45148a8715022f7260ac3331035304e232810e97db28a45f64c1197ca14825eec5ff0a3e2f740c24c0f969a062a606c22318171f740cf871b0f8930264b2882d085a262422186c1124e14fc064888f01b61f72603c9f3075d2a2e5a78a8b064a196c16088e10eca143c59f8a1f1446298a602c4e7142a099a601c971170e0bec4d2c14f134a08825e4cbc911dd300646a84cd08862ffe36087dd124e036c29f888f01912ff6502847497f7147436d825c97f3036c3ee4bf78e6e08442be8a29169e0c142ff8be903152f4e5e9896297d30cec5f4818497eb2f9c40d4bf3976621342ce891097e32dac3e54bef8afa1f2a5f6c5ff03092fae5048a0d15a92fa644181a497cf0ccc4b14be58e86235a5f1c10f08ca14f25f0c35f07b52f7e441834097bb235c3a1895a97b713542764bd985862f5e3a181c497ab17d45e9c33300252f464b1833312a52f3e507896911dd2bae4c289870b4223bc3238aea979b235428e4bcb95c6133422181809793242c1094ae583021fe40b88ae4978f0fa41538acb178b0a6c1b94bc3977a1b3a5e0c23105360dcc1fe852510152efe224857f07d12ef6497863695972b2c0ae4acd959a02725ddc7a715c92b8e0598ae295c3205c5704bb9812623025dbc5d505212ed6399843e976703b43fa4bb18a0a06ea5d7c36d005d2eb618587a2975713240b64ba990e616225d3c23b0db12e961f980ae974723442f24ba1855a1d5a5cfc45902112e761c0803e9737241c3074b9985c21e025cbc49102712e5642185529727083c3534b91877601e25c7c0dd0fc52e361a68014971725143274b8986321eba5c3c87d0b312e1612586ee970705cc56b4b8190ee2b5a5bfc59115ad2df61228ad696f71b9456b4b798c56080a5bbc62b0d352dd631583b296e72b5c1e985a696e32b5c04885a694ef29dc56b4b6f8a062b5a5b6c1b915ad2dae1b58ad696d300b456b4b678c822b5a5b2c30915ad2d8e2638ad696c305ac56b4b5f84f22b5a5aecad70e3a2b625adcad7034e2b625accad706922b625abcad712822b625aacad70c9a) (ReplayFast.packedGroup 6 0x38be2a586169c5b152c08f4e2b8dfe08fc1584e298dfe0fd42304e278dfe23545704d0191de17ec1c3813c9a2323bc2fd8d111a0138963a18835156d388e3a18011151d38863a188a316bd387e3a1850f14c538763a18255148d386e3a185f3167d38663a187849c2f1d0c20e4e158e8605e2709c7430c1138463be8c069c1f20e46034e0d8cde301a705c0d513e138260cc89f09c0f251c58e4e0585a22c72701c1fd136d38061d689b69bff11f44db4dfd86a635626fdc11d1a2937e62368d149bef1d9c68a4df58a5e34526f9c5451a2937c642889949bdf052c4ca4ded894626526f5c72715ed37a627c8af69bcf019c57b4de58876351a6f1c7ed1a8d37860968ab69bbf0b4c55b4ddd89022ada6edc0a5020537663ef8a8e9baf16d45af4dd587722d7a6e9c80114c537460be8a469b9f221c5234dcd80f625aa6e5c27d12d537260d788889b8f1e840544b9f87ea042a66bc91517662aac3ba8cd698ff2e6c63f4ccb9736332a676cb8b19d92ef65db8bbc934b2e1c4d24ca5973e3292660cba5198137165d280049b872ecc4884dc1976619d26dfcbb30c3136f65d9838a9b772e7c14a4db9973e11126dbcb9f0e7136d65cf87fa9b672e2c4664db19742150a6d7cba100c536b65d4849a9b572ea40a24da9970e1e4a6d3cb8d006936965c888109b472e4428b4da1976e12ba6cfcba5090536765db87069b372e943bd4d99974a04c26cbcba505a936565c5808c9b272e9c3f74d91974e0d826c7cba701c936365d381b29b172e6c1cb4d89973624726c3cb9b03c936165cd804e9b072e6c298496b92d610aa6c0cbb7125535fe5dc85cc9afb2edc2d24d7b976e033a6bccb8b01f935de5c582a29aeb2edc17c4d73976e18c26b8cb9b07a135be5cd88ba9adb2e6c10e4d6b96421eaa6b4cb9f07f1359e5d980e09acb2ecc27b4d63970e08826b0cb9b0ad9357e5d987229abb274c3e04d5b970e215a6acc9990f69355e5c384a69aab2e1c2b94d53970e053a6a8cb9f0b1d353e5cf86e29a9b2e6c3404d4b976601126a4cb870309351e4fa89309a7f2cbc69f4bbb972a2eea68ac9c91a292bbe5d28aee99bf2e6c66f4bf1971e2fc261bcba5186d33be5db8cee969728b45a54af7960e2bda603cb31180d34165c58d049807271c6014cf194de33c26a2cbb305d1350e09988550fe5350623285789a7f2e5402d82250a752b9e65d851d15ce0a4c0c04c4d97221d52575cb9108ad321661586a10fba073428a854f190a1c6c10984e315d61044626818097df2d345c7821117dd34f619986d69a770da411c4d398fee26f46744d378e3e323269ac219050e349a699c4890fe61a1c35e4d31967e0d7c3b24bfd973e03c2680c5bf04fe259c5fe8d0099b31c043b983a719b134be0158d03851e2b4e0a68adb83d6312e62580c306462b6c14d8ad30866340c2af4c2198421f72696c323081930ae3ee8c2b179534ae3128cf7811e2f3e2808af1898a33d62f18acb95960ed467a498f826a307e60f898f1a422bc2681cd2105b5307e617898e959700f4350837f1595302660486a10a2a283c13a49898302281c4c44c098302281c6044acb95d209d2642cbeb04e9311e6238c851595311e506827498fb060450289899a02110c4c44acb830228146044cbd976e099265dcbeb0426283c485896911dd349e3738ae90d4200f42f184c50a02023c3128a3b1a4e0b6c16388891976112465e88fd10162b2c14d8c7d09b623ac49186bd0fe61e8405481cd0a9e28d45f58213141e1f740c08c47183e042c2d08d03179e242c2308ae9107e33dc38a4d29941234044c4844303012ef659b8285095d33de46d83fb0dfe17ec4e18cf6997b32f41f04d27946a27b41f48ae90d4200f42f184c50a02023c31289ef0fba1b3c6938bbd111215fc2248cba9a4f28ec51b876b058e248c16d86bd132206043f985a10f4202a460f4d25973e141a56dc43315b6202a691c5b3065934864f789ed1781347e4b489670c4e0a7410d89949a3b2e444224d1b97721ae2571cae304b92b765108a230ac1343e4e98b07162e343a5ddcb2f01de26f40f74c01941209d428a86a1171606044238c0099e733cc0c08443099a2eec46a85a115c2261437f85ed04b92f2e0c08a411476110c5e58bbb15b934661cc84309a2f26f4597879d07321c8c0f78cd199a20f12572c0db15c934564cb81e29a2727444e589e309c2125a688c90b0ab1343e3e08b15033a2bdc25b82829a1b232434a89b69a172e442aa4d098ed6248a67cc6bd0fe52b3656682a6983702a435e8c1a932717dc1cf8571087a18fc36a8ab512d609d408281810a9e3024350851501521e843f986bd124623ac16d899319f21f72683cb9f14f629f414a4d05889e2c542f04cf1971e33c2681c13d12d20e1c477498f8abe10cc19180c303d60534147802b0b0e203c3a886d504ea18fc4c7843d09b615c42fb839e9a0310b44b2882c99ff2edc3c5844719dd2f065e08cfd95be2f0a67dc6af07412b4628a820895df11244e589cf13da27bc5778ad10bb209a40518b37032533e638d829309c630ce619857699ef1fdc6744ae7861e235436d864715cd31f61538c7d131d2f165778bc5054d2ba65048c0903012bae5218a4114760c3c575825d12d21b6c57488ee95a72ad45598acb84622b2c5de8ad29857036c6154cf59842))) (q (q (ReplayFast.packedGroup 6 0x2b447a98bf918513d4e75389711ea63c444b88b07165e0f0457f8f550d1224947328d151d7e03bc07d8e6d13fe27c27aacaff078225c45838b2f1b5221943a28ebf05962bdc4ee89b69ea72b8c51a8ccd085e1fdc0838ebf059633ec6d44f139d523c4a7a8cf4317e13d3e6458c549e9b33e465b80ff18e9330659d8cc09e971d8c0ef8f499a8631d27a3cb291af13d16600848d1e87394419a4f4192e236a279fcea917f53cf64df88fd0d223cee6d488651d7d3ce66218dc71d3a3ce47918d429e73310c6e38e9d001e350a798cea91e613cde5328f3596da3012799cccd1d4e26145714f3195c23cac7134f2f94d22db45f74f2d973e24f4751898518413cae4c28c5e9a5734246958cf91b8e3212794c8091db13c9e2cb8c069e4b2cf476c4f2392f22c0c6f34cbf896a32fa660cdc5198210545d14f2197f230a278fcdc71e1d3c7647e84b51ce22efc67180251666384278dc7491b253c666248cbb1e0224f44c58ea5146a3bfa78bcef519153c56754899113163c4a77dc9d113963bec74e4f139c4e2b8451a8c5e9e232644666898b146a3a9c5714f0f839a321c2a78f0d986a3be2785ccbb1c453c264c58ae31e0226447518bfb1976312462f8f078a9e30d277fcf0113223a8c7138e2918be32ec6198c491dfd3c164f789ed1e07338c64e8ab11785282e6538c9f186626444c58bcd1def3bdc62f4d119a22282c2fd86130279282e5038a0b15a93c066918cd89dff153c64f4efd96ce3ada77dc13f136a212277cc99113162b9a77bcea9146a2fea77ac9ef13da12d46334c7b97362d3463d4ce98ab62e1c4e18ce919a61e4a5fbcb87171e2fda779cb2f172a0dbc29d4c95892a2e6c64a4bdd970e2aac5ee4bf3955229ac5f94d5d96121abc0068d5c9de32c242a089551ab93bbe58585410cf61872628c9f3024a232c6284eed961222fc1a18d5c9dd713ac43d80ba9dd30d7c1ff80ba9dcf2c2c2ef804b0c393b96584854b0cba3572771cb0b0a960e3c30e4ee193e61d0c2258c509ad71d0c3248d6a9dbf1d0c37580ba9dbb2c240ce8d5c9db72c241938d5c9db32c240c68d5c9daf27cc14f8c509dab27cc04f8c509da727cc2ee8c50977b2cb45de4ceb8eea29ac6754cff87d61e3467f4d138d8a25e46894be994de2e3c5b68a29169a2e1c30884790fe22fa41334ce1969a2e3c24a8ce09da328bc5c482aa99b728bc66d4ecf976a15ea766cbb502b13b2e5cc8a7b02cd3b2653d8b9910d131964e88c649d8f272c5d587ac9d8b272c5d584d09d87272c5d5831692ff2e244bf87d89d832cbc5ca805a9d7f2cbc5ca83a29d7b2cbc5ca81ee9d772cbc5ca853a9d732e5453b84de9d6f2d345c787ca981f2e3c6074eb5969a2e3c4494c05971e2d346024eb3971e2d341334eb1971e2d342734bed94ea2e1c5f64eaf95022eac3554b9d94fa2e7454386f6930729f45ce8a8704a12e8e5d1898311f52d2e58287430d3e2d2a756cb05107a2d2a755cb050a9a2d2a5a1c97d037e2d0a5bbcb9714f22dda5bacb9714f22dd25bccb9714f22de24c7c7dd033e263c2d9866495cb1f74572819e9a471f744c78d2298bf060462f85a0999b33340c04cd999b20602754c18105260c3a753c18108861332752c25d0dfe16342304ae184ba1bfc36d8ae0984309742c6810a99570a9c655874c9987330c1534cc7854e0c4c15b4cf785b6122467b88eb00a934b616d84331a592b5e56b82da9a5734ac16382da98e704cc1028adb18e52bc6099820515e221540754bcf979e087c0994c5b82662b6c62d4ad395a6174c1024cb7840a32dc5784d0384ea1a746818369198d34be13a80711a5e21b40824ad184ea1c545688c20989309d462481049d4700cc2d04c7198e20fa2648c0a30d9e324439f4ce399c6028a625cc4b0a6e1222750c687091134ee34e80711a0634ea74fc69d00e22b2c49b83ee9d3b1a7449b80a899eb33d4183869c98eb01c463a8aca9973202c65c81c6959f202c3a68acf0a49315662a880a9d37202c0238082983f212c0e34c27984e071a653cc1f194d26de3578549136d2bde357843515ed3a6635782ce9d2f1abc1e24e958d5e010a58ec541069e2c72749c54101c62bda748c54103e93a3e2a089129d1b15043104e8b8a8208d255bc1250ef22ada744c12512c12a3e23281a3151d298e23280f914c52cfe23286f3167d3a1e23287b69d0b11941754e8388ca0fda740c3330552040a73fc333068e2a3a5afc33300ea2d7a4b5c3330b7a25aa73ec333017e2cfa73dc33305f939e6199870e9cef0ccc0584e75818e04bc4db4995818e1e3c4ca4e73818e0a0c57b4e71818e23c2737c0c703d927c645f87d713e139b645f8837136d301e45f8485180d39ae45f84a09cd322fc10a4e67917e04aa732c8bf0bf9398e275820d16bd3986275874114c5291e27584d9148d397e27583bf12d539762758177167d396e275823c9cb313ac4384d4786be008c6a34e5786be151c55b4e5586be114c0814e5386be1be45234e5186be1c844b54e4f86be12c2726c35f0c79392e1af83ec9ab3177c18f8d589c93177c10d89949c8f177c1884e458bbe0ec2721c5df0e0939062ef84929c7f152c19f89f09c7b152c00b8b1c9c77152c2b589949c73152c1008c069a2b152c4138d149c6f152c3f58af69c6b152c4a14e338a961c32718c54b04c5) (ReplayFast.packedGroup 6 0x323c6298ca315ae33e46e381cd0ebe33927eec9731ac53f665e08fd918663f747d88bc11fa2348c66c8cbb1fb63f3a7eec17513113f6e6298cc315be2f0c64788fd165226f469f4fd988ce3c327e8cfb117823f5c7e88c3308ce3c327e8c17513113f5e4de8c531a46336449e8c8f11fa32ec7eb8bab1fa23b0475f8b17162a2ca470689b51be62fec75287f703b23a8a7ebc32b18a6330c4f58bc31a46336464788fd185e2bcc1cf8ba91976283c53f8a0d14f2164c2338f0d1ca6396c6198379074a2ca464f8c371d82153c5dc81cd00ba371c0e88cf91a861e6c7504fd58b2e3f127e9cb6d036e3d927e8cc53198627ac5e18d2319b2323c6178cbb1eba2b3c7e78d2319b22bcc1cf8c4311fa32ec5078a0d1fa230cc64f854f039a119c6e78c131f9a3f145fd8d391d453f462338f0c9f9f164c2338e5a9f9b33ac74e4fc3991a3a727d8cbc117523e1c5468cbb14fe29e465185f719160e7c621832b0b2605d42338f091e1a30cc7e38d231312336472d8c9f1652153c0e68dc719f22b5c5418ab3156a32fc47e8fc917862efc4de8ec11772009402e8ce30a7a1a2c62b8bd7186e350c3958f591f620d9c7e14fcb88022cec7064fc9965226f469f4fc39f0e2a347e18c8a9f8f119c7868c330bee0e7c6218f0915022b5c67c8dc7039a153c64f4fc595f225ec6f94fc39d8234fc5e18cc3177e06d46304fc193d238327dfcb151be53ef655a8ab31f77330c7d9cfb3178d3c3665d8fb717993ee67dc8a411e1a2b5a7dcccbb179a327c6198fb798be261479f4fb5993a338c7d9c9eb1785396e49e8ea51c5226147514f9d937a1fdc75f4a0997862efa5e0c3fb11b61b9c51d8af3073e310c51a8f0117821b9c5258a4d14762ba45048ca315ae33e46e381cd0a9e33947ce8fa31f2e2e7a5e0cbc11f522e7c7548c331312396c47e8f8e9f6329ec53c8d8b08be360a5eccbd91b0d3ebe0838d549f5b31b436f4fab9f0e2a3478b8e5a9f5328d451d8af3073e310c780899715d23e8c7d48ce5131207346198dc715ce33e47c58ad70d22328c6478c52978328d451d8af3073e310c7808bc1197638a47158ea91f4630cc7d48988978324f46918cd89f1f28d469c8ea31a4633627d4ccbb1f523aa46198e5b0d223e3c2a78c9e9f5338a451d8fa9165226f451d8af3073e310c34888fd1f163aec7ca88650a9e356c5e081cc9f53323c6298ca315ae33e46e381cd0a9e3e5469c8cd31f153e3e51d8af3073e310c51a81cd1d3a348c4ba8cd91f123a8a72dca3b191e314c64f8ca30a9e2b5c60dcc1b03992f064ba8e9c9e033e1c5468cbb13223c045058eff1e2e3a8c594869111fa2e7c7d189c31d7621946aa4f9d9f4a3e527d3cc331d513e5651a8cbb179a317c64f8c329f4b270c7c38a8d191632ec64f8c331d5238a45948f8b0d22189c3448c8f1cca34fc7608c93196606d46308fa5182233aa504ca3b15e60e7c6218a35175232ec53f8a791412314c6918c8f19b21a4447e893d1f2a07346e38cf91f4e3e540e68dc718a6323c47e8a3b15e60e7c4cb8ba914fe29e47ce8c3313122ca460b872b1a8630dc4028e831f4a2b3c4e28d3f1d8206d45e04fa79c5238ac7548ea31f4630cc4c489c31f4e3e8c6298c8f0d223a0c7cc8fa518b2300c5674fa7900a14f461b8d431f4e316421c815f18063a8456787751f4a3e7c1218b1f1646306472d898f168229c41178eb69f4f29ec53c88311f4e02d46348f8e9f4f270c51d8af3073e29f453c875b191a2abc4ba8d271ab626ac22a8ebf19422ee440a805c9f4b29f453c8aab0eea1d6a60bcb291b8e33e46298a3b15e60e7c6218ba914f629fc53e8a7918b220c47cc880518760a143cd8ea11f3e27145678aab09fe1d6c60b8d829f47283c5f58fa192d234027cfc53d191e23f43258d3f1d822ee402e81d11a4e2f0c5578ce316f63b4a7cec691141e2fac7548ae7173e26347c58d009f37003c7914f9990623e427cacae90a9e3e546724f979d52327c6194f95932e32ec6298c9f191e30cc47e8ea915ce34e47144f938b8e3dc27c8cc5714f629e47c7ccdf1f1b0abc6c14f1f95e60e7c5748bcf1a863c7c56b4f8b937e041c6aa4f89937e041c6ad4f8795d234246958cf91e3d3e162708de69dd32c2c7744a8d9b922a3465c4f839b663e06745876e9eff08bc7584f7d89e21e5402e4f7b947e28f470d4ec995be157a67fcd210abd3dd617283c300b93de65b68eb09ee734b42af89bb18a6323c0c18f7316723b640808acf198627ac5e18c2711ce1d2c5668509175e297c5cd82871ef236fc3468b6d10be3dd47b683351832393472a8007142e33fc7644f79856630645b68f6c9eef3cfc46d8e289eeb2db47598c190566001c6df885b19dd3dce6298c8f0f9a26ec5e38bc115522b3c4e086c5020234627b8c4a91d713dbe51c8a37167d3db642f8eb09ed704047924f699316264462f8ae29ecf0dbc75e4989994e327a72bca411cad31f66948c7d1312386a7b2cd7b182a35127b1cea7199a389c51a88ab15c53d865dc8f5d159e29ac7afc59d1b853d763ce81b519f93d6e10888471c5234427accc7519f217dc56b839f190a310c62c4f5791b620747aacc5f15c53076278883104e6361c61b8749185931767538ccd146a2b8a56dcadb0342197c62e4acb9596003c2708c1c95eb2bd45654f53990e)) (q (ReplayFast.packedGroup 6 0x27ec67e4fdf98a6323c3488c2f15e60e7c5d08a7b14fa0bec14b8da9159e32845c28fde9aaf355c7f1893d18423c647a08175194e36327a0cfe3127a355c6108f191e82328c2fb839f18863f342338f089f9b3f347a08ca31976355c79f8c3315ae33e46e381cd0a9e327a6c6cd5719763cfc64f8c329f9b3f8c65d8d5717f629047518f3f18663e1c5468c8b1fa223f449e8c211e32164c69c8ea49f1b01747bbcbe50d153d067f1893d1aae308478c8cbb1fae3f6c2c98ea49aaf355c1fd8f409aaf355c1fd8f189aaf2e7c7548c330dce262278cccbb17823d047d18f191e7e30cc6ab8f7719463c645d48dc719f23ee46538d359b8e33e42fb839f18862e843af83711e122b5c5408a8300ba14f47418f911f8608b47ac4f779fc632ec78c8f3f186630bc64f89890a9e073478fcdc715e60e7c6218ba1175232ec5078a0d0ebe21e46e78e5b1d063e4462c822d0e563a747e184f11a853c6678c8ae91e3e314c51d8af3073e310c5268ba1175229fc53c8dc71eee371c67c8a3b15e60e7c6218a4d17422ea465d8a7f14f208b40798c591942236c3738f911312201429e8c33186e3aa46a18e29050a1e6c5668d351d413dde7e180b518d2320c61b8d4314762bcc1cf8c43175232ec53d8a790dce26246198ea91eee1cac7c68c589e3f07343738ce49e332ba478c8ca3147632ec6e38cf915ae1b9c5054f19839a1b9c6724ef99df202d27a0cfe3127a3d0478c8c209e8332ec7a08f3f1e3e3f347c38a8d191632ec7a08f3f18663f445fd8fa317822e845d48d8d1f9a328c2fb839f18862ea45e08fa3182e3a7452b8a511482371c67c8f87151a322c65d8f411e7e30cc7e888fd13863f8c49e8ba1103a3a945948ec117723f4c62c8f99010e14f4576805d1d4213c43cd8d429b1b371c67c8ca30bee0e7c62188fd1fc63a8c7848feb15ae2a045418f9d1f862ee45f2868b00b93c7e0e6854f193e30ca78ccfe3173e3aa46198fab11fa24f446d8f8f1c553f663ce8de3836a282260bca5314ae371c65185f7073e310c5d08a7b14fa29e411680f3182e31627e6cf87151a322c65d8f411e7e30cc7e88bfb1f462f045d08c9f0a9e073455b8c2f19763cfc6198c9f0a9e0734579839f13862f045d48f9f1ebb295c52a8c2f15e60e7c6218cbb1e7e30cc64f854f039a314c6618f87151a322c7e888fd1fc624f440e8ea5165234fc7608ef317862ee47ae898f15be2b3c0128fcd04a62b3460980f51bc53e7e5298a571b8e310c5d08a7b14fa29e411680f318b2305e6508fe79b6e08ac77ccc691f1b3e346c34ab7985e2bcc1cf8c4318a6330c47e8fa31fc6283c5068dcf1ba23a8c7418c131fd63a747e18f9d08523d7455b8fcd159d3d067a08dc719f228ec579839f188629347d189c31f0e2a346458bc117422ea453d8a7f14f23be46518c53191e23f451d8af3073e310c5258a4d146a3e8c4e18fe317822e845d48cbb14f629f453c88db1fce314c64788fd0d22330c51d8af3073e310c4e18b291d823aec69f8f5d17862b3c56f8025182e2ca46e38cf914762bcc1cf8c4313862e845d4822d06ba3a747e68ea118263e7a60bcc171d3a21947ec4fe79c523a8c6088c591fce3a743fb8c8d1d7602d45958c69159a1fc46c14ef995ae3be478b8c3303ee23f464f854f11b63c645948ec117723f4c62c8f91100a021c61b8f1f050a2bf43cd8f051b663a845c48d8d05323bcc4c74f41839a153c64f8c331f46270c65d8ea915ce041c46d8e291a720b2c67d8f409fdf29f453c8c8d19e934d669a838500b93fae34889c312ea041c6d44d2794f629f4567859d17e636ec40a8d269f8729f453c8fc29fa73e1c5468dc719f22b5c5e28af3073e310c5d08ba905f608b439583cb18c23a7478f8f0514d62aac5bf8fd29fcf1a444ba81071b5130466298c8f11fa330c6e38c43174229f453c82fb045a0a5c5678e9d19423e746468aab18223d827d8c8fd19763aa45738d391c513f664ba8da897832f047ec8fb11fce3fb47f389851fc62e7c7548ea31866290464f8af30a9e0e7c0e68c431b8e33e47f58dc719f23f8c7f38985173e3a8c5208af3073e310c7c38a8d19163aa46198fd114ae294449e8ba914fe29e440e8e2b0e560d746a18ea115da172c5eb8fe89fd731647f18fe7130a2e7c7518a4113162b5c6518c5319863e1c5468c8b1d5230cc7e888fd03ee2bcc52b8a51127a3ec45d4881d1c562be45948db3113a3a8457680871f2223dc56789bd1fd53fb67c38a8d191632ec7d189c312e63f743488689124a3f446198ea91e1a27c440e8e2893e339944c58af9165234547608d3f13f627c27f5cf5d1d813fa661b8bab09e23f1474e4fe797823ec47ec8fe31f0e2a346458cbb1e7e30cc7e88691127a30847f28fa296bb36545ae8d7a9a4334846178ad69fcb270c4b88d629fc7348c66c4d57839a153c64f4fb19f6230cc4c48fd91f0e2a346458c331fa2355c7d186911fc626fc7ee4fe39fb23e1c5468bc1191630cc7e88d571f461a4465d8bfb1fc335546918cd90ebe041c7514fdf8b3a36e26abcbc11a46336449e8b9f184226143af8ea293631a0c6b34d559aaa26c46ab4fd19f0e2a346478f1718a6327c651854f039a371c67c8ad715662ad465f4fb197822ba477c8f0d14823ec45e08fd91d522e7c7d18cbb1e7e1a444df8fdc9f63) (ReplayFast.packedGroup 6 0x17ac5f08f5d12e23f7a7aecc591eba3be27f0cd351946314c64786911fc21b9c4c48c331d522b9c5cf8f8b1f453f8669a8ca318a6323c3488fe3127a32ec7868bfb184230cc7d18fe1131126e67868dcf17f630846198c811d463e8c4c488791cb634144d384dd131e2bec4b88b611af236a459689b9138e2b345678adf836e3dfa55bc1f715fa339a67eccbb146a1d7c79f898918653d761c8849f08d2350c7508acd15fa1efc5968d769a6b34d451a8ca3185e2bcc1cf8c4318a6323c47e8cc31b1a3f8c49e881d1eba33f47548c33193e153c0e68dc7156e38ac7f68fa31742270c4b98adf159a3f5c6518c2f15e60e7c6218cde9faf3a747eb89c31742328c6298c8f11fa1a446178af3073e330c17d82971fbe36a45678ca110ba21945558c3d1ec23afa7ebcc591e8211a47eb4f5d9a6a28d46518c2f15e60e7c6218c53191e23f43488cc31fc624f465d8f3f184230cc7d18c9f1386153c7ae8adf039a2b3466f8fe4956f328c6298c8f03ee2be47a34cdf9f3e08b461f4d35994630bc579839f18863f8c65d8bcd141e283469a8985132e3a8c62f8dcf173e33f46198c571a823fb47d18c9f1742270c4b9854f0ade07346e38fdf18b2242466f4fb19b7e2fd47bf4d359946314c6478fe3127a32ec69a8ca318a6323c47e88db1f6230cc64f854f039a2adc7c78ba11b8e236c5268ca3185e2bcc1cf8c4318a6323c47e8cc31b1a270c56f8acd1a4e3f0c2f58be1182211046ab8c5905f60a5c5678d071941304605a8c831742371c6518c2f15e60e7c6218c53191e07dc7f18cbb14fe29e477c8c3718b2350c6088ea31fd238a27c7cf8f1f452ade6518c53191e23f47c78fa3137a328c6298c8f11fa1a447f18cbb1f5e3a8c7148b291d7621946aa4d359e7e2fec6108c331d463e8c64f89c30a9e073469a8ba1156d34d66518c53191e1a447d74d078b3a341a7f4cafd1e8d349e5d08dc7185e2bcc1cf8c4314f629e40ab822d01e62b3c62c8ca106ce11a46c180c10ed230f45f08d269aaf33e46518c53191e23f40fb8c2f15e60e7c6618fe3127a11a424f8391159a3a846a18b2b15be270c7d18b9f1c563a8c3df8afd1aed2b7e5958d3f1d822f0c0128ade9faf3be47e14f8f9fc624f45cf8f8f1c5536366c68fd71aae265c5f5c17508ce26246198f0c97832b5c64f8fcd99f23f342a74d8d9b1a3e1c5468c8b1fae355c4cb8985130e262c5e08ba117523f8c5748cbb141e29fc53c8beb18363c347518c33173e3f4468089731fd2371c69a8cf9194e3ee27f4c1cd190a339456b887919f2396c57c8df317563fa47ac8f911df220147f78c370dda2f3a60dca410ebe2b5c60d8ce49f9b371c0e64d8d994630bc7eb8d57132e26145e08fe31b1a30cc64f89890a9e1d7c0e68ea31e3e3f326c6cca3185e2bcc1cf8c431fae355c4cb898717822e845d48ae9141e2fac7548f0d173e1d7c6808ce512e607346e38d8d0bd63be45f08c59137e3f7a7e6cb9f1f453f5e7eb85f7073e310c7e68f87151a322c6ab899713162f045d08ba908ce3f1c7e78f0d165230cc7e88c9f11fa153c0e68dc719f22b5c5418ab3156a3f245e18bbf137a3f547608fc317723e327ebcfcd1aae265c6518fd71fb63f3e7f18fcf19753f366ab898b1f9a3e1c5468c8b17823cf46428ad7132e07342a78fa7194a3d644c38beb141e34045d08ba91e32355c4c58fcd1f0e2a346458bc11e7a321456b8997039a153c7d38ca51eb2261c5f58a0f1a022e845d480f3196e3f9c7868c9f18653c6678c8ea915da3c3278cccf919ea25cc6198fd11e323be47f74f19975613c46f98b01179d2bb656b8cf919ea2ea465d8a5114ae20747148f911df2021c7f78aed09e233dc3cd8bce9fcf29ec53e8a7914ae294c7f34ca599f2355c4cb898717822e847c38a8d141e2fac68082fb045a0a5c7f48cf5196e323c7e88c61186629ac555859d1e1a295c5298d07194a3c6442e4fa7973e327c7d34f3d8bee0e7c7c38a8d191626144c3898b17523f8c5078beb1b8e33e456b8a4115022a0c5598ab51f7a3a8c65f8b9f1a023cee4b989c311fa1a446218ba11e7625cc6e38ba11f0e2a340ab80f318c232842ce8d0717c20e9402e8bb91e793cee7e18be50d1601745dc8f3a9fd325cc1b28aff1bcd3efe47e89c312e63efc7604fcd9946355c4cb8fcd194630bc579839f1886314c6478d57130a2f045d08ba91fc624f453f8a791b8e33e47f48dc7185e2bcc1cf8c431aae265c4c2898717822e845d48fe314f6283c5068a7917d620747518dcf173e315c6a08d01138625cc7ef8c591212361a7f4ccfd1d46294452b8fe914a6295c5288dc719f2328c6178af3073e310c5e08ba117523f8c49e8a7b14fe29f453c8fd314a6371c6518c2f15e60e7c6218d5717822e845d489c312e63e7c17d82971fbe3a745678ca110ba2aac535859d1e3232927e9cfa31c561cac1ae8d431d422bb404385cb1a822f5c6db8c37194213c40e08e9c9fd331647c88805010e2bb47508ef91b1a3e8c715879b1fd2350a7e6c1cd0a9e327c6198ea91e1a207467e4d8d9b8e328c6178af3073e310c6298c8f1aae2f045d08ba912e63e7c74e8fc31e832eac2788df31602350a77cca7b14f23be278ccc3d044e370a67ecc53191e23f466189871976283c5f58b9f1c52340457c8b29138625cc6f98ec11a7e)))) (q (q (q (ReplayFast.packedGroup 6 0x32843a98d5499cf277c0808c2297d70f3424e8fb29f733aec574c8651b51328e4ba822d1ac53f4675d8b131bfd3e1e4df8f0d820e36a27e7cba1191932ee23c8d489b1b363465d8fcf15f23c347c38a8d19163f440fb8ca315d205d47a38fb89e1b32ec57489971866119c7864fcf9976265c7e78ae89947328c6298c8f03ee32ec4cb8ae91b1a3f3c5f58af91652339a69ac085028e0bb47da4cfd872213c461b4cbb997633f479f8c331f0e2a346458fd111fa2ba47e78d3502ea3ee47f18bfb08ce34e47514cfd87f62ba269acd3515d23f8c49e8cbb19fa0fec5744cfd97f63a942338ae91946314c64788fd1fc63a8c69c8bea9f5f26f45948ec09a6b164c574cd8d15d232ec69a8faf131633f45208ad719f2371c0e6854f1f4e327c7d18c3312e626fc7548c1b103a33f260dce2918362be47a3886713e21b3267ecfaf132e26144c58cfd1a6a36347f18f87151a32ec5e68d2918523a8c62f8b9f18663e8c4b989bf19163f4434881f71fba2e847f788791a6a3ee47f18faf130a3a8c5cf8fa3137e32ec5e68c5f18663e1c5468c8b1fa21a447ee8d350ade29ec4c58cf915ae3cec6424a7b9b8e07342a78c9e9fdf396c57c8d791be63d1c6d48b1f164a2eac7dc8b8510de299c7f785f7073e310c53d8a7d19f2328456b8a83190a36dc64c8fc29fdf371c7f781cd0486153c6548c0d19a93ebe7d7875f1a6a26e47d189bf1fc63e1c5468cbb15ce3cfc5fd8c331d46041c6458f771fa12b9e3738fae9eef1a444b88da89f5f34d44dc8fa3137e3f8c49e8f87151a32ec7dc8faf146a3cfc6198c8b1fa21a4447e881d1d4a2ca475d886512e236a27d7cfaf1a6a3ee42fb839f18863f8c49e8f87151a32ec7bb8d351f7226e47d189bf1fc632ec46d8ae718663eac5e0869111fa3a8c7148b291d7621944b88da89eef3cfc5fd8f0918663a8c6458fd111fa34e47528cfd18663e1c5468c8b1fa223f47ce8bb9174234d42fb839f188615bc7bb8ad719f2371c0e6854f193d3dde5408a83190a01747bb8fc295cf32ec7548ae71c52041c3fb897119d13d7e5558f5e9f5f34d44dc8fa31f0e2a3465d8faf146a3cfc6198c8b1fc23f427d7cd3513723e8c4df8fe31f0e2a3465d8faf1a6a3ee44dc8fa30bee0e7c6218a3b149a292c46d8f011f522b5c67c8dc7039a153c7d28f949f5f3cfc5fd8c331d46322c7e886911f5d33f667e875f19fa3e444c58d3514822b5c67c8dc7039a153c64f8c331d52265c7d38fa312f6363465d8fb91fda2e84079822d196e3d6440e8e291fce2be459483911af22f3c36686ed1a293f1658086ed1be533f67c8897b132e261469a8fe31f0e2a3465d8bcd1d46317c5cf8c331f46322c7e88cfd1f22261465d8bcd18be30cc7c38a8d19163f440fb8fe31d462e7c7d189971a6a36347f68fc518663e1c5468c8b1fa215bc79d81cd0a9e327a7e2ce5b15f23d1a67ecfb919fa21e472d8af91f8a1ee46f34cfd930a32ec5e68c5f18663e1c5468c8b1fa21a444df8fdc9e77262c2fb839f1b8e33e456b8a8115063ef479d4f919f2233f465d8f91146a3cfc6198f87151a322c7e88d351a4226e47d185f7073e310c6c68fe3127a26a4116881d1d4a2ca464f854f039a371c62c8c1707222adc6a149a9938632ec51a8f3f18663e1c5468c8b1fa21a444ba8d629f2334d44dc8fa312ea36347f18f87151a32ec7c88d3513723e8c7f18f87151a32ec4d48c8b1fa23fac7c38a8d19163f440fb8d8d1fc632ec46d8bc11d4638a457d8f469fd72fec7f58ea29353270c4ba8d8d197630cc7548f3f15ce236c71489a9165226ac4d38ebb1f0234124d4cda919d2015c4d48e8b1a093e467dc86e71e7e2fec6198ea319163f4434881f710f2396c68289a7137e36a25e0ca3b17813f366698f9c9f732ba465d8ca719ca282c0e68dc719f22b5c51d8fb89a4334847e68c9e93733f8c49e8b9f18423aa451d8a3518663a8c5e0c991178134d669a89b91f223f7c7cf8fa3141e1d7c6518c2f15e60e7c6298c8f15d233940e68c431d3a371c5298a57137e25cc5d0869114f629f47a08fc30bd636a45f0886f17e5283e7ef8d3513723e447cf8fa312e62e844cb8985194630bc579839f1886314c6478cbb179a283c5068c5f1b9e30cc7418c9f0a9e07346e38e9d1e823f0a5f9cdb719413e7e4c28fe3173e3e9c751875f194d3f7e7c88ba11372265c69a8ca3185e2bcc1cf8c53191e3f8c65d8a0f141a3f7c7d180f302ae2b3c7cf875f10f20dc46e78dd11cb6304c7e28fd517561bb45e38bf3155231445c18af09f3f3e4469a89b91fbe3e8c1168997194630bc579839f1886314c6478ae9197633944c481cd1866371c62c8ea91e1a3e7c40e83911c52350c3768fc49fbf26147f18b9f1f4e3a8c3af8ca69f2326e46518c53191e1a447c88973137e358a7c8c9b9130a34d47f18fa3173e3e9c751875f194d349e75c8bd11efd29e66378d4c94ff2bec7aec9791f093f864df869112e2358a4dccd351946314c64781f70d2230bc6c68fe3127a32ec5078a0d19fa26e46518d3519fa3f845d08c2f15e60e7c6218c53191e07dc6c68ae91976293446d86e719ca26240e68c331b8e3aa45738cf9173e38a47d18f5d1b8e2e846518c2f15e60e7c6218c53191e29fc53c822d1a4e31645668b2d156e350c1c88c371f2220127aecfc3137e) (ReplayFast.packedGroup 6 0x2f5c70b8dc719f20e7c7508c2d0f36350c2788c3a9b5b3f5c56b8bff17953b8e1088737145229a45f78be700260b346a44ff792a633526c8c1691c453fd64df8971020e13d46d44f0d937e25c47864d579aae3fd46c84ecb92ca22ac5948af9130a3d1c6d9889d0e5625fc4c38698993328a423c8611193235225a8c69103ee379c7ffcd6306ca35e2726cb411df933de5b38cf69feb3e2c6438bf918523a9c5e68c091ec23fd466f8ff3188e2b541eb8af9131632140888ad1115639344de82110afa28a453484791a92004c5f38bef16c62b941b78f83171225447ff4e4d9eb226f44558b2913fa2b941be82110afa2d345148a6907ae25dc4b28af9130a2b9417a8b6317de19b419a8be7198a393472880131fd2368c5518d4916a218bc7858ecb155a2e9c70f89ad1fee1b3434c897f1b6527f657c89bd115625dc7e382cb0cbe2bda4c3c977160e261c4e48e351a2a3b0c4fe8ee31c793e3e4968f8e9feb3fcc7fa8b290ebe2b427facc47137e17044bb8b0712ca2b547f98c8513162b5c57c89c91fea0f5c5288dac9feb2b448048da910ca1d147d582cb136e277457b50098d1240247328fc69b5b15f453289bf0b8225dc5838af91392262c6d687530e8a3d0c7fa89771fee24927facd631ff21b346bc83650e5637ac57b8e6d06963fd46fc4dad9b5a26fc2e0897715f227246d48689124a015c68a8e371d1636cc6bc889d1ccd36b62be8a65137e17044bb896515f226144c590091b521d4c7a18ff90d9a1a6472c4e67960e1f1c7478e351cce3b0c4fe89fb163a16e432f8dad13b23602804caf9130a189c02b8e451d1639626c8cc871b2133de67b8efc92d73adc67bc2af1d612b0e5fa8eb0a0072bac62680a71da136466c88a3515c63a9c77c8c289b23355c6048c471e422bb47b08ad51b22400c6238c0915da3d8456a8afb1f163c845158b8d149a2b0c108857d137a1cdc5348c851fae2b5c6238f8b0fee3e047fe8f83113a2b945c48cf716c625ac5f78f590cda0cd43958e1517ca39445e788cf07ce2e7466e8aad00de0752561cccd17f230a2801cad1016e3c826c8ccdf1b22400c568897115f63e2c5158fd709ea3e1c49280571c6e3a2c5268a491586125432f8f5895872bec8028ae516c20bfc1118e3714ce3f5c77e866d066a38545f28e1717ae2b0c66282ff172e32146238f8b201234145c487bf1b46341c67b83dd173a337455681d49587197c7ac4d91999a2fe46144c1d8722307272ccd791b6622744bf4f439eb23d3424a8f431df9401e338900703a936665eb8b611b322d545c18c4d1c4a331472c809b064a1adc6c88ac31d71402e6cc87d51b3d40265cb8ad7175206845e78d99186e2d54616880d1899401e2568b9ca00b2c9426e8db2a00725c48008ccd17f230a2800c1070fee33a27ffc96b19ed3ff63f384dd1f0525ae23c87491a9225ac0094f81965234e47c08cec9f072ca47c18eba9aaf355c7e94ffb977e00946714fd3990e3c6678c8e269aaf355c7e94ff992e626fc6d487451fef2bfc58389c91c6a34547a28d0d1feb27fc7614ff3930a321c6084ff1972e32327cccb031e893b7e5858ede93532aac4d44d0781fe08a47284f219e423f927e9cfd31a0e32927e9cc871812311c56a8aed1ec1361e5ff8fe495db2f3478ccf211d4d32965328f3d908e15f45f84fdb908e2fc2683cc851812311c33688db1c3930465ff8ccc9f1b0ca46f34d57990e355c7c68bf9185230442918d069f1b28d47f28ef918513c7e2dd8ed49e8b0ca471b4d538ea6354a683cc871fae341c5c789bf1ea62b446438bf9185230247a28f611d4e2f327a2ca65078226fc6238ad5091a0f5c2be88471e8a30043368335198a3c7c7e38ae505ea2dac6d18aa313a6388a683cf59190e2e3c5fc8a65121230a46048c471d4e2f347b08ad507ae15f47a282a51a0d3f260b28c929f8f2c8c7794f1f95fe25cc165847715ee38d468a832913f63b0a7f4c2ff1899341e4848a6517e219b44e98e229aaf321c61e8bf918520764608cea71c4d3e3e1528e509fcb3a9c5714f6192d22f2261ecc8719be2f345fc8c291d4d337e4b48d109faf2ffc7884f8b8bee0e7c6218cf51d3a33e46428ad71e2230a46438bf89df3321c5fc4af1971a36326a9c2971aa53c8e0078f22941b26fc5d0868d17e732847a0c7531aa52bce3a58a0f93ce3b627cfc9e908020f1a7efcb531899269e3c38eb29fd7279c7924ab79cd2359a60bcaf71bf126a60948d2189fe35127f3c3cd093a32fa7f6cb13162237fa7c8cb1301de03ec68689ff1965356e6b389b51ab53e963a986831a9d3e565fa8d4495bf29ac6148b1f16562c8c6718adf18153ea64f48e1097831a244928e6517823452780cba9186d3f867328df697832c547604f278b2e25ec58b8b151e4e37da7d5cb291d753dde5f18d4495cf1bb45808d14937322c44268cbe9f8722c44268a0899332f4c75b4c67896a06d43ce8c6694fb1dbc7458d769fa32cbc34888fd1ab621943a28fd09f67330c0a380851f653cee66185c70ac63eca53dcaa91fdf2dec7704fdd8ea6356a694cd2919853e9e5998fa69a530a1c10c8fb29837306c6614fc592f63f1258cc97b137a272447e859713d237cc58c8b151bfe03ec75d4c1b909a22c47d94fa3850a2bf46bc4fa78c7638325f5cbeb19853f8e6e38ba10f2a)) (q (ReplayFast.packedGroup 6 0x317c7988dc719f2153c4fe8cdf15f625e47fa8925068a38da81dcdc713222e342fb839f202a25e44df8afb19f2310c62489651b5a0d1471b84770d9a1a643738ce516523c667e38e58a04b311c60490251ec23c646438c8519be2b5480a8b5315a23f5c56b8b6b108e15f45328eb719021e448178f59207613844bc8689124a399471b8b152052347a81dd02b199a2fe46145039983240de2038d85192a40d60148dd8a06732046708c0500522a3a818c6270d12399469f8cb2a05f26fc7908b45205e40ac6668bf9185140be5cd8689124a39948168af51b2a2e343068fc715c940b64bc800f160638da7a0c9bf01e63d025a9c5ed1e4140863368b53204140ae2178f0ca05326fc3fb9027885e3aea812cc8715d93c666438f192036337c8128c29190e2fe2812d015203a3332811c4e115ed40865f38de0a03f321c5fc501d92f22bec7fa8925068a38da80dcc8715d9367e348897b1b3d2ade7668da29b3f37cc3dc8d629f5b25d411689a4935736a44d58eba933700945044f8b885e3e227abcb671809405680a8b6b1ead3dde3c58f7700b9355e2908d449f8727bc4f68fc29eaf40542c98f57148a290c6ab8dc719f228ec52085f7073e310c624854f13fa3d8456a8c9f18662a1c54090151b5a3e2c66f899b10f240524cdcce5202e266c6c98a65108e15f47d68bf0933733e46848dc91d362acc55a8cbf19be25c44df8a4514863d8456a8bcb1852266c2fb839f14ca211c2be8bf10cda3064640840705661e446cf8f59156e1a244928e651f323f1c6a18c0b168e18342b78d94956f36a46b18d53156e21945d082fb194211dc75f8cab17723d7a80cce6919cd405e21783c11ea9364e3488971137e3c346b18c5f17422b8c6468aff172e379a4bfc59d17f93d165558ba78812352a6cfca4514863d8456a88310ec6403a6a9c9bf1aa52fce4df8ba1095a2fca7feca8715062e143a98ca101fe397c0aa8db6a02b17dc1cf8c43202a3d5c6248a3b14823ff26adc9bf174204a42568c6119421d4c3418d5aa007392c66290029cff3a8c4558bfa96a72abc70f4c639af222746d94ffd8a9e30d47984ab792e225a44b38f871ff238ea7abcd571b8e33e42fb901515ae0e7c6218c490a9e327c6198f15073e310c624854f193e30cc7ab498799021e446ca49f1985a365a7abc99113163d5a64bcb471b293c6e2be8eb6a02b2e342fb8f8b1aae371c67c8dad202a3c6c4c58ad7192e0e7c4bb8c4318922bec0ba8ce5137a3d1c43389f10d993b2e6348c8d181e214c80749fd979a32444c58985193e2b5c6198a4118bd325e5228a43130a0e7c6218c490a9e327c6198a4118be2f347b08ad5150e2a145418a81192e1cac5c68afb02ea339459489fd1d96261c3664f1b8bee0e7c6218c490a9e355c6e38cf919223e2c80a85f7073e310c624854f1aae371c67c8dad1e36339455b89bd15f628ec5208a43148a2f2c5718f611852327c56a8c3318be1fdc7fe8c6318152ade56b8c9f18660fec2338f689fc72ab47114c9196a22b5c4c88c9f18663bda5a8ca3b186a3cfa631cb631dc53c6e0ba90149fd33f3c7b48a3f147a3fa27e7ca39146e3fa67b08ad4a02315f467b4c4f950a2a045eb8e2300de30da64bcba90e6e28a45348dc719f20e7c6218c590aae11e46a48c970cc6256c009879b189e2f946348ea10a3e1d245568d8f1b0a2a5c78550158bee0e7c6218c490a9e2bec4b28d571b8e33e46d68f8b202a262c4c28977193e2b5c6198a41148629145408a83150a2a1c62f8bcd19be3d842e089bf15aa40442fb839f188631242a79015193e355c6e38cf913162b5c5e589851866290462f8bcd19be29945228a431ec22b542be85c118522ad45598a87150a2a0c540897715f625947c58b671fd22d9c532857d15f633dc336833517ce2f946278ff7181a2c947e785831af236cc5d48b89113a3c6c7504fe99eb23fa45b38a650afa26fc2e0897715f6371c67c839f17520d741e5872b1d42350c63180b51fee3f3c606834b1bf22c9476189eb13f627fc5a88dc719f234246e48e9b198e07c44df8cbf1922186c66b8c9b1efa32ac5d08fe319421a0c55b86889fd340346bc8d05164a2e246058c0d1fee2f9c69e8c831cf630147f48da316aa2d4c54b8e7f152624d46cf8ecd1a862e9c7a2897ea02333945949009202236a46bc8db310ca1d4c5d48b89113a3eac6508ea10596233c6c98fcf1d06021a4bfc69912fd40362c186cd19f63fe2631cbe718c63bf450b8a131b253f3e4df8cfb15ee358c5cb8fcea02b17dc1cf8c431892153c57d8b0712ca355c6e38cf91b5a40542fb839f188631242a78d571b8e40341cf8c431892153c64f8c330dce1d7c7b4501599ca2cbc59489bd202a28ec5208ae3193e30cc79f8c5f19be25c4800501595ae264464f8c331dee337c2ad8971202235e46d9889d1c8a36a443287451f560b2c57b89dd136d39164de86270d1239147328ef312fd404e4de8fb98d2223f47dc5011937a219c2c18e6519f63ee2807c49519963254785500d96ce299c57d8cf90bee0e7c56b8a3b1482290c5228a81150a2f2c5718c29193e30cc79f8c5f19be3d847fa897109ea2b5449280571c6e15f47458b97200a302c6068ff717ce34f46418efd19ee284c7ac8fe91e8a2d545a98d9f1a853bde77b8bcc9f4b02647d24c3b9752) (ReplayFast.packedGroup 6 0x29942be8f0117e21834336833517c23c4470e8a83150e36dc5d08d629e232e346d6854f147617b456b8ce51e223f1c513cc0b18512c668278dad0bee0e7c6218c490a9e27f48209009207a2c6456b89cd13a23c447848eff0bee0e7c6218c87202a29fc62c8c490422371c5348a271852153c38488fd171a02dc6728b29137a3eac779886502c6302c692903f17420ea46a78ca09363278c4e089b09633413c2fb839f188631242a789fd2082327c5e59009202a25e46d68c87207a28ec5408a85185230cc7988a7f18b231ac2be873714d2155c5c68b19137a33948088b670cda0cd45eb8f3896332e342fb839f188631242a78c9f1796402480a8979209e36b464389fd208240f451d8c2918663cc453f8c5914d22acc6848dc9160e23f458c85f7201240544bc839f188631242a7904f1b5a321c4fe904115022a145e58c291476327c6198f3114fe316481e855718d61cdc2be8b8d16ce29a480883350cda2f5c79c4b1999ca2cbc5948d391f563ebc7798d3f18be03ec5dc8c0b17863a6c5718dff1a4a2c644dd89e318322efc1598cab065634825a9c52d16fe365a79cce4f198a2bec0fb839f1bce3ce45cb8c3716a62ea42b3852d164a34146058c0d17123e3c55b4b539b6635e46318b8917523a8461b874917ae372a81ecdad190e371c2fb839f188631242a789fd0d22337c81e8b531b5a321c6e385f7073e310c624854f13fa410480a89790d2228ec56b8eff14fe31647a08ca1137e23f43488cb901fe26fc53384950afa404419a8c191a0e2e2424a81f70d222e346b18d0517422ea481b4cb999ca156c5748faa96a72b8c64f8c331e623fd462f504f99f2371c6438ff31e42413c7e982b516a530463fb8c1096a733e46e38ff32036337c643904f1fa63f5c6238c091ec22b5480a900916a62b444df89790d222e3465c869112f22e347ee8cb711fa26fc7e38ae502b618347804cb99eb2410e1168d62a04b2c5475d4f018276299468383351fb53f764df80f31fb9413e67c8dc7203640248278cdf1fe63c02827ccf91b8e321c3488ff5199a2fe461450098bee0e7c6218c490a9e40248278ff31b8e33e44fe9040a09f413c2c99024a09f40242fb839f188631242a78997204a413c7f98c9f18663cc453485f7073e310c80a898b1a562b5c624854f0422372474d8cc7156632fc6e38a85150236b44fe8aff12f22c1c4b48b8d02ea0cac6729043059611dc2be902315ce31646a18cb90722303c3368c1917ae101c61b8c95113e3c2a827d00919f2371c7f95043937a2ca44e48d3f1f5e3f1c638859713ee37ec7778b1c92ff2a1c541897ea01340246e38cf90bee0e7c6218c490a9e27f48219040a09b27a473650418bee0e7c6218fcf1e122b5c5218a45208f3d8456a5043a04a164c81285f7073e310c82183fb1e11410e812873714d22e348048dc719f236b42fb839f188631242a7901515ae28ec5598ae3197e327c6198c5f1e622bec0ba8ce51a720b2c108857d204631641958d390ede3a2c09187f7165233e46848dc90bee410c65c8c0f066a30648239041206d412e6a4903580262f6c5f38c0f02d240d2811cafb12f2408a65ccc8b02d232e2820ccf9073e03fc3a48ca11d4202ac820504797121efc823504995f625e42c1834515ed411e75087491ca1410e5d4849f1aee1efc7504bf78afa084439b8a69145217fc5fb8bed207e198c607823719b94026812904320114116778807ea087321c15a8f20a08301dc6ac4a1994de30645f39037002628646a4503f97ce004c7fec7371a9140268048fd29a4b056c5b1896aa0134094780cc871e422bec80a8979016e2b4478082cb068a2bda780cd3917fe3332812d0251e02371c67c85f7073e310c624854f13fa337c81e89bf15fe40544bd9009045a138471b8925171a358a804c98b1b8e33e456b8a45148617dc1cf8c431892153c4fe8f6115aa2e342fb839f1886316409d89bf1316371c67c8ad7150e2a145418a8115fe40544bd857d14ca2dac5f89033066a20145f09009124a3d046b18da919422e845c28d249e033fcc8124d2581fe36da804d02d1c6e350c5cb8823186d40c657f897b1316249481885971a2940f667c85f7073e310c624854f13fa337c4df8c9f18662bfc80a897b132e262c79885c1207a40544c28cf90bee0e7c6218c490a9e27f466f8c9f1866265c79889bf0b82262c56b8a4514863d8456a8ccd0afa2a1c5428a83150236b46148aff12ca25ec24a900914ca15f42fb839f188631242a78c9f18663cc480a8b671a3e40448198c0d086e1ca419a8805164a2f84692892500ae40b471b8e8b1a862e5c7808d789a4b3d046928ca0a013339459490091ac636a45d088651ffa2e247c1503d9eb2328e2708ca320773a4c02b4d2581fe349268fcb6719ee2f9c7fb4c1795fe25ec60b8d63124a38dc3928d14982f2bfc4bd81ad129a305a812d0251b8e33e42fb839f188631242a789fd19be347c4c885f7073e310c624854f193e30cc62f8f092076236c7134d1fa04a371c67c85f7073e310c624854f202a2b5c51d8ae3193e30cc62f8d1f1b8e33e42fb839f188631242a789fd19be36b481e8dc719f217dc1cf8c431892153c4fe8cdf202a25e46d68689124a399443c8ce520522c541a28e36a07b40ac43c8ce49a3f371c67c8ad714762b8c2a78c9f1866))) (q (q (ReplayFast.packedGroup 6 0x26fc6c886911b521d144ee8dfe9b2317044e48b2512e22bec58389bf196232bc6c889c9164a2bec344892500ae34547458db318c6399c6bc4d9197e636a43a9874519422e5c4ee8c1f1c0605a44038e8b1b062ea46bc4db19c6e37ac492847b1b52358c3a987451b62277c7364d379892153c5718c5f193e30ca68fcff706b633da4c9cccd132630a2692ccdf09ea26146218afb12e23fd4624892500ae38dc7458b97200a349466f8afb09ea3fd402b8e8b200a310c624854f130a299c3738fe51a3e30a2692cce51e422b945328fcf1a4a2dc45328a2b0cda2f9470a84951472293480388311a6e296c5ce80ff1b21264e5338d1f981630341178d1e94f30a9424a8cf702d229e280acbf9189233926e4cd8b107636126cccb6107ba36641f88da299232bb466684f519bd2bd64de8fab1f8e2e4c57a8c0a996b016465a4ad792f62bfc7c24fcb93d23f2a7e4c9e913ee3b927fdc4b51ff6338c5588fc89f53338c59b8bbf1ff610047d4501f96763ea2529c4791452294c6a44de3938a34fc6f18ec0a00718a48014fb196c63ec257acb6320060cd44b54f6796463d9a6d6c72d197d367e4e1897915fe0f046cf49ab938610bc4d54d9f9b3e379a612cc250ac13bee77d8b8d1b5a2bd455a901f15ae17dc1cf8c431892153c64f8c33131632446e48cdf03b23c545948afb137a40544bc899113263c641a290149e3338dc23b86cd0d323c626d6d01f15ea17dc1cf8c43156a2b5c4c58c490a9e32446e48cdf1df636b40888ce49b933bec57a8ab5203e2b5c2fb839f1886262c624854f1922327c6198fe91b5a321c80a89931b9230cc77f8b8d137e371c4bc89d1132227346218afb194631646a8875f19ca39147a08d6319422e842be849514ad3bfe40e8f149b9331ac80a4efba03e17dc1cf8c4315ea2ad456b8c490a9e26444c58efb07f62bd480f85f7073e310c55a8ad71892153c4c8898b1df6372446d8efe9b9317dc1cf8c4315ea2ad480f8ad715f62e2c4c58c490a9e324466f89911df6327c6198fe91b5a321c6e3901512f234246e48e9b13a227344c9903d137e3bd43738ce5203a156c62c8e4514ca15f424a8d511e82358c6d48ca11742055c5c288150f7632ac6da84ff02aa3064607501f99f2371c80d901f182e119c66f4c17937e33e46e38c471812406c7b08ad5190e3f5c80a8979203e305c2468f4d15a23bcc1e090311fba410c65b8bcf1eb13bce67c8dc7203e28d47f28ef918513d3680f8523182f305c67c8dc7188e302480d8f6115aa407c51a8f4d1fca3be46144c17a03e33e46e39015137e28d460b8cf91b8e321c80f90151de6148c4c34c1795a2305c7f28ef91851305e1e08c16930f261c7134ef3937e33e46e38a3517163bcc81f8ef91851407e67c8dc72036407c66f8c871fe63c8480a8979056a3f4c57d8bff05960d1457b4bff990e3fcc79080b715a234e45ff8ccc9b232d343368c191c3e101c5568d911a9940be2008cc0a03f33e46e38c87202a407c63a89bf205e2b446089025085e33345fc8c28a04b13844bc90430d12249473290251c6d407657d855b194540be67c901f18ea371c7f98c871e423f5c80a902f0bda3f4a817c9bf12d2259c57d9023194613d46f7501f99f2371c6238c0920363d8456a8ff3190e3c8480a901f1fa604ec5328b6b0bda40cc5688791205d407e80a901f185240746664d51973203fc6a88ca09cbf051c6304a5787ae28fc5288a571cbd2bd62fb839f18862bd458c8c490a9e371c67c89fd1c8e119c66f4e47937e2c6457a8dc719f217dc1cf8c431892153c4fe8e46998f1dd46a24e47947e28f47b08ad50bee0e7c6218c490a9e29046e38cf915ae327c619898b1b5a266480a875f19ca391c532857d13de27b46e38cf91a1237244bc896518862bec594855b1946316424a8fb91dea3a6c6638c711c8a3d046b18da919422e840ab886519563e0c27f8aa9109a35145c48d0703ad391e40e8f129aa303cc3a98f411aa2391c3134e459652015c7458c631c8a36ca7f0cfe11d752bd657a84671631261e5ff8ea69a9f2bec6f34af5990e2c6451e8a3f15ea2c6461e89bf190e36b47eb901512f2353c4c38f4d091a148c56883c120623d048218cb7179e3d624c3cb19190e28d47f28bf918512bd656a8f61179a2ffc7534bcf8afa3c02818caff12f22494818902d1c6e2c7c5e784e1168e3d6457a88470afa29944c3896a9e9b321c5fc8c291d4e28d481f8e27190e40547eb89bf15fe328c7ac84950afa0f5c6d68979147e294452b8f4d14a23f5c532857d15fe0f5c6d689791e863d0449283451c6d3d365688b2920623d046b18cb71e9a2e8472fce5f0caa05544c18db6994725e46514d4f98d6405281fcea71fca17047134ef3946a305c7f28ef9185135a61038d68a08725e48214f1193ce37fa5f8c9bd1f8d410607f8229095a36da825c4792095266e7da8b2b1d8234fc4cd504f926a21ac7114b199632164c8274efb95c630d462f5009889a30e46ca504f8bee0e7c6218c490a9e413c4fe8cdf137e36b4643901512f2402420c869118d63bec80a85f7073e310c624854f209e27f466f8b191b5a321c82090089df7316411684e11f5a3bec6f38ad715fe28ec5718c9f1866317a820c54f13fa410409d89bf140e28146e3897911fa1a442fb839f171a3f7465080ff0452) (ReplayFast.packedGroup 6 0x153c64f8c33181a29bc5b6896917922b546ce821117ce004c39b8d48962306847924d8f989231642a78101193e30cc606896917922b5456d8ed9162e29bc4358b6d180a19b45c68e1317ca378c5bb9015191a091c7ff4cc9985e3bec6588c1f19b629145218585199230bc77d8cb1183e3fdc23c8cdb0b0a155c1528d85080e30646704cc99c3619b45378b6d0c223aca670cb6d19c13dae2ab82a51b093fde6848cdb185e3bec7de8c6116f2322c6588c2b14d2307c7fb8fd902ea33947b58b9b0b0a33227fbccd91df630bc6588c1f19b62de478788fd148228ec7fb8b8d02ea164c6c78c9f1312153c7d78f9d1892340c7518c5b1f8a2b826c7c58513a62db46c74ff79a1230bc77d8cb1183e336c7de8c6116f23dac2a78c9f10d6342477d8c2f1962307c7de8c6113be27045348cdb16f23c3c3e68c851b8e2a1c5418a45148630cc6068b6d1eda25a45e4833515aa2f8439b8adb1fee04046af8d651e4a2ec43d48ba117fa31ca7fbcd0913822de46458f0f0f9a321455a8ab31a76316462d8fcb16062efc5e183991ace2e847fb4f6b93be3c3c6248d031a5e316c4468f6a9b1f29a45228a43186630347b6861112d22f243368c1915aa384c20382a516ea362a664cd0919b63ef46308c8b18562a0c5408bb902ea3f646728d2f019a18445b6805d19923aca7eccab515663f6266dcd0919162ad45598fb516a334247de8c611382322c78787cd156a2acc58489df1e5220245a889c11e1e1f34598863b1abe0a844b68dfe96a32efc5e18c378b020e646af4dcb977e16045e14b799a12322c7de8f0f156a2acc5438a8515022de46e58fb5186e2d4466d8b78986f31847948b97068a30dc4028e83059a323266dcc2f1df632c460f8237155617fc53a8c2f1df632c460f8cdb14ea30bc77d8cb1183e0acc60c87970422303a66dc4091a95372e5b68b511dc62de26cecbaf154b29bc6024d7792a235da65eccbd152e35ea7ffca7f1e612d466848b79185e3bec6588c1f16a2322c7de8ab515662a145408a451486386c56a8b3f1cfa19b42728f61100a02d46068c3718662e5c64f854f1a5e3ffc7da8b7f1b2e2d64537886b1d622a946ce4fff9a1228a47878a8715022cd4794874b18c2283c2ff8aab0a3d2de64e98b51150a2a045228a4316f23bec6178b5113a63ffc2e5866d0da629a46588c1f150a2a0c5208737125a164c5f78b6104222d8c54b8a991b96363c66d4b79967e34c440282d916f13f8e76c8d37936a379a733cf0f166a283c5d78b609fff2a145408e1317ae2de65bc8c36995f060c5074e4d9d720d6c7584ff794d23c3c39b8211180a2f9c0098d4912fa379a795cf0f11fa2ad45598f2a96c329a4108857d181d3cae4de899a96a33bec78788fd16a234242ab80cd185e322c6588f0f183e0a945ec8b971e563614534892d080e30646074c0d979a290451d8fb69e1f342455a8ab3197e322a794c9df166a3ca2795cd091f7a2ad45598baf0b0a1b447da8c61166a277c76c49b18ffa26c25a8ccd9019a2a0c5408a451486290451d8e1b15aa1a2c7b08c9b00ba2f345c685931772396c7d78ca713122d446198f2a9a5735245308d4a97b32a145408bd9186d31565548dc2990719ac6bd4f7194ce3dc273cce79190630b461b4f21979a40546148ea69a2334b4629855e984b29b45b38c251d7126364c2898d1d4e3f945e680b71a21401657d90049fe73fcc6438f20951b311c6048ad51ec2321c5764d099a122a3477d8c55196133e65208cd914763cb2691c93d19b3348c66c4d099a1233e46e38d2b1faf3c3c7eb4d25955a28ac51c8e1517ca19c40ea859b1739264e4c98d251886333461490151886337c606896712d233346148997188625c457d8df117f23a4c643865f18b130366fc8a67188631242a78ccd185225c457d8efb19622fe46058c0d190e2d841178ff718b239345f38d3d1dfa3dfc5098da3152e197c6f38caf183d37e65928c490a9e3334614897115f62c1c4df8bf9193e321c6198c5918be2b8c4e485c1201a35e43958c631c6e37ac57b8925069637e46d48ec30e8a27fc7364c6395f62c942e0900d1af2318c6d989c912e226fc7ff8689124a015c7338d149fff25c457d8ffe9327349466f8c4315f625c47fa89251c6e264c66f8afb09ea3fd402b8e8b12e2249471b8c430d2232bc25a8985137e34dc57d90051c6e157c6218efb14763f3c6968fe316ce2d345158a3b14ce29dc5838cb116222cb44ee8c1f1a1a26b462a8c8b19c621ac79b8be72042254c7c94fe39fc6088c2be8a3b14ce2e5c57d8efb196236cc6768c6317122ea432f8c7519f23a840d08c1f1a860f9c5a488a91b313f8e5728c870cbe316269bcf21190e197c62c499395a2197c62c4e4d96ce299c6058c0d045e3fdc73b8be71c9934966928c43199a30a480a8c431892153c66f897115f62c1c5cd89bf1df6264c6668d37164a3f8c6e389671f9e265c533897115f625a46f88e491d16189c5f990110cda30642038fcf171a35e45d4900e9fc730a46438bf89a6f259c7e78ccd18522bec4b48d371b8e28ac4cb8a3914ce310c624854f185225c46f88e4918163a4c313822f172e2fcc8088a790cda293470a8be51fc6401a69bcc8717f1264e4c98d3713923fcc2e08dc71b622d9c533840718d2306468f4db19b6217044e48971160e)) (q (ReplayFast.packedGroup 6 0x29b45b38cd519ae41044ba8d62a0832ec46248a871506340c21b868315a61e545fe4cd782020bec78787cd0d22308c4da8d629b972ad45598dca96f334246c98b8d207230cc6178efb19163c3c47e8ab5156629c47fb8b79185e3bec7fb8a711b262e345b38d2b12a6206c66a8cd7208234bc47b87291b7d335e66b8d0296f326244cd8b6d1a5607c440d8b7915062a0447b846900b92de669790411a06331e5558cc6a08308b4787869112ea358a695cc2f1df63fdc5388a4514862f9c6028e7c9b2734245c690391866322c78788fd156a2acc6c989150f1634ac4c44d939a122ee47de8c611b2634247de8c61138e2ee45c690391866322c78788fd156a2acc82088091f6a186c4c48b2f1bc63afc58980ef17862efc4f08b78a08334247de8c61138e2ee45c69039186631246458f0f0f9a23f455a8ab31432055c04c8d0315a6410415d8b85156a2acc5db837118f12e167da861b13123afc0b189df1abd364e697810105f628625bccf0f01f625c46ff4ccb9486291429e8b3f18ae1a2c6658c951c4541065438a83148a290c6a09041167d40864b88c491e1e1a4441887951a5e354c5695039971a342481c8fbd204231846248b791b3a2e844df89711e1e1a445438a81148228ec6c98da90bd62e144378be112fe2b4a5bccb791a1230bc77d8fbd204231847fb8a71148a30344b48a4317922b547878a41147628746848c19056619b46178efb1f7a4084630903915563fdc5388c491e1e1dd46a58f2318b610246274a1d980a28745b584951ffd28766849039185e3bec7de902118c23fdc5388a45181a25a45218bc912e22b546248f0f148228ec66d8c0f1e62287453f8d4f1f3634bc5cb8c5b02522f6281ccd09185e3bec7de902118c23fdc5388a45181a25a45218bc912e22b546248f0f0d22340c2be89bf171a36748218fdd174234bc569849501fe2de481c8c0ea04340845228c0d12d2290c5e48ad518922a1c5418a81171a3e4c5d082fb02ae02646978ad3092a29942be904102aa1b0c1158c1917ca3b2a7c9c9c712e23c3c3488d62a043340c0ab8b8d1b393d565208a3b09ea17047aa4fa793c23e9a695c9c313352c461118eb8a0132dbc5428a81168e40245a94d8f9e1e2dfc62d8b030342379a733cc491e1e1f345d089df184624a43418ad29fe32df45538f649dc71cf42c28cee9fff3ffc6974d9d937e25c478786911ac52de66248f0f16f23c3c5208a3b14fe3c8c79881df18b52de669783911f36316a5a8cd09185e3bec7de8b5118c22de47fbccb1046e307a5bccd09148a2de46198c0d12d2290c5e48c2f1df62b541088fbd16a23184658873716c2307c60c8be70566004c3818a6194ea35245308ba696a334245a88bb31fee322c6428ab5156636746848b511fee322c7878c85156a2acc7958f6b1f6a19f47718c5b1d3936766ce8d09148a2de46198c0d12d2290c5e48ad516a21cdc1088a6f19163c3c55a8ab3150e2a0451482cd1dc635247da895b1e522f947f84d9d9b3a34ea5a8cd0916a23fdc6458f0f0f9a278c4e08e6718461b144f18f0f190a2ad455983451e523c947da84690cfa363a733cd0913c6322c7878ab515660e645e18345177e2ce476c4a1993823c3c3e689df1ac92d466848ab51566322c4048fb516a23b8e5228b79186630344b48a4317922b545b68ee296a334240808bb31fee322c7878c85156a2acc5a88fb508d219f469d8c591e46316a6cecb5117bb11a47da4b799a12327c2a78c4916f2316c7de8bdd18c23fdc6458f0f156a2acc7958d2f03423ca42348fb49e572cf44ef87c31937040476c4b799a123ef45ee8c61193e153c7fb8c8b1e1e2ad4559867d07223ed47b58d2e9b9718ec6e54f6b8cbe3ca25eec7031a12327c2a78c491fee322c7878bdd155629d46178c9f0a9e31247fb8efb19623dac3c5867d18b62de45558a291e1e2a1c5408be51e46147a5bcc52116f235127b5cd091ed6322a5eecd031ed619f47918c5a96f30fac60f4f6b971a05d47b54ff79a12322c5438a8315023fdc5bc870317ba327c2a78d0314522aac28f8be50d16017464d8b8d0f163daa5eecd091fee3bec617870316f229d46458cb1185629145218c33181a25a45e48ad50e6e08445ee8b8d02ea340c6728f2b1b3a307a7b5cf2b13112de67fb870316f12f562ab87371b0a2f546a44b79985e3bec6588c1f1fee29d45228a4316f21b447b58d091fee29d45bc8175171a30bc77d8cb1183e1b446458d9d148a290c5308f2b131230cc606896917922b543088a1916c13dae7b58c2f1df632c460f84091fed3dae6a582b3103639746348f6a96f334246178efb156a2acc6458ff714ea32c460f8d9d1f6a2cd44f38b791e1e32145228a431cce34244f38c8b1e1e2ad45598a83150231246978c5b111a3c945d7874b16223ed2733c54f193e30cc606896917922b5456d8ed908121cdc7338baf18322f9c1598013042234aa6ceca8315020fac588c78b00ba14f40f88c13188a36fc54e8cee9b1f316c62c4f77954e2a0c54084c31eed336e5b58eb2999329fc62c4ff79fee0b346848cc9185e3bec6588c1f1f7a31844ef89d31fee336c5bc8c8b1e1e23f45e58c29190a2ad45598a87150229145218a411476363c6848fbd18c2277c5bc8f0f18b62c446848cc91fee28a466d8fbd18c2291452181011a5e) (ReplayFast.packedGroup 6 0x34d46308f3b159928ee5788a3a9fd7255c7f54a3b9476364c2a78c9f186629047878b51181a337c522896914862f246158d9719ca405c7aa8fc71e62270c4b88ad50d222f2c6148a871502358c5d09013162a2c8c6f38c0b172e25340ad8c8d14ca090c60c8fdaa0272d446c9854f193e30cc6068cdf1856365c6728a411476405c4b890131e1d3f1e4b88b2920253d565a88d930a9e327c6198c0d19be30ac6cb8ce51386290451d901712e23c3c7aa8d09179630a46c9854f1e1e23f46158d9719ca2d4464f8c33181a337c4e18a411476405c7e38c0b148a25a45218bc91b3a2b542be8fbd0d2232143068f011a12322c5598a411b26153c64f8c3314762d446068cdf1856365c6729017156a3c3c47e89c3133629144b48a4317922b542be8a651fb619b45eb8a851832101c19a8be1209e384c4238d9d174232144bf8d2b0be236247bb8b749e03318466b8157013234ec74e8f0115a53d567988b291f71365e5a88d930a9e327c6198c0d19be365c5d08b8d1b39365e51d8d930a9e327c6198a411b2e3cc45a88d930a9e327c6198c0d19be3d544b88f0f1a9e2c1c3488a41147626fc7fa8da918be1d1457189c913ba37fa6cbcd9714da29146c9854f193e30cc606896914862f2456a8b5119be32147fb8d8f1a12365c5b38a6d148a364c2a78c9f186630344b48a4317922b545a88cdf1f7a32145438a83185e318417d809918b22b4c2be82291fb60cd46408be100162ff43948cd49b1f2e346c9854f193e30cc6068b511b3a337a7fbc57d1fb60cd45f08ff712fe34ac5c68d9c9a5734ac07982971a7534ae5698c59045a3a727fbcd0916a2364c2a78c9f1866303466f89bf1b2e3ef47878691190a31845c68d9d19ae055c69d4c2f96ce29b477d8c2f1fee34ac555881b122a35126cbca6d148a364c2a78c9f186630344b48a4317922b546178efb1962365c6c7857d14f2307a6c7cba11b26153c64f8c33181a2d4466f8b8d1b39365e6c9854f193e30cc6068b5119be25c47878a4114762e5c6a788791e6125fe114897e950b2a145408b4716fe046c6cb4d939a12364c4bc8c8b1e1e2ad45598d8f1f6a3e146248f0f1b263c8c62d83911a1233645228cf914862d445bc89691a022b5424a8ab51566322c6c78fb518923c3c6c9897919be30346198c430c02290451d8b05068a364a582cde7160a2c3458a8afb15fe396c5fd8b6b1d46312c532903298971e446ca8b890c1a24144c78c4b0dc2342a7c2cd2f09c23e1458d8af29a171cd46854d8f99b231247878d9316a22de47918c5b12f2291467c8a4312d2340456a8cdf148228ec6c78e6319b22db44bc8b4d1e1e2a145408a43148228ec53f8f851cb62c145868847023630e46cb4e639a5e398c3f8852d092a2db45428a81168e40245a98a1b14ba2012731ce5b15f60d146f34a5d99023ad261cc805089a320461c8d95143618347ed8eeb14ba398a6c9cd091892322c7de8f0f156a2acc6c98d2f1cfe31845ee8fb520722ee46f1867d1e56316a81ccd0916a22de45228cf9148625a46808ad51b2634bc7de8e7f18c2197c81c81011892286439d8ad30452342477d8c2f020228645d08ab51566322c5ee8fb516da29946588f0f01a22a1c5418d71173236dc0aa86c3183e30648278f6ca073342455a8ab319162d445bc8d931a5e3ef473f8c6117ba3ed44e08cdf181a30cc5d48de31772186c4c490391a122ad45598c2f1df6322c5a88b791b2634bc7de8e7f18c22f747da8b6d020227045328a4519f2290c4b48d0115aa31246588f0f0f9a2a1c5418a1917421cec1b28ad31bce08a44da8d5f17622ff460f815510d630647b6503999b23c3c47e8a4114762c5457f8ebd17f61fdc7514de39a122ad45598c8b1b2634bc7de8e7f18c22f747da8b6d185e3bec0808a6519623c3c60f89df0cbe3b644358f6d1642320e6408c8297bb3dac7874e7f9a1233646178d931a5e291467c8a4316a22de44b48d0115aa15f45328cdf181a30cc77d8c8b1e1e23f40fb8ab51566290451d8ff71cfe30bc6818aab1df63fdc5328cb118320acc3ba8d4b0812307a73fcc051fb63cdc58f8b671cb63ed44c48afb079634e473f8d789b2734245228cf914862d445bc89691a022b542be8a65185e340c77d8fbd196212546c98a4519f2290c5a88b7912d2340456a857d14ca340c66f8c0d18662e345ee8d0919163c3c47e8ab515662c7c5b38de313112f764b5866d1832101c6848be519163c3c55a8ab3150e2a044188c8d172e16bc7118f2917ba32526c9cc611fee303c60c82b3155630bc0948d4b0812307a7eccaab1b792de64df8d09171a3ef4787869116f231844b88fd902ae358a7eccd09148629147ec8e7d1e1e1a445c68fbd16f2318466b8d2f092a2f9c6c9903918662a0c5408d0320424104665805c99af25c417d8d62a08334245328c8b1e1e23f455a8ab3202211a44cd89889fb334247de8b7918c2364c6458f0f156a2acc5438a83150202d40f88fd91a5e41046848fd91a5e07c47de8b7918c2364c5c68c4919163c3c3488ab515662a0c540815719ae01742348fb5101234246458ab515662a0c5408a191b963ed42348e6700b94106681883100ba32342348b971e523ed266bc97512523f745694fd99a1208ac4a98fbd16f231845c690391866322c787869102020bec50c8fd91312))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d7c5f88c0b1ff224946a98d631b52335c6508ba110ca31842ce8ebf13723fec6cb8fb09ff32bfc1e089731c6a3e647fc8d15178227ec7614a8398a63e462848cbe9783249431389bd165e3c5c7608ebf1f222f027afc2cb19f63fe423b4b819b1a363c73e8f8107822a141cf8c43151a3a747bd852113662e04165847719f63fe25c0cd8d191e2a141cf8c431892153c5438bcd1d4e30a45f88c0b1ef619b44de8c8b096a3b0456f8f7f18c22ebc5c049b3991e322c5dc8ffb18ce31845358aab0eea365c6a24f819b1a2a141cf8c431892153c64f8c331d522e7c66f8f011f7a290651f8fa115a939f66478e7d18c204045208c8f1cfa318408082cb1f02278459c865f1ab93e066478e7d18c226f46458c6702020b2c74b81231e2e32cc1cc89df1abd29065c68b80936f0b2c74b84771916319c4de8b2f13c2357c1508b09167226dc4d18e38970336346458c67137a2cbc542839f188631242a78c9f186612d47608f9d1d7e2c5c5898a8101f6058c0778d23177e27846af88ad1c72268c6864e7d9b1a12d46458a8d1736363c73e8c130566397c2908e1317ca31f4542839f188631242a78c1915be2e045df8e9d165e371c64f8c3314822eac2788d4316762e342c98f310e562bf47c08d7915020f9443386cd1a2a39944d98bf116eb3b9c71e4a419b1a322c4dc8a8d173639f460982b30a42384c70a8be5096a31f4542839f188631242a78c1915be2e0465f8bbf0a7a3a742ff8aab145219c428f8b97173a205402e8ba9148219f46718ffb166a27943a58b751b4129065208b7696eb3b943474b81950a0e7c6218e9d0bfe2aac5148c8b137210a4769867117022e0c5bb4e7d9f9a2a366c68c471812406c8234fcd8e06323c64589b914d22a141cf8c431d3a2aac6e1840918a5363e6c68a85073e310c624854f193e30cc7548b9f147228dc56a8d8f1b1a12d46478a39146e386c3368c8b1f9e2f347538a85073e310c624854f1f9a318456f89bd193e30cc4cb8a810fee3ddc6cb8ffb1d7a0b2c67d8a8d1d3a371c73e881b16ea0a5c65089b91ebd363e1fd8fa09f9b3634542839f188631242a78c9f1866265c5408a3915aa28dc7548b9f1916319c1fd8fa1085e3f3417d8b749fef277c6b24b759b1a2a141cf8c431892153c64f8c33132e2a04083842f1aa93dde6c68a85073e310c5468e9d147228dc73e87751a57206c6478f4518a525fe51c8a371cb9397e6c68a3f147a39726d6c6b51b592ece5d98c8b010a397a542cc8f1e2e34224cdcae1156b38a47e74ab388ce0fec7994f019f6e337a642cc27178a34b2562cc61158a2f146964fbd947a28dc61acc351f6d36764fa8cbf191531566c68775155621342148ed318262a3c6a28a9518a9404e6c6866d066a387c6628a23189a386a540cef71f9e2b8c62f8a87947e28f48234a759b1a27bc5628d2d073e310c6244d5787f6337a5fbcaa918663aa45708bf704f63e247f78ba114e2355a7b0cc331d5238a466f8f6114ea1c0c56a8f959f2a30125e5cc331d5238a45708cdf154a3f3a7aacbcd19bd2fde6c68c331d5238a45708fd312e225e47e78e9d17ee337a6cbcc8f07d6314a513ca271d4d30ae6c6828716da30cc28488e714860acc290881b1832311467782bf1e623dec5e4ca711809290e5358dbc948b2aac4dc8d44981b2c1c57d8e3c96a308645bd8b6f1e1f0afc65e4a41991e2a246294c1591ee3052691cab11926322a7f8c6d1092a1e5c53889a9159f2fd460749cf947628264f689ef14112896204892d1d013ff62ab8ffc9ddf2aa40a38a731a893d3e6c68b59145a301470d4cb199623d3c5668f051a112c063768b0119592fee4c5899117f53bae53384091c4a2aa40a38dbc9a2f2e545d98d16a05f27b48174cc193da330268cc9c1176634627afca6b05ee3d7a579cb3503062bca4d3cb6b14de269a585cb0b1dd526064c08eee9dcf26047734edf94623b7a4c1ca2513052e765128b9c9747273c5d14c1f99622b3c60f4c539962314c60f4ac5959e157a553cc530abd2f565348bd49f7326f47dc4c7b971e31ea7b2c6b51ec93ec65328fb09fa3270c7e84f4594d63d1264cca6f1931335e4e38cd69f8f156c7e3501194ca40427a0c9751e813f764ba8fdc935329c44d44f2793d23c9a7dfc3c11f7d3db65328f6c97df29bc5f74f67937a3d9a80fc401203d33de5368cf69a9f25c46a74ae792f62b9a53dc6b514f53bf65368efc982b36342f8872d182a297c55382531b7e148440d8e23188a336260acd8d16de17c43968c15158a33745358ff099b314246774ac58e5a075c0c48dc1158a33ba60ac72d11ce14246e08c1519dd3f7e7ef8d949f6f3edc5e64c4d945e28c46264efb9a5a157c5e38c52996332c477d8d8d971a36325ddcb2b02ca2eea7bfca6516c63dfa7ddcb2b1d79336e4848cda9e232c247884d11914a2f0a5fdcea317f53d965bd8aa91ec928ee51d8fbb1a21342651d8d109ab7356c6844f2d99b23cb27b9ca3b1ee5396e66c8e5a98c331846844f179e2e3422715cd231c55291e51d8a469b9f28ec6e74e539476394a751ccd91d45377651d8ddc9bc328ec6f04ddf9476377a712ca3b1c49374651d8dd09843348c6104e1d94763872696ca3b1a593a966918ea49917322c6844d93947612aa578c4e1078d397e6848c8f1cbe32fa69acd091916) (ReplayFast.packedGroup 6 0x2a1c7994c999b1a322c64c8cbf09523f3c43c8b8114ce2ff4542839f18862a3474e8c490a9e327c6198f1716ce335432d8f7b1f6e05d44c94a8b969e2a2a64cca8d19323f3c43c8b81191e37546298b67191e348c542839f18863a7469882371ca534c67b68c6113820e644ef8a85073e310c64584b5145e05a46718c59165a2cd42c083cb1a6236826eacd8d16ce2d34542839f18862a3474e8aaf1f9e21e45c08a6714ee2ff4624854f193e30cc78b866d19023dec0058fb7132628a470f8a230972373c75c8a2d14622ae46ea4d319a62357a64cca85073e310c5468e9d191632645d78c8f191612d45b38ccf18c220246718b371ee2002c6408ac2993332fc6478c9918a52b0e7b68c52999f2aac5d98cce993336345d78fcf10f22e045338bfd150a0e7c6218a8d1d3a323c624854f193e30cc6458f17096a2d9c7298f6d10be31843368c81020220247bd800b18b2338c7db8b3713263ae421b8c989ca72d9c5578a671766394c5618eb89ca7394c0054ac38e520d6c5618dbc966f322c2e38563197d28be6478af590d6314a729cbb31556299c6478c131b7a10246294ccf94ce094c7b88ccf1b792a2e32d8a8b1f0328b45188e209b1f3db45fa8dbc9dfb30646ed4c8d973a3232698ce9100fd2dde0ff8b769d073a1c74181d50ce2166c5ce4fd99fb231827e7cd8d150a0e7c6218bfd1f9e3c8451c8a371a62179c19a8efd191e217c6294efd99ee17b477e80b716812ff66c68bfd0cda363c51c8a371c35363e6c68a85073e310c5468bfd190203dc3368f7b1b1e31645ca8f810c2224246d34f819b1a2a141cf8c43151a3a746478c490a9e327c5fe8c19056626cc203866d1ef6363c62c8e7d137a371c6198c8b096a3e046c68a85073e310c5468e9d191e31242a78c9f17fa306415989b30cda31f46148be70026101c6408791066a33147bd8be51c2a29946c78c59137a371c6198c8b096a11e45148d49171a288427d8437012e394c6508b9d14622bd46c68a2f145a2a141cf8c431892153c64584b516d631346ca8c0b175217c448c882316463d9c6718d331a861dbc59b86e11d2235ca57acf3116522bd47e682cb0ede318474b8e8b1d221a0c5de8d8d150a0e7c6218c591cfa371c624854f191e2db42348c4d18f63614605827318a6350c2288afd1a6630ec6bb4bbd99c620246af8bbd1376350c139881895eb2e2c57a4f819f022b7c7d08adf150a0e7c6218a8d1d3a323c5fe8c19056626cc2038d8f18b239f46e38c8b096a3ebc165876f1d2e33ec7458d5b1b12323c542839f18862a3474e8bfd18320acc4d98adf1f5e0b2c67d8dc71b1e316474b8d5b0ede3a2c4de8f850566101c73e8a85073e310c74e8dc7191e09cc6a68c531e8a201c6308ca10d0620244ef8d5e9f0b350c1428afd1e8d36266718d891cfa2a146478afd1e8e2ea43cd8d851a6611446294d899a8609cc2968d889f433cc47d08d431f0a2f046508c7f175217c46718b2b166e3b043b78e911b4220246298f4518c131fe6478c7f18a52f067c28c8f150a0e7c6218bfd18320acc5468d8f18b239f45328e9d19162f0404c8a4518c12f063a98bc115be35525e0cd8d15be2a141cf8c43151a3a74624854f193e2ff460c82b3136630cc3448e651f3a2a044b98bc09f0b2a141cf8c43151a3a746c7883118b13e8613988231062362276ece751db9294e5348a5297033634542839f188631242a78c9f18663aa47988e29150d3dde4ef8d1697fb36345468a85073e310c6c78c591d3a31242a78c9f18663aa45cf8e7d1efe2ff451c8a37132e28d47e78f7715aa386c5408c2f0ede256c6148e8b1702302c7d08adf14f224248028e289eef36346478c8b1eee31846338fcf179a3a9c6148a85073e310c624854f147228dc70d866d1ece3dfc6054bfd9b1a2a141cf8c43151a3a745fe82b31366363c62c8e7d1efe31242a78c9f18663e144cc8a871ef62a045e6895b1d4e2e046148f8118163d9c165847719f625cc56f89bd165e36a43a28b0715fe2bdc4ee8d0c9f0b36345468a85073e310c6c78c591cfa2994624854f193e30cc7db8f8510be3db46078b6b0c223cc466f855b1b1a2a141cf8c43151a3a745fe82b31366323c624854f1b1e316473e8f7f185e30a46058f670ede3a2c1658cfb1d2e29944de8dc7193e30cc64584b510be3db46078b6d16d618446718f311f0240146ad8a811e8a25cc6308da913be202425f8d5e9f0b323c6294a799cfa29946478c0f10be314a5fecd8d151a2a141cf8c431b1e316473e8f7f137a2cbc74e8c490a9e327c6198c8b17b6397c5c08e5d15be2ff47b68b1f16da2dac5848ffb1d820b2c23b876f19f63a2c6178c29181625fc7989005150225cc57c8da915ee1d144ee8d0c97fb323c629497f9b1a25fa617cea71e662f347e74adf9b1a2a141cf8c431892153c64f8c33085e0f045404b8194ca11e43088a291a9213ec6074e5d9b1a397c542839f188631242a78c9f1866337c7808fbd1472397273ecc8f02d2314a6c7cd8d150a0e7c6218a8d1d3a31242a78c9f1866363c73e8f8117022a047f28adf059633ec8154ec3846e314a56fcd8d085e2a141cf8c431892153c6478c8b096a40a47ce8c67136631841598c1915bd2e066c68c8f150a0e7c6218c490a9e363c73e8f81137a2a346e38c8b12e60f045c08f331852)) (q (ReplayFast.packedGroup 6 0x39440ec8d5319bd3a4e5fe8999191e30a462e8aff12ee27241eb8b071e2e261c5928c530cbe38dc7498deb1bd21e0c45686cd18c6337c5f68c61138204044ef8eed1c062c3c59c80fb0542070c68e8cb31402357a6a9cbfd150a0e7c6478c530142197c6508e37124a354a5f6c211046e2fb45e98b6098c72c944cc8c8f18ba2bfc64584b5207e318c6bc8c6107963d1e7a38ce298c7270457f897705f640fc631903b1ac529e653c898714f22c946478c2917fa314c152892d1cfa294c4968a6b02522aac2048d4b056630647474a5398c227044ef8d8d17fa266462e8aff12ee27241eb8b0714ca125481a8c0f14a60cd466f8e51207e2e246d988670b0639b467d874513653a3e24a8c0e974f155c52949b3a07e36a253ccbfd091a04ec64783d718a63e3c19a8a789bf33f3c5748e7d14ca2ff42be8495181e2f9c0098c1905660cd41eb8c8f1bf226cc6918aaf18a63e3c1be848d144e3ddc6308129174d26ce4d989bd165e26646478c8b096a32fc5df8f6318c227845a18e8f1ff205ec6294e8f937a322c25a8ce31d1e3eea6fccd8d1f9e2ba473e8a6517fa15f424a8c0f18320acc4de8999191e2a141cf8c43191612d474e8c8720362fe46148c5d1bf226dc73e8a6517fa15f424a8c0f19021e4419a8cc5191612d458f8b2916562c8c4c38ce315ca12342f882f51fbd26de4db8d8d191e348c0778bfd13322a141cf8c431d3a321c5fc8c2918ba2bfc4bb901b1bf239f4532857d092a303c33689bd19163f845d590191ff6319c53d8c60a03336346478bfd150a0e7c6218e9d203626646438bf9185231746fc8d23137a34fc3b78e9115fe03bc4bb8fe1175611dc0918e7d14ca15f424a8c0f0cda2cbc5838c8b096a40646718a7b18c2277c68b49b7997e2efc64c8f531d8230f44db8c6104a6104c6df8dad1d1d3dde0778f76944f3634542839f188631242a78b291646289c7134f6382522aac1298d4a9933323c6458bb918ce318447b82531b7d40666918b3520312ba67e7899915d232647b18c8b1ff6364c25a8c8f191632646718b2b1ff62ba47e789bd165e26644b489671e2e25f460c82b3171a3b0409184770ede39247488d8115fe2c1c6918b352031360665f8bbf136e33ac6304f63896a322c6718b2b1ff62cbc583896912ce3c5c5b18b6b1ec6048c23b876f1d1e39247488d2315fe2cd480c4f639b1a12d46458ce316563fec4de8a85073e310c624854f1ece3b046058c291ec53a3e25a8c8b19c62efc5998b2b1ff62cbc583896912ce3c5c09182cb08ee1dbc7248e8b1d1e3a4457f8da11b0227946ae8e3d0bb63c7432f81a11dce16e44cf8db31b55406671e8d8111b23b9a4becb2b14ca2ff44de8969191e259c78b8c0518a608dc63089df16863af40918e491a2e26dc6594b43937a2cbc07d81631686357a6c9cd8d137a2a141cf8c431d3a3d4c2338c3c9933323c7e78f4718c22cbc4de8bfd0afa29945748a2f16da301419a8be70026322c6338c991ff2348c1cc80ef16e630c46c98b4d13322a141cf8c4313be345c6af8b17115a2d0c77289ad0cbe374c4be8e9e9ff336346188bfd07ae26646478a85073e322c25a8cbf177e01644f0856114b226b45a18ff71abe2e843418c530a12395450b80a11a9232846e38ff896872c1c4b489671e2e170c4568e4912ee343264ccc8f1916326431c8bb11f9e2ba45b68bfd145e299460283351862323c7a38c611b262f9c5a68b731a46374c077897d08ce2d0a64cccbf02f6314a4becd8d12fa323c6458fcf1e8e318463389bd150a0e7c6218a29193231647fc4c99937a26644b489671e2e197c64c82fb203237b457f8dea993336346458c67137a2a141cf8c431892153c64f8c3319be3cfc57f8b8d1d7e2bdc1654d939916319c5328bfd0afa26f459783d713322c1c4b489671e2e26ec52d8a550ac22ec46af85c3115a15747248e7112ee343407d8b8d1d7d3fe67a98c3c9e8f2ff45178a6516da301419a8c310afa0f5c6458f5f14b62aa465a8cbe9ebf36b45fe8a2f14ca2db46028c190566323c6de840918a52ba66c68a6517fa2a141cf8c43191e322c25a8baf15d230a45fc8c871d3a31640808c6115561d2c6718f3718320acc6d68dbd0812314a574cbaf1f9e29945fe857d13322a141cf8c43191e322c7538c5d179a2ba474e8c590202318455589b90eea35141598c191fb62d8479b8e271ec6337c7fd8f5f1f5d2ba66c68fcf175e2ba47a38fcf133231747538ff9165220747134f4788ce30f2574cd8d1d4e2f344de8bfd150a0e7c6218c8b1d3e119c66f8f531ff626cc5fa8f369b5b36b46454ff992ee26f41e08f5f1ff23aec4928ae89bf326641e08f630b26337a7a2c129191e304c7a28c529f9f3634542839f18863ccc61490151b1a3f3c5fe8a05140e373c6408f3318522a141cf8c431892153c64f8c330afa29945b08f7f181e3f6c7808c0b092a3cc44b890011bf13f3e6c68bfd140a281c6e78c81150a0e7c6218ff31892153c64f8c3312d2322c4b38f17096a3f3c3b78e8b0afa29945178e7d1fb6338c62c8f3116560f2c57d8f4719da22ac6c94fcf9b1a2ff4542839f188631242a78f3318523fcc74e8a05140e373c60989b31ece302c17f8c81193e30cc5328b631fb62fbc7988f010ab63eba5fecd8d150a0e7c6218bfd1f9e326480a8f211852) (ReplayFast.packedGroup 6 0x39be7378fcf12f2259c78b8fad19ae39244ce8e7299e72e2c2918cf294f32a141cf8c431ade3162648cb6f16f635ec0038ca90cd632045338eb906b63ac268bc0ef1a2d36361a28fcea06b363481a49939b1a264a7f9cd8d1fe53c866c68f20a02b363480a504f9b1a413a80dcd8d203540ce6c69032a06f363481b4fd39b1a3f4a77ccd8d1df13dee6c68f7a9edf36347b74d039b1a340a624cd8d189137666c68dd899bb363466e4e239b1a388a547cd8d151d2cfe6c68b3e9a5f36346974e1b9b1a386a643cd8d190d2b466c68ad09fb7348c1cc8fcf13c62ee46af807f0aba3f3c4bc83451de22c6c7394f5f868a3f3a617cc29150e30ba55acab517012ff65578ee09f9f2e3c7e7498d97f230a462e4fe79fce322a7e7cfcf0ebe3634542839f188626346438e9d1f9e299c5fe8c490a9e327c6198b670afa3d7c6408bef1fb632446c68fcf172a2a141cf8c431892153c64f8c331e2e264c53c8fb6992329e47984f5f97fa281c5028dcf14f31b9c7e7498d9f9e299c5fc8c2916ce3ccc66680b7131a29e4640800b1ebe32447fa80571d164014572822319a93d7e6798fce94f336345fc8c291f9e33344c68f3314f22ff42be8b6714ce322c25a8c011d623d7c7e98a2f15f63fd46718057165a0f2c76f4f5f9b1a3f3c5fe8bf918523ccc05b8a790afa2bb45338b95150a0e7c6218f17180240447e989931d3d3b7e7458cec9c433b7c7104fcf9b1a3f3c51a8f5f190e2b445fc8c29199a406c7a28d39059633ec7fa8ab319bd3d1646d8fd29ebf36347e78a85073e310c6248dc71d3a29e46728f5f191e3d147008c8f1e8a40046308baf137a265c64584b519c63fec59589df1eee348c5a184b51916338c59a8ffb059611dc7488f1d1aba38d43e38ec696873af43fb8b429ebf31644de899712d2323c64589671e2e12d432f8f5f19c63fec3a58b2b166a3a5c25a8c8f19163d7c6718b2b0e963fec629871f137a28ac5fe8a8514d62aac4dc87750812370c29081d71c2a2f945f0851f173a08a40508b8d1b6a3b041c28e91004234ca74bcc6113be3a5c7768ebd0fee37b27afcc8f1ebe197c4de8c8b0202319c4ef8bdb07323ddc6af8b1720892f6e4de865f0202322c6338e9713be265c4b489671e2e12d46918bbf16723bb45ed8dec9ebf31845558f5e9d2f277c78b812305963a5c6ae8d5f16720e646594bdb971a3e72700c58518a5400664786d118a53d16418871f165e28ac5fe8b07150a0e7c6478c8b096a3d14418871f137a28ac51a899717fa323c64584b513be40047538ccd179a1fdc7008c8f132e28ac38f90011d4e2f3451a8ccd1916319c41889bd17fa2a141cf84b517620e643418c931942314c532822901fe20544968db502aa08ac6a08bdb1d0214f47fe88c5157e142402e8cdf11b6338c5d4842f144e20247488ec09c03334467184691c020b2c67d88db1c4e3fd466f8bd5054a314a7a2cc6114d62aac4dc8f451a563514319852103ae38545f28be10ce2147c1398b9d18a6350c11480ff0b3a28945818b3d1b6a2b1c1c28cbf19263fbc6718ecf16562eec5c8812316ea11da700cd3911b6389a800cd8d1062277c6478c8b18ce2ff4542839f188631242a784b5185240046c68c29137a2cbc5fe8b0712d22a141cf8c431892153c64f8c3312ce3c5c07d836f0fee302c7248ef705fe38044b8904b19bd40068008bb107321a0c6498ca118a608a407f8815125a36d41158d411d0214f44628abf0a1201746058ce317523d9c4048e90a003322c4de84b519a2338c5fe8f371832101c4188c8f08d232546294cd19916319c59588091d7a33446af4e918ede3a445958b351b4129e651a8a85073e310c74e8a7911b636345768cdf12e22fe46148ccd150a0e7c78b89872002264a53ccbf918522aca825cd8d17fa1254532873720953f3e6c68bfd150a0e7c6218c491f9e0f5c53c8bfd1f9e0f5c647857d14ca2ba473e8495181e0cd46fc8e7d14ca2ff42be8495181e0cd41eb8c8f06fa3e3c6294df99bf212347c78c529bf337e45748e7d14ca2ff42be8495181e32043358c19066a19b45a68a07191e322c25a8ee91bb636347e78ae91cfa29945fe857d092a303c5f3801318320acc19a8c31137a0f5c542839f1886322c64c8bfd1cfa29942be8495181e0cd460c82b3191e27d46ce8c531552393c1eb82a51f1e10240e58e551b7a1ad47674c999926016464c8f6304a63a742b08f5314b230f42098ffc9bb731844048ce316da376c6ce8b7316f63884755852d043235ea6edcbfd191e322c6498c53054a05ec2848dda94f32b4480a8ce51e42371c53c8ae506fa3a4c66f89651bd226646148c5d17fa0df417f8aff12ee0f5c5fe8d531ea137a66f48c5892cb29e46478ae51d26337c5fe837d133230a462e8aff12ee2a141cf8c4307ae259464584b5130e40fc6f48c59201a197c71b89250d32335c72c8c61165a3d1a7a8ca65108e3d426f4cb6314ca2ff417f8c8f092a25ac19a8f8f18a53a4e5fe837d150a0e7c6218e9d07ae323c0ec89871d262ff44cc8c8f1852317457f897707ae314c5fe865f1c6e1a643668965191e2fb46308b8d0202277c6878e589d2731642ab8ba70cc63e3c6294a79933230a462e8aff12ee2a141cf8c431d3a29e462c8e9317fa1234542839f188631646e383d70afa29944238fdb066a))) (q (q (ReplayFast.packedGroup 6 0x39946fb4dbf9b7e297c6e04dc59b8a310464a4bad91ee40044c28e650246322c4dc8a85073e310c624854f193e30cc7548a711b8a0acc6098c1912fe14f466d805d15c22e345d68c0d1bfa13747734dc594e2094c6df4fb18b3a3ec2567ca7111ee12545678d44974738c47198cad09762e8c6e24a439552323c64589b918a608dc2048a429bef3f3c4bd8aff171a37da4d0c9a105963f3c4bd834515ed2e0625a8c8b19c62cac6d289bd1f9e259c78b8b8117763b043fb8e3f1c7627a4599899f1c71335666a855d1ce225a45c68f279b4a259c78b8f9d1e4e38ea55aca85073e310c624854f193e30cc7548ab49dbf28bc68d8f910cd6001c64089a71cb9335666a8fcf13c626f464584b51dbe3674077839919a2357c6b38ce3175e055c5bd8dec9dbf3f3c1a28da51e2e38fc66a8edf096a323c645880919c6346c5d78f171c7e324c7e789e3150a0e7c62989d70a1238e42008b6d1eda32043358d7d19de2dfc2348f48979f2654826ca85073e322c7e784b516422dfc5bd8d43177e100471c4ded950a0e7c621899518b2321c80d8bf919be30a4559499596da346c2348d7b0cd6001c6708c811cba18445378eb29dbf3f3c4f18da516723b926d2c477191e322c6d28c6118ce3b7c5c68f9c9dbf11dc6478c8b1b4a31846338fcf150a0e7c6218c490a9e327c6198edf12d226f44b38f17132a37b45838979209a22b46478da518c23354542839f18863b7c62e8c2917f2321c62c8c490a9e327c6198a811f9e322c63389b11b8e328423b8f67181618345e7504d9e262ca48268ebc9a37322c1438219197d3e466478f9118a536966d28dad1b2e346a6d2cedf12d211dc4de8fcf12ce3c5c5c087f7132a37b458389792099346e68d8a85073e310c624854f193e30cc76f896908ee26f45978fcf12ce3c5c6d28b291a72317454089951be237b46f78e49160e25e457d8c291302408c5fc8c0b16c629c46028e07190e32045908c590cd641347058b809b4b3b7c4b489bd165e322c7e789671e2e12d46d289751f5a03bc3fb8d231bda2efc58389e901f639b27d6cfad1b4a323c5c68edf124a11dc4de8a85073e310c624854f193e30cc75d8b81163e3e245408a71180a32045138c529c1711a46bd504d937a2cbc7e78f1701de03ec8268e0a944f19ac7c84f89857e3f3c4ba8c8b1f122e841168a27150a0e7c6218c1518b22d7a513ccbf14d63d927d6cda5171a3b7c4928477137a2a141cf8c431892153c64f8c331d52322c7e7899b1e26261c3fb90291f5a321c5c08a2718b22fdc2348ce1197e03d46774da5950a0e7c6218c490a9e327c6198edf1d5236945708e291aad37ee1fd8cde9b4b36944cc8a85073e310c624854f193e30cc6fac59311b63c026d2ca85073e310c624854f193e30cc77b8f130b26337a5c0cc8b096a338c7fd8fba9a3711dc5c68bf09dbf11dc76f8b8d17e13b7e76f89bd171a323c6458ffb18ce31845dc8d1b18a6365c5358b29163e265c542839f188631242a78c9f18662e047c8866b19023db25c0ca2717023cc41be873d00ca3ac419a8c81198a19ac6d28b551af9346e6458ffb18ce2edc7e7897b0ad211dc5978d3f1a36165c4fb8df49f230afc6458b511f2233ba6facb0715fe37d46fd8ee716393b7e23b8b8d1e4f26f46458fcf096a3b0475f8f2701de348c5df4cd5937a322c7e786c50202319c7fb4e8b96da3db27dbcb691ee127c670b8bd713e126767e784e1096a322c6878d23177e2ccc4f4874b1ab939ce1828a711a89343e3a58fcf191e343c63089e3186e3a344564ed799ca261a687cd9d1f9e279c687874b1dad32467588a0198320acc5314c37938230da687cd230e96343c7e7874b1d1a1a3a687cd0f166a2802687cfcf09c225e43a589e71a1d298e11b8a71081236f2746c9e71d1928c63948dbc985f2a141cf8c43202a3c846174a019b4228046ba4ed788720f2c6918fcf150a0e7c6218ed71c4e3a9c6148d8d202a2eec74684769daf29c45a68c8b13722aa45b58ed71b8e2d7e46d881d1fe53b5e5b98a85073e350c5c187e5168e3b4c76a8ed716be28c440e88db148e288c50f8a6294f32e0c3f28ee09b1b2a141cf8c431892153c64f8c331b19345e6918fcf13c60e6425a8c8b1a2e338c2c08d5f115a3f3c59a83451dc9363643c86e70ebe3cc2746cb3503063b92737cfcf12d213847374e69966a3f6e1a28ee49a2f08646918fcf13c6345c5b68fdb1ede348c7e789e31a2e38045bd8b6d18fa11a46bd4f6f96f628bc6f58d7b1752348c7b78e691a463f3c4f18a85073e310c62c86c509c2346403f8e8d1add39a65688a6d180a32040058eb914aa1b9c7f94f6f9f9e278c542839f18862a3462c86c509c2346403f8e8d1add37ae7e78a85073e310c6f58f6f151a138462c4f6f8cd63f3c4f18d23150a0e7c62189791bd62a347b78c5917021b1457d8e689bd719ac6408a2f1e6d39a668c8e691bd531f65b68a85073e310c335800709ca32046548ce118fa30a480a8a6d19ee0d6c75c4ce18cd632046478ce118a538066478e009fb728bc7ed8d8d16de2dec6918fcf13c6345c542839f188629e45b78b7b191e17c46bd866b19023db46294a7994f22a141cf8c43202a0afc6484a7998523a9c5e6896919e62b4462c86c51a32170c03f855d1d1a39bc66f89a7190219ac6bd8ba914f1) (ReplayFast.packedGroup 6 0x345c5df8b331fb538ce7fd8ad1150a0e7c6218e3318b212d4645902f19c6202480a8c291f9e30bc6248ce51382278c6448e7d092a2cb4593898715ca18343b1815b1d6a32043c88d949913345c5df8fcf16663f6a5a2c9c113c60a846af4d959b2a20745a28f329c6712d4645902f19c620247468fcea05f3fec5688dc7191e322c68d902f1c663fec5688a85073e310c6448e311912348c1cc8d1b1f9e3fec542839f18862b4464989c113c6357c2e1855d134e338462c4e33997e38cc7fd8a85073e310c5688c9319e63fec63e866b190230bc542839f18863c844e08fcf0d8a3fdc2e1855d1cde337c5b68a2f154933ce6708c589c672db45178d7d0a12314a63ecad1150a0e7c6218e31820238c2644cb6d1a460e647fd8ad11b8e40bc68d8c9313823f3c4f18a85073e310c61f8d5f0b8615744d38c5908d238046bd4c3f9a362a141cf8c43175e040461f8d7a99273fec542839f1886322c25a8bb9192636742c08ce316f632245d7810116da3dbc5688c5908d231f46bd4c89896a322c649858119c6280c6ce8bb913823f3c4f18c890d8a308c2e1855d134e37ac7c84c89992612d4645858119c62ee47fd8a85073e310c7e48c671c622b427b7cb6d16f62a141cf8fcf18ce35ec8168f489f232e6c4e08d17163e3fec5178f911edd37ae5cd8d9d1b1a2e2c6f549a79736270468b8b1f1ff62a141cf8c431e4239bc66f8f6f145e269c6448f909c63338462c4fc9945e36744e08d17163e2dec7fd8f911af611a47b74c679ff62a141cf8c430dce1d7c7f98c7d18b1324e5dc8ffb19163f3c78b84b5192638fc4fd863b19c6319c7e48c8f18a614247188e33150a0e7c6218baf13b233cc62c84691b4a33ba679cb6d150a0e7c6438a8d15a22fe46148a6d19e630144c38c8115f619ac6608f4919dd3f261a28fc89b4b001c670899999523eda670cce1185d33564bc8fce9e9311a433e8f4898cf3c5c71f8fcf0202060c7e44ffb92d2323c6458ffb1916319c66a4ffb98c23fec68d8fcf133225ec6d28c8b096a365c5658aff170222ac68a859719a62efc2728b7b16da35ea5c0c999132e2e046d2899915962db46e3902f15fe365c68d8fcf12f635ec2728cd3171a34525c0cc871fe620744c34ffb9ff62e02669cc8b1f9e12d45d5859714f62efa565c67d08d23f3c4bd8a85073e2bfc5658e369333323c6d28969150a322c7e789671e2e38ec4cc8cd317723fec6338c611e4e259c4b48da51e2e38ec2178d97191e2a141cf8c431892153c5b68ce91f123e44344866b1cca32045f888db1fca30a45388eb1181612cc6294ce992ce25a46d28f171c762a141cf8c431892153c64f87f71f9e25d40838ce916da365c6198ea913363f4c6e38a71180a3204335902f1af619f463a8f991a853c9e7938dfb18ea29f469c9023059537ee6478c8b1ff6319c6308d97177212d46fd8fcf191e322c7fd8c6718c227cc4f489fb197e26646d28bf7179e2db47e789791b2e38bc542839f1886371c8178995134231645d0877515e12f3e80d83fb19bd2fde542839f188631242a78c9f18663fcc7808dc70e062db481789a09bf72efc5bd8b6d1af619ac6098a4299a7259c4b48da51e2e38ec3fb8c8f137a2a141cf8c431892153c64f8c8b1f9e12d466a8b8118c236b46cb897919a637ec2178ebf059633ec7c58ff517422db47c48c751fa62fdc6e38cbf177e26844f4904c9bf7334c6478cd518c2259c4b48da51e2e38ec4cc8a851e4e31d46fd8b6d14e2365c542839f1886322c7e784b51b8e316447b8bcf1eca27a45df4dfba03637ec7f9502f9c6238cc542839f19163f3c25a8b7f16f6350c5df800f160640ba53eca85073e310c624854f193e30cc7548f311c5237ea63ac39f18862ea4234867d0f1a316463a8d431a663f4c57e87bf165234e43f38a7c9e4f2a141cf8c431892153c64f8c3311b6164c7804cd3991e3354630896712d2369478b8e3b13323f3c6698f2705963c746cb8dad12ce25a478b8e3b13322a141cf8c431892153c64f8c8b1f9e12d41658e7120462db476f8a05140e3d845df89e9203e41346a1867d1af619ac0038c81148e236c5e54f1da046371c7f988db1fa53c9e4b48b8d1e4d3d8676f8a07140a2a141cf8c431892153c64f8b6d1b2e36b45548f611f22001c2728a4704f63fba76fcedf1569334e3fb89bd12ea08b42178f8b19a63afa4d0cd971b5a323c6bd866b182636fc4738c5297033f3c4f38b81059639c425a8c8f1916338c66a8c611b4a3f3c78b89a11e3a26146d28e3513d62e3c74c8ec51b4a40b47e74e9999aa343c6ce87f705963a6467d81231c822cac6478c611b4a38bc71689bd165e3f3c4b38c5316122cd45d18979068a34347728baf18021f9c7fa8c0d1dce236426e8ad9007235643528c651b5e125a600caa9191626e4542839f188629c43cb8acf18b23f4c5008c009747323c59a8c531552322c4dc8a85073e310c7e78a8d1b8e3164538823711ee35142908a791a86255c5818ba29e3b348c6498e3f1e3a3ea4599899d175637dc4de8da5160e2cbc7e789791a1a2a141cf8c431b8e31646a1874507221fdc5958da5165e23dc8008c8f191626e462988e7175a36fc152881b182631a429e8d8500ba28545638e809bef321c5fc8c2920360b2c67d902b1566337a4d0cb811b4a259c78b8e3b1342)) (q (ReplayFast.packedGroup 6 0x2ece6478c9318c22ecc25a8c8b19c6348c81682f31dae35bc65f8a85073e310c4dc82850796400424a8c589373322c25a8ce3205a3b5c59686cd15f62e346bc5001950a0e7c6218c592002323c64589b91b8e350c1c88c5311ce0a946df8c411b0935be542839f18863f3c5d088f718b21d2c27083cb1add3b5e6478c8b1926318425a8ce31a4632fc7fd8ed71e96239c6294f4b991e324c6308f4b14e2322c4dc8dc7205a24947e78bb312f23fec542839f1886301460c82b31b1a36fc7908a0c9daf2a141cf8c4318922dac5b38ed6941b1c0c5068cde9e97323c761502d896a323c6458ce31a4632fc6498c611ff62a141cf8c43189226e48168f4b15f63f3c4bc83451c6d3d2e4c38ce5191e314c11b8bd0a05b3f3c25a8c8b19c640b45818f4b0e963a32816cfcf12f240b471b84e11e97323c6458c9318c23f3c25a8ce31a462efc4dc8bb313d232fc7fd8a85073e310c7a58c531cd22ebc6e28b8b1b1937165688c5911ee37125d9c4b5191e322c6718d23192631847fd8c2f191632fc5d98c8f18a608dc5e8cb671ee22f447b64d239a46343c542839f1886324462c8c8f18a62b3c5d78c9318c23fec6458f9512ce323c6298acf175e324c6308ffb1ebe30641598c8f1926290c6304f5f9ebe323c6298acf175e324c6308aa914e62ecc2048dbd14f214827afcc2f14e212547af4967950a0e7c6488dc71a86323c6298c8f192631845d98a7312ce1b345678baf15522ac45b38a31156a2d9c5398c050cda30641598eea956b2ad4596828514023ac47598aa10c2236f41598afd1cba2a141cf8c431892153c64f8c331af233b478b4f95985e29c424a8797181e26e45004f178b822a02500caa9140132467fd8ad116ce32427afc797181d363e2048d8e92cf3fec542839f1886259c5b3901518523a9c5b58f5f1c4d259e6478c8b192631844dc8acf175e348c6878aa912d22a141cf8c431892153c64f8c331f9e259c78b8c911b8e316447b8f9514e63bbc1598521195229e475c81751a8629545c686e715ce3e8c7808e3b0b0625d44df810719f636a2567cfcf13ce2b3c7348fce9ebf2bec7e789791ebe38da518ca7319b6320460c800b056628c475c4c91991e324c6308aa91ff62a345688a7317663242567cc8f192631845548ffb191626e45678a8d15a229cc76d8c9198a61e5c11b8c909db73fec5b38ad0959f348c6878a85073e310c62c8acf191e324c6308d231a1e2a141cf8c4318b223dc8008dc7191626e43668aa91f2a3bbc2908a791f46350a567cc8f192631848008c8b13722aa47fd8b67185e15f45674fa39b1a2e345968fa29f2b323c6498c611ff630bc5388f949927322c7e784b513c6324c4568edb1a46335476d8d230732324c45689c11f9e278c542839f18862dec5b68ded1a32357c3628bb91d0e31643f884691af63fec6338ce09d0f3f3c76d8d2313c6324c4568ded1a32055c7fd8e8699ab338c4048c369bdb3b6c5b68b7b192624944e08ffb1bda0d5466a8d1b187e2b4480d817519be2e346b14ded82022ebc76d8b7b1a460e6464988ad13823f3c4f18d6702ae37b268dcd1b02023fec6338c7c9db7322c25a8bbf1db618ec4048e109db7338c649892513823fec76d8b3b1a36322c65f8c93115a27047e789e31ff62a141cf8c431b8e31642348e011aba2e844948ca10d06308c7078007133231f26aeca85073e310c59d8c591c0211a46e38d1b191632fc64988ad13823f3c4f18ffb1aba2a141cf8c431676316470084691a3635045d28c8f191632fc7218c8f191632fc40a8e0108d2346c7e7866b09ca3a2462b8e19105e01745268eaf1eea314c4038d829c8733bc2848c529abb32843fe86831846383c0038c7d19523eda76dcad1190e2fe46148fcf12f2406c3af8175199a337c0ab89a49c1f346c6478e0f19dd2cee25a8c8b177e350459d8fcf0802278c080888d1db6357472185a9160633026a0c4b519162efc65f8c93115a27047e789e312ce35045dc89f713f618ec6718edd17722a141cf8c8f175e04047a48e751ff62db40038c7d19523dc276ecedd0d8a308c34181831de2243c2378c6512f2125a76ecc93115a27047e789e31ff63b746118157145e40bc542839f1886371c62c8d4316fe2652817cf9115a1350625a8c8b177e38446458cbf1ff612d4645880919c62db4542839f1a8212d4645880919c6346c542839f1f22371c6a18b7f187e001c6548f709a832b4463e8dc7187e2dfc6a14e8795a2406c0ba8cde9dbb2a141cf8f491ff6323c5d8868318a6142476e866b1d123a1c6a0882f205e310c6e38c591a86328440a8929100e36ec7be8982a05f3e445684edd945e33ba73accef1c1f14246294e119662324c45689c11f9e278c6b28d5f16122ce45a28e111c1e3bc432b82a11ce92d1658489e3138235945a283570f723b72649cc8b096a324c8178deb175e04044048ce3209a3f9c7b7504d997e3e4425a8c8b1012338c5b48fe71f9e278c6e3904d187e001c6548f709bd737ac25a8c8b1dca3c5c71f8d1719c640bc7f38fc89f231d7c3738ff29f93319c7e44deb9e2e3b9471f84b519162efc68b8ce3205e3f9c6f58f909dcb2ce47e789e3068a3b9268bd02f1382322c25a8d171f9e2ccc4f183451dc9345e5df8d17165a3632817c4b5191640bc67188091f9e27044f18e33163e) (ReplayFast.packedGroup 6 0x33265d98cc91d3933d656b8bb2a017330c6cdccbf17853f3e5fc854f16ce2d8c6728fcf181534065558d011b792a360058a8d02a2366c6ee4d879392361a6ebc4091556375c6de4f699a5a327c6198f68a09328e451b8e1a9baf1ad43968ddc988f19ac6238a8316da2c2c6ee4f498e7a2baa64dcbb313be197c64d4b0b96f608646bd4b0192f20d143584c4796da3db43368c190566311c5b68f6d18320acc33e8aa716022c2c32f81a115b63d247eb8dd696172ecc5b68f6d17ce004c60c82b314ca0afc33e8ba9161641247eb8c871a12304c1cf82110e6e402c67a8e9f1a863cac630870314c1311e623867d17522a9c56d8b0b16024122689cb6d169a35f4284873d1c4a2dcc7104a2d945a2d2c51c8e1a98132dec6be4c47988e302470d5049976619f4440866b1b8e316474e8ed3209231844ef81011e563b646a18b21073e35f428489ce960319f44408ba9154e0d145858b011a263184204885b1b7d2c067668bb3068a0afc5d48fd7190e34244c38c13073e29fc0ba8f4915a22cf469c8b0113192c2e62d8b031615304e5d98aed130e353c66f4d1397662dc46e38c591e56344c6a18dd79a120e7a585cecd1886316c1cf8b3d1a5a272c656500b94521cdc1668d4895270cdc5d94cdd8f9a2eca766c26917652ff63848bb296e310645d94b4981a22eca692c8fd176539ee0fb8bb29bb31a445d94ffd88f23ff252aca551d713ff65148ffc9d1f15f47474a13915228ac5088a13193e30cc7cb8dd90afa25a45368b67132e2d34005865b12a63a1469e8b8d1cf612a45d98c6b03ee3494547817b152e15846d18a5b18163a0c5cb8f0d19be3d6c8028ef69cf7196c4a98e7b1a7a2f5c19288a916922dc47128b8317fa388437d8da3152e3b3466e8a9320153c365d986911e1a353c7894d25952634926ecca6d16ce2d346ec8a6d16162d9c5a6866d1902002c5468a731c492c2e79a893510d633726ecc3351e6a24d44358325151a28dc5b88dd918a62a3c79d8ddd16222dec5248b0b1bad29ce5b88a4914e52a362e38f7094e73204005866d16f6366c1118e209647270c5914f8d960625c47c6504994d6331a5dfcc81177219ac6be4ff592fe397c78090171fe937d640e8df49793302c80a8fcf87822fc281fcb0717661a447f28ea7139225dc5e68cdf207e26fc6ff87451b51373e3af8dce985f0e7c621901497772ecc47e8cc3159a2eec5e14a859892153a65fcab1178d351655585ff1a89322e65f8c8a95df2bbc6454a099412322a4e7c9cf19153f0e7e18c8a9f6b3ed46454c9d993a322a781cf031915338e6718c8a9e0b3c146454ed396f62abc2148ed29b9f1b9c6e74d9b8ac6299c75c4ff59656270c7604fc18b2e2ccc7e04ccd97661a447538ccd179a3fd47134dd3969a29b46e95047988e302480d90469e7b3cf415a8c811b5930b65b7811b1af5340635a872d1c492b566808ad493e32f5c70b89f1185a121c6cd4ffb94aa3ae27facff519bd2b262968d7a9623299c5884d278446349a54cca9b15323942541c509050e33ba69ccbb311fa34e24fdcbb311fa26f459488ab1be627ec7604d9796ca03d46be4b3f947e28f459f4c919446287c70f4cbf976e262c4c88aef1d460a145704cf796ce33dc1ad8eb89e0f26444c58bb719162bbc21c82851a5e3c1c7894dad940a281c6e74c939a5e33927aacc8518a52bbe5818aee97c722c43ba8ceb17c60172559cea715663d52647cd030a9d409e2c28c8518a52fc65d988fd17e12c8e59181bd204d2ece5d98c8f192631846d68cbf1922365c5008c52997f2ecc5b68c8b197e2a0c5648bb31ff62a141cf8c43189230bc6458fcf197d30be67282bf130d2a0e541866b19023f3c6cbcbb31ff62db46478c9318c2365c5e48c2e9f9f323c6498c61176636b46cb8bd118a52b266478c9318c22ecc6d68d971ff62b246178fcf177e2db46028a0118a53f3e6478c9314d631825dfc4b5191e322c5df8cbf1ff62b246178afb1f9e25e4542839f2092371c6498c61176636b46cb8a73151a304c6028c810cd633bc6be8ba916422dfc6a18c530802255c65688e714c616a46df8aab1d2a2e847cf4c1396da2eca539cbb316da0acc60c8ffb159230bc6478c9318c22ecc6cb8c049593323c6498c61176636b46458ac917662da46478c9318c229cc6d68d970016254c6098c451b3a2aa45bd8dbd1afa2a746294d9d97662da44a98c4515062ea46478c9318c241246e38dad1b2e2edc7fd8a85073e322c7e784b5197e36745df89e9151a35f45908b7f1a86100457e8957195a225c7358d7f180d2b266488fb7197d32465d98b69191e324c6308dad1b2e2ac45bd8c531922323c6298bb3192631845548a731b5a365c54e8dbd0a42304c53d8095159132466be866b09ca304c7754a8d991e2ecc2848c529507323c6498c61176636b46cb8a83191541266478c9318c22ecc6d68d971ff6322c6438ad117f22da4614904917663fec5688b69191e324c6308a73151a321c6d68d9719162c946488ae5197e301442c8f90a09341245d48d2312a631145414d2397662da46478c9318c229cc6d68eb914aa1b9c799504995f63f3c8248b8d1af12a0e6bd8cef16f62a0a564cbb316d2323c6498c6114e636b46cb8c8b001619ac75c8d7b19de2dec5648cbe9f2332040058eb897673fec5d98f9115a1)))) (q (q (q (ReplayFast.packedGroup 6 0x3182753c49d19393cce7998ea7170e2aca799c8db103a3cca753cea7179a337c7138ccd1a9e28d44ee903e9ffb2cd45075035842215f453290351ff935ae5488d6a97f72fec7e78fb31eaa31147454b1196ce2fec7e78fb31eaa3db4622cbd10cda30641598eea999331546644bfb958a2fec5b48f6a97f72fec6968d0902ea2b145f58c4516221d7c5c686e710f22b8c66b8c3319be327c4c78e5b1d4a153c5928c491af21cac1e58c5b1962320c6134c4592a631145fd8d09158a2fac51f8d09190a326c7b58b211e1d28fe51f86e7158a05d45718c33193e27442a74a3f80162cfc640865b158a299c7568f6a95c73c047988c0319ae170462f8ae2947328e451f8a3d15a928e67808a39146e2b524e8cac517f63dac7958c4918b6342479d8c8513a2254c6228cbc93a331245628f2b18b62fec6848c851e763edc51d8abd0fca2dfc77084e519793dae7b58cb097f705d45628b8d0dce1d7c5fd8cd719bd282624e83cd14113ab68278f5698df3dec5fd4cbd96fe19f465e4d8b940e28145b38111016e2fbc6368dd094bf171c2b18a0895172df45454f0d87d63d52585cc810cd630645858ddf15063d524d5c6b50e5a273a77bca6b1f9e2db46028c8118320acc6eb8f549f673ecc0a3808514123422507c345141d3f3e11b8f54a0533c546848cb1137e2cac7c590291d820f047894b1f9c4e3a9c6148987163e2d9c7e78ce520523c4a576c1691ea93d6e57f8de70cbe2a4a4b7cc1312de25b424a8d2f0a9e2a4c621839f193e30cc754821112d23d6c66f8aed14c6339469689bd165234e477b89fb115634fc8054c13892a34bc2a78c9f18663aa4423821112d2304c4d58495042234bc2a78c9f18663c346f3897112ee337c3738f3e935733944d5897112ee3d6c4cfccdf1a723bda4d5cea9108e25a46f38b1515f62bfc7ad89ab1e253c3624a8d2f0a9e327c6198ea9108e25a457d8aff1eb62e347864b4996e62d345b68b7b1c41361e5978ce51b0d39ee24a8f8e99072dfc6414dc78cd6311c2348cee9f1732c45dd8025197d323611b8eb096ef06d43ce900a95133aa47148d391f5e22ac77b4e1393123d9c4c74b239a1234b42be89c113be2c8c4ef8b3113e62ce451d8e0d19363c94658886b0afa29947bc8bab190219ac3368be51c2a384c544857d14ca14245b68efd150635f415280a116ee323469d4b23978e402c55e83991abe2ebc4048cb116da3a2c5bd866d190231b4770866b1af635f46898aa3149e1a5c6d68b4b07ae3732792c9df13822c1c794880912da357c1508dfe9b432cd4404863b1b41332659a865f1fc61d2c78a8ed913ca3bea80dccc9203534de5d98b031a6e3c92692cd2516452d167c68bb29feb34947fa4cdd99ba2d126eccdd91f153eee6928fba986f337461b4f679a4a3d9a699cd331b8d3e9e7d38bb29e233c445d94fcb9f962eca507ca0f17653fae7f58bb29ed73dac5d94af395e62eca794cf2917653cae7958bb295af2b5c5d950059cf64012657ccaf176526ae6928dd91355335e6ec8cd69f8f3f1c5d949b199ba26c2814cd25205140ae6ec902a9e8337647a04d4f9a9e2eca7eecdd91fb93ee67dc8bb2a08737648214fab9a4a3eaa7f6cfed17653d767ae8bb29fa33f445d94a7f94fe2eca673ccdd19cd3e766928f9c9f7f3efc5d94fc59f8a2eca7d7cd251f5d3f567ea8bb29bcf379c5d94f239e462eca766cf2517653b6676c8bb29be737cc5d94adb95b6406a639cc731b8d350e6a18dc69a7f349469f4e9d9d3a406a69dcd3b203532866508dc69527316480d4e0d9c1a2eca6ffcdff176526966ec89a49d8334947604ebf9a4a3afa6d4cdd91b5136865498da09d7b349475e4ebb9a4a3aea656cecd195935e673d8d789aeb2a4c6ba4d71969235c26b6cb491ad9359e66e8d669ac737646b14d61969235826afccdd1abd308e66e8c229807376460149a39a4a2ecc4d1899f1d7e3b0407d8fec949333746928bb3137a2cbc5848d5f02c60a8475e8dff162e25b476c4efd8a123bf47bc4fe994c63fa255ecbb319ba2aa45628aaf13e62ac44dd8abd196220247948c37178631dc4c58991149233745d9901b13e62ac45548ac5155e2af46588809137630dc5e18c771e522e5c7aa8a5f16e23dac0d08e9d1a76316c1c88169054a12547478c6f1b1529265408c33193e153c1a28d02957b3d5455e8abb14be217c641886b1ef219b46408c6d0cd62d446898a491d592dc65b889d113962c02641c86b1d162db433e8c82940733744e083990f3a357a7e0cbb3176e2eec65f80251f813a9657d8aff1d49373624688471b99395e5548e5697db1cdc5f64fe397662cd457d865f0e963f8a6b2ccdd1aca280c6114d9f9b3e2eca807c7631062403a6e3cdc72037406c5689047190e3cf47eb49f996c62fba7ebcad11fae2e345f8500ba0162a9a7ebcc8715a23f5c4fc8d25137a26345c68ec093f3349456889bd171a3aea4c6cbb301f626f45838b2f131a25dc6ff8aff01de27e4704898113b6381279eca691652261c0ec8f3c95a32b4480d8111016e3fca80dd01b19be2e347d28dd92036337c5c68971190e2fe46148f8718b926363fb898c9f4b37645d989bf12e22c1c4e48aff1bce36a44ee87451bfd27365fe8c4315a60e7c69689cd13a23e92531c98b13223bda530cc1b11ee36fa74fcdd71a05) (ReplayFast.packedGroup 6 0x11a44d54f419eaa33bc6bd850916f6273a726cbeb195230645328e2716ce3932713cf330a9e3dfc6058d8f158a2fe46728f6701ce3d547458cb099ef32a460c8cf699bb363c56288091ff92cce6c78ac510122cc45998fa70c763372791ccdb1d1e266a535cf3317f2153c6728c9f181634e46198bf11e1b22ac5404a019f862f445b389cf14023db26c7cf331eaa217c6c784091e1a32c45358fc317f2352c7918c331c4e3ccc7918c331eaa217c7a08d8f161210247868a6b1f862fe46a589e712f20d145b88d091f76304c6078c1914020acc4e78a6117a2324a713cd3b1a0623dc6df82b31832303c7478a230c223fa46728e271fe9304e6a58c131bce2bec4cd4f239b1e2c247aa84091e1a3f0c6a58c9f0a9e34bc68188f713ce25e46df8b710566342460c8fbb144626227ddccb1165e26f47c58dff01f63eea7a0cf411b1f3d547868cb11a962ebc3688ffd1a753d067aa84091f863d0447b8dbf056630645b54f419eaa10247e18d4b152634bc69d854f193e30cc5b58c19056636fc3468ad31e8237d25b5cb6b1ed93c367868fc31b1e352c2348d3b152619f47918c5a9b1f3d545b68d8f1eda2aa464089cf0cd633627e5c1b51f953d762e08a8097d7282410c8287139d306e5048f3b14be3422610cbf91e652d5e5ab8c20941328246248c1b1e6628247e18ac5196220246848bbb17d64052504ccb114123f0c56289df1a5a3f0c5628809177230dc8058b311e492eee5dd8f4913c232fa504cf331f862b146588bb917f228247ae8fc3158a32c450489ef1866262440489df1e9127be6a58c1b1a5e3f0c5628fe914c627b481a8cde9ebb3d746818ce5165e3c924f6c83113da27bc80589cd01fe2bb424a8a650afa303c3368c191c2e2f5c2039037183a2ea45778c5a9ebb3f0c56288091ff9306e7998fc3158a27045048cb117722fe46728b2b171a3b027e1cfc318363422713cf8b1a11352e6a58e27158a326c58d8f5c93572c2c7594e279c4e2db44d58d4b1b1e279c7b949ab9556389c5b68d8f94e23f3c7aa89ab1b1d389e6a58af31961266e754899b1c52389c4c28a8718bd352e6a58ac517f63daa7a4c9c11656039c75e81631abd2d9631a8d9716ca18a45aa8f489a97352c5fd8cb09a972cd43a58d4b1376197c76c4d4b9eaa08dc7998a6b1eaa352c5f38f7f1eda2c445ad8b6b149233245248f551a962f9c7b68b6b176e3e2c6848c8f13a63d542048a6b177236f42908be51736352c5f38f6d16d629245db8f8b1a123c1c5ad8b591efe2c444ea885f181e1d2c59a8c491a06316c62a877509e2273c73b8ba917c627c273bce77173635d45da8e811732285c6b88b41172e28a43384c8f8a9e327c6198fe31e2933267098f67186633246478c0a97c707445f14a499e6629ac7aa8d4b17ce3db45b58b5b16222fe467289891a0630cc664c9d31991352e7aa840914d6206c6de832f1a9527567998b2b164e329c6054bfb9e662fec7aa8b6d10d63a2c5328c81183219ac15989d514922eac7aa886b1d162db45858a7b175232b2524d0151d3a375c5628101085229224eacf5510d63a2c60c82b3190229945b68b9b13aa340474f8ac51e5629ec62d4d019e662fec5fc8d0119c929ee33e8b0a9a033d544358d0102022b147b68a711356197c7aa866d1902306453d866b0566273c28488e719de36fc5d48ba110be3bf45cc8d6c9a033d54435865f1a023d544358f6d19362c846408c190cd6292455e82191da9340656289ab14e23db43368a7b139e14244738d009493326c59089df1eaa273c2848d7d177229224eacf331eaa3124549854f17f6327c80a8c3313aa3d5455e8b7b04323b84336886b1ed927564e7850910d627545df89d51eaa273c32f886b0a1226ac4738a711a023cdc5414bbf958a277c64d8b2116723bec7f48f37177e2922680cc81183219ac1598d7d1b7a2c844dd8ed893ab3d544e7886b0202275456289ab11ce29c45418f370cda30641598d011b7a3a747b9cb711ee52a0e624854f193e29c44738c331fd23bec5418a7f1ee636f4159897f18552a0e7998d090a122fec80a8c490a9e3a7442f8e8b14ca19b419a8c8118323dec33582b31bae2b140da8d2915063d9c6be82bf18162d548014cad98b62cf658181a1167a32b2819cc8120663c6c56d8c129d6f3acc54d8eb69ba328145038dd0939326fc4b989c915f217046f989ff160e37fc3a28da89e5b2a147544b5796ae265c7968b9f1d5230cc3af898896af265c7968b5719d63f5440e8e2a99d7265c7968ceb167e19ac65d8c43073e2d5c4c58d091f8232c44de8d2d1df6402c69f8e2b16a2309a675ccbb18860e7c4c58d0916ae3f046588d29137a34b44bd8aff171a37cc5d585971df6402c55e8fef1a7e19b46528e2a9fab22ac7ea4d3f965222ac69f4cbb99762e7a5abcb8d16ad32ee624854f193e30cc7544b57932e3cb45cf898b17e22d5c5dc8cbb18860e7c6848d2d1f163aa46618c33193e263c2a782f51a0633ac6818d091f162ee44fa879d14ea28ec77b8b3f1da533ae8058bc3036a117407a8ac519d6094c6a381d699772e7c7548c33193e31242a74b57932e3cb47d7881d1c55398607a8da29447299c5b3885f12d52a165428c32943f287c5118b4d183239845ab896a9443288450f8cba9e6730a47994a85950a327a559c91517d6)) (q (ReplayFast.packedGroup 6 0x2bb6533800b0cb632047564c439886352e5aa839e97f334e47868fae9f9f10bc7e74b559e662d545fc8d4b15da34bc6728fc3158a27145978a0119622cac0738b8d1d812cbe7998b5517f2352c5768d2f19ca3f0c5628b2f1e4a3ccc7f48d4b15da34bc2a78b5517f233945f58b6d1e6e0cd46408c191616331433588811da6377c7aa8c0b171a2fc2792ccb101ce3c927aacb651ea93fa67998fc3158a352c5768d2f0a9e327c6198b5517f233947f48d091a5a28045dd4d2d9e66352c5768d2f0a9e2d545fc8ce51f862b1464f8c331fd234b45bb8f6718162d8c6848beb1cbe19b419a8c8118323dec6628e4b177608bc6948b0b1da60afc3c68ddf1da218a47304e5f9e66352c5768d2f0a9e2d545fc8ce51f862b1464f8c331fd234b45bb8f671efe302a7e7c3c115013f0e7998d4b15da34bc2a78c9f18662d545fc8ce517d63f0c7e78a71198e0acc60c8f7f18162fc472f8f3317d629c47e78fc3198e0acc60c8d4b15da34bc2a78c9f18662d545fc8ce50afa329479a8c0f12de3f1c8144e5f9cbe25fc53590171bea266a576caed17d629944d48e8f19b62f146588a0914422b145558cc70566148472f897f17ae3d5442f8a1f1c3628cc6458f3314ca274c5f589a9178a28845628aed1eaa3db45ad8c5510be303c3088e8f1412331c159897f1cbe3dfc5aa8d091df626246198f231e0227245408d3909ea329c8028c0a931326247c58e12978b2bb47458f549443299457689a91d1e3dfc5aa8cb1144232c45e28d2d13be202461b900b166218ec7924a219a123fa4619898901ce384a4d4cbeb18d620c45aa866d1902306407b853d056626a45628a2118b63ccc5108c19080e19b45aa8beb14c6288460c82b313522b145328b55135619b45aa8a0b1e92125463749ab99be26ac67f89911316306415989a9158a19b45768b55092a24248248f7b1fd23a8c7b48c3315c2329c2ad8bf11f5e263c0738b63188e32c24d5c9ab13da3d244c449ed97d630cc4f68fe894c7312480a854f193e30cc7f48a63201e3c5262dcd091a5a277c6618c5b196228245698809186e402c5e18fa70c761eec40a8c2717560174591876320923dec6d34c5b95da2db46234bbb996220245dd4f1599be3f1c78a4f4998320acc4d48ac514ca26ac658880913be3d22510cc19056626a45628be7002619b45eb8a6517d620c45aa8a29206a18442c98d49144241247bd89ab012e386c6588a3315a6322e7848c8b18b609cc67e4ad39e6632c440489c11a1234b44ef8bbb186e40548058ad30c761a0c6af49a997d63f0c4d44c6fa09231ba7fdcf7b0cb63fea5cfc9691d522e7c6b14c91a09232425aacb5514022d9c5368b4d1f02306c53b866d1902002c5468fb71c4a2af45bd8a7319213e067458f54992332447c08e1c940321ac7aa4b5596ce29b460d8beb1a9632c47aa8b55157a217c5008ac510123ca45cb8ab11ffa373c64090331eda3adc2dd8b83152a28446288e8314b228ac61281511ba1373e5038a051b9d2ac66588a01158a3ca44ef880916aa2af44f98ab11eaa2d9c5368a77169a273c0d08a230cda32447bd8e1b209230dc7c08bc3170634ec63b4a019eaa3f3c50049cf9962277c4048b5513e6352c697854f193e30cc7f48d2d186e402a5aacf3316aa273c7aa8b6714da306c53b8b4d17d6352c42f8f71095205ec5e8800b0cb60c945ef8a9715da32047428f811a8e34bc75b8add1c36153c6528bef2066284c22e8dd096ab3ccc4e78f5519622d9c60d8d4b16aa217c7b884a902f62f4432d8953064a3f3c54b8aed1ad634f45628d4715d634bc2a78c0b164e3ca45cb8beb09e21b9c22e81d11ed239e47648ba91b4134ee62d8f0897d7352c5f58d3b16123fbc6a58beb1a5e2d9c5a68c1b14ce3d5442f886b1d62349c7268bd10cda001c7128f41169229cc43c867d16952c265848cb097d73fbc60d8a6717d632c48138b69169a33dc69380071eaa3d045118bd10be214b43368e25169229cc5a54beb95da3fbc5b38beb1fde2d9c6c78ac51012306c5338a7719022f9c0058cdd1d723dc46818151097237742a789f3157a374c5258f692016277c61b4beb9eda3d527f7cd8f158a277c7998bf91a963fbc5f58ca71b1e2b144d88b7716e234b24d8cd4b17d6153c6978c491b1e2b144d88efd15a53fbe69d8d030a9e339464f8fef186632c45328aed16da3d747998fef19622db45768d8f158a2ddc7b38c0b188e3dfa7aecd2d1fd2311c74749a589ae201c72a4c4788d22c2a7f7cd8f158a20247a44beb9e662fac6c78ac517f2352c7f78b091eaa32c44358b6d1d1632043358f4108d234bc6728b771a5a2f146234d639472055c4ba8d63134a3d727f7cd8f158a352c4d88fef189234bc77e8ad29fdf3fbc7998bf919ca3d9c6058b331b1e2b144e089af01f60a8475e8d5f162a27646f34b339e662ccc6588aa719862d8c5fc8ce51b1e2b144d88beb1ace2ec41cc8c2720162f0c641886b0e7a3f2c3148e4d1bca20546394d679e662fe46728b2f1b1e2b144e08d4b1ace357c5d78e27161629ec7888ba908d20d5c5498b3d18b53fbe5b88d2c9dfb2bb45328beb1eaa217c40384d7161232c45b68f791dfa19b464089cf0cd62af45bd8fef1e82344c2f8852d149e2d2a584cd8f158a20247fe4b339b1e2b144048c371666402a4d5caed16da) (ReplayFast.packedGroup 6 0x2a4c5aa8ca10ac207046b480591a2135a65fe8d689a7f266c80a8ea70a9e327c6198d3f1d52337a4eccbaf13b229445028a071e6e19b470e8c810cd63a946d68d4316062ecc4bb8de69d4b3a9c2a78c9f18663cb480a8f0519be3a947e28f3e981330247124a51892a28145038f370cda38741eb833513a6388c5288f8e96533cb44cd90151a7e2ca466f4b3996722c7c5038a051336296c652866d16ba387259ccea71336361c59c8a07140a3a9c4cd8d871e5e19b46408e1d0cd62f9c7978a05140e19b40ec8e1c97cf2f9c74e89791fd6283c6a18b1716422b2480d898719ca26f478880fb171a3aea59cd015137a2ce45668c53206a2fb45498c6113be280c64d4b399d3a25e45078f11162e03ec5c68eba9407280c59c8f0295932db43f88ac897cf274c7978be70026320433583350cda08442be8a690e6e2e9c5148a931a92294432f8ba11ca22e648278e231ac22a8c5d48cee963f15f45028a07163e32943368e1d18da0f5c6e6848d18320acc19a8c31108e266c80a8a65159a26f462982a51532028454f8a931942308c6de8c609847277c39d868318452c7e4cd90151d4e153c64f8c33159a34fc66f8c531d5340542be8a651d523a9c2a78fc71e0a2c7c5708f3112d63ccc1eb833506fa39ea69fc9bd1d4e153c64f8c331d523a947148f3f1a7e25dc4fd8f0296bb211c6528c810f2212343358b5d1526197c2be833507ae394460c82b30cda325c8278e9d0cd629945b789d31b5a350c7958ecd13ca2f1c6308dd718a52f1e5e38e2316f62a8c6be4a5b9d4e361c80a8f2d137a296c7969015150a15f45b68a6513a612543f8896b0cda30642038e23054a11a46e44a8595263c1432f8cdf150a3a947e24a5b9d3a25e45078b291e222c5c66f80fb1d762a144558e289b7b36f452d8cb51cad3f164bb8de6992f12345b78847194a32043c8866b16ba325c5d98b8d1f89325e6a1811b192d2d765b785f10fe22d72594c9791b3e2b84594855b1f713c167e389711eb62b824cdc99b1e123c1452f898b150a2a1c5368b0714aa3204756865a9e5b310c7964a8598862a1479f496992d228e27adcc431eb53cce7998c4317912ece6218bb31892153c64f8c33146a3f9479f8c2919be3be47c68c58a037310c80d4cb19e66327465881b5185d2d565aa8d32a02b310c80a8f329a87352c6a14e9d98863a72753cc4318913c266218f089943352c6504a9398862a4a605cc0b1e65266e4cd8ea713362b5c30d8baf13a63db454b8a6716d229dc5148a8b1f6e3de475c4a97952e299c5b48d270c222dfc759866d1902002c7db8247145a2d247124f6d988627645338b691892153c7fd8c3519be21e46a78d349d4f3a9c6218b6715ae31242a78c9f18662b345d78a671ff6314c7b68bd10cda0cd46408c1917c2002c1598eb91dd631840808a9302ea310c6a58b8d1c2a31242a78c3519be260c5ca8879188631242a78c3519be271c69a8b9f1325260e74e89830e5210dc7ee8ca11252201c6dc4a979886091c80d8d349337266c30d8ea69337310c5338ad71892153c4cd8c4314ce2da47fd8a970fe22a4c5c68175188631242a78c3519be410c6218c490a9e30d466f8d7b195e060c4ba8b1b1bcd410e74e89bf20852a5e6a58c4313a62d345338b6914ee349c54b8c4314ce2da46938a7714fe352c4e98a6716d23fec5ca887916fe350c7f58a8d16d2299c5f48611086e3e447594a7f952629fc5148a8b1f6e3de475c4a7f98862d34624854f16d23fec7cb8c3514ee337c53f8c431a9631242a78b691ff630d466f8b4d172a29dc5468b47168a350a54bce9d1fd6350c5a38b7f203634d24cdcacd19c6327c6198b671ff630d44cd8ec318c2277c6298169152e2a545498f7119522a3c6a589df19c6271c17d8ce71aca2f0c2548de5102a1a0c6504a8f82ea337a7b8cf71178605d45474ea79d4e27cc1e68fb49337310c56b8a6716ce3fec624854f193e30cc6718acd18a62f447b68bc30cda30641598eeb18c2277c0ba8a8f988631242a78c35172a337c4e38d6502ae3a7443c89929af72e5443c8a8c96ff2dfc2968d7b0cd632047458a8e9a6b310c624854f1a6a266a7bccb4d06b612e470f8f789517002c5458c811d162a3a53fcd4b168a29fc67a8d43168e2b8270fc66d17ce387c5578de095172ab45454b4796fe2d1c6168e2109c92a366218c490a9e264c69acc9f186531ae2848e249b5b2dfc6164ad795ae2ebc5338dad1886299c56b8baf07ae31ac69a8b67180a0cd46408a8d14a22b3462981011cf62a4a635ca6715ae2ebc52a800b19023d5a6d6cdad19023d5a6c5c73d00ca368a56bcad71b1631ac6af8bb91a6a3cec4e04d5f98862e54624854f1abe310c6a5857d16ce299c1eb81511d72002c6548aed19022b344b58f571526314c761865f152a318469b8c251936350c52d8b2116723c7c64e4d5f9b5a32046528993193e30ca56bcd8b18863a7456b8bb91a6a3cec4e04b07801636b452acb6714da295256bcc430afa2d9c5338c490a9e2b5c6d68c351902337c4b589bf15262e3482149c193822c1c4ef8d5f05420e647818b31167237fc4b68ed89e77171c79d85631c4a314c336886b1d152b5e621857d16ce299c624854f02a2148c75c800b1902327c4b58c3315263aa453f8ad715c1264e6218d4b1892153c61a89931e61))) (q (q (ReplayFast.packedGroup 5 0x27046304ce39e6a3a9c2a78bb9133640547b38c0b16c626f4671857d14ca281c5028c050cda0cd470e8cc505ea0df46d18abf178603bc5c68ebe9e6b2ee4753899b0a9e405479a87f1193e3cb48278c330cda32947824f359772266c75390151ece29945038a050a9e3cd43368e1d14ca3cd419a8cc50cda2db460582f506fa362c4e98e229e0b3c145448cde96732ce46cf8cbf1b3e3a9c4cd8b391842339458b8acd16fa21ac0db904f0cda2e347de8c1e96fb3a9c2a78b7d18162e345f84b179b3e3a9c4cd8b39184233942a78b1715ea3a2a58bcc9f18662c5c7618c61171a278258bcea70a9e327c6198e9d14de266c6108ce5162e2fc44f08c0b18c23dfc5fa8d449e1b1f9c7864cbf997e30cc753854f193d32fe753899b184233946c38cbf16ae164c69a4cbf997e26f469c8fab150203ec4bd8f10997f164c69a4fbd998626f4753854f17e23ef46058bc3045e32fc67881b51f5e34d258bcb570b2634d24f0c9bd1f7a3c0c0da89e11d823e7458b8a81134638325abcd391e19367e753899b16723084672854f186a367c5668c9f18662d5c7618c611f9e27ca5abcea70a9e367c64f8acd13362ce47ee8b571d4e153c64f8c33159a266c6108ce5186a3a745328f331efe19b460c8f7b0566405c4f98cc718c127ce4e18fbd1e0627cc0da8c9d1f3a25cc5404c9d993a32c44f08ec11d7e03ec7f64fbd81de1e7475f4d9f9672367a61acb571d4e153c66f8c351f7a29026cfcb571d4e266c6108ce50a9e367c4b487f11526371c64f8c3292d32d5c7538c2119ca153c64f8c3312d23ccc6e38dd915262e840ab80f319423ec460f84b30e7a11a477189a50311367e5ab8ea71336153c6cf87f110d606dc64f8c1f18662a4c4b4897118063d6c5404d9f96ae3a9c2a78c9f16fa30cc7994fdd96ae3a9c6108ce5186625a47998dc715263dfc3368c191ef60acc80b8fdd1942367c4ba89e302ae3f426cfcc610b3a01846df4dd992ea37646cf8a809b8f25a411689751bb2367c5404e8b9d3a314c745866d1902371c7698c6a96fb299474e8b6d169a3dfc3368335190233143358b7d1c461cf45b28c0896fb3dec5be8aad1b2e32445b98e249e673a9c6108ce50a9e25a46058f331a4a2a0259cca07140a2ce45d78b291672266c4ec8a05140e3cbc33684671c392ca65948b610cda119c70e4b298afa29944cd9015159a314c6718a07140a3a9c6c38b29159a314c69f857d14ca2ebc5038a05194a19b419a8c1918da387415983d7091a373473d8a9f152604047ec4b299d3a26f44bc8b291e2232944d682a10e8a19b419a8c6d1c3a30c41eb848d1b9a39ec1f380a1153e) (ReplayFast.packedGroup 4 0x2e1c6fa49bd937a266c5958b8d1d812aae3ba8aab0cda30641598e73198e370c54a8e22956726f44cd8b2b171a3b025b3c9bd13362cac5c68ec094db4054536837116cd29b65368ab313362cd44048a0e94db05d45368c35160e0d146a74b0790f234d2536ca6d13362c1c7fe8c81175e3d5a5b3c17516ce29b48088ffb1e123a7443c8a8c9987366c661501194da266c59a8b0719023d5c8088ca5175e2a4c32f8fe31db226d46f38aff1e5a2b82646c85f19192bee57d8b2d079635e24cdc99b1672281c7b38ea7184233945dc8bf89ecf3d9c753899b140e30846728b391772361c61a89791d4e153c64f8c3313863f3c7608b131d7e3e746ec8a811f7e006c6ff4bf99d4e153c64f8c3317f2164c69a4dff81f637fa7b3cea71336281c6108ce516722ee42a789bd1ece302c7538c2119ca2db45148bb9137a3a9c2a78c9f18663f3c7ce8ebf150221944b98da8945328a461a4c0b993e30cc6058b63145230d47e78f9d1d823afc54080fb01de25cc7df8f0313fe3fb2514ce9d14522ee47b389bd14ca2d34753854f193e302c619822f17f234d4678866d066a33146188b8d1d7e2e4c6268e1b15ba2b047128b731576404a503ca07140a2ce45dc899b1d4e153c79a90151ece302c4fc866d08ce387279acbb91e6a2b346718baf1d86)) (q (ReplayFast.packedGroup 3 0x217c2048dbf056630646078611170e2a4a4dec9bd14d92cae4cd8a6d16562d9c5dc80e7198631846298ec315e52d9e5b38a6c95f7266c5368b2b15f62acc5dc8cc318a63b0c5798c35172a29c45558b6b1f8e34d25caca6d13362cac57d8ab31772330c6298ec315e62e54753854f1d3a327c7ee4af394e2102457984090f2e28145388b3513a6331c5558ff10a42075c6468c0f1e9e2a4c5ad8a170e96197c62a8d371caa38946a18bb50bae35d45d489f095e73a745798a9311ee3a3c5fa8dbe95f729b44cd8ab301ce330c6304ab3956629b25c3cea70a9e327c6198b8713363c3457d4cc3804a05946614b879a6a) (ReplayFast.packedGroup 2 0x1d4e0fec4cd4ea79d4e236c4cd4ea79d4e153c4cb8c9f1865265e4cb90151d4e153c7cb899f1c523c4c8158cde933f40544cb8fc7133d405680a86e71335265e4cb899b933629b44de8cc318a6039c6308ec315f61c0c5dc8b2b14de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040200000000040082060000000000040461000000040400800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040200000000040082060000000000040461000000040400800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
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
  exact peel_all [5,8,34,47,58,66,96,101,102,106,114,161,162,169,175,186,225,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b29,b33,b48,b50,b51,b53,b57,b80,b81,b84,b87,b93,b112,b117,b121]) rfl
