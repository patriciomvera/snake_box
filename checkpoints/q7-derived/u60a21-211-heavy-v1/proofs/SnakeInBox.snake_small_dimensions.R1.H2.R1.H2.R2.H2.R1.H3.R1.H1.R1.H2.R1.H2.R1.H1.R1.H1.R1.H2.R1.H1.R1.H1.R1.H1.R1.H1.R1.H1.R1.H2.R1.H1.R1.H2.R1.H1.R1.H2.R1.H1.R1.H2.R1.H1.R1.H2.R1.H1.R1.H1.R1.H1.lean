import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 35736342749209)) (leaf 4587977)) (.fork (leaf 4292909) (leaf 55777923))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 57629541)) (leaf 70926889394241)) (.fork (leaf 96218744217647) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 105015105904783)) (leaf 58384685)) (.fork (leaf 117111747322053) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 4538779) (leaf 4456849)) (leaf 62128917192781)) (.fork (leaf 635) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4211019)) (leaf 53331750412361)) (.fork (leaf 96214716899367) (leaf 56498907))) (.fork (.fork (.fork (leaf 57285435) (leaf 4260113)) (leaf 792339655980340863884071403552)) (.fork (leaf 140204713140347) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4440501)) (leaf 53332287299617)) (.fork (leaf 31339638497305) (leaf 24740957921293))) (.fork (.fork (leaf 44964896879) (leaf 18144022437911)) (.fork (leaf 4538839) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4489645)) (leaf 55253571)) (.fork (leaf 469013799703) (leaf 114909770817679))) (.fork (.fork (.fork (leaf 54696447) (leaf 58384705)) (leaf 53332690051153)) (.fork (leaf 4210975) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4563499)) (leaf 673482905652376172523805573128)) (.fork (leaf 56187573) (leaf 62129856700463))) (.fork (.fork (leaf 49796268086) (leaf 472369652513)) (.fork (leaf 72019286728707) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 42334217674757)) (leaf 4530727)) (.fork (leaf 1134023806189555049689116655690) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4374809) (leaf 53975463)) (leaf 35736342700049)) (.fork (leaf 4432411) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 69823216607263)) (leaf 55056939)) (.fork (leaf 4588027) (leaf 125906229502117))) (.fork (.fork (leaf 107211712913411) (leaf 4456919)) (.fork (leaf 54494462076) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 136904835670185)) (leaf 58384717)) (.fork (leaf 4571573) (leaf 4555265))) (.fork (.fork (.fork (leaf 470893077275) (leaf 464584073995)) (leaf 4456865)) (.fork (leaf 53959077) (leaf 141300197744801)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4571575)) (leaf 4210999)) (.fork (leaf 911196409186092210184164016208) (leaf 70925010083873))) (.fork (.fork (leaf 58384741) (leaf 55827081)) (.fork (leaf 1129071441495703231432567619656) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 141303956299993)) (leaf 62129454227497)) (.fork (leaf 4587981) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4587983) (leaf 1262776220732490710621275799678)) (leaf 4268551)) (.fork (leaf 593) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 62125695688749)) (leaf 4596271)) (.fork (leaf 120406926319643) (leaf 4587991))) (.fork (.fork (leaf 135805190037703) (leaf 4473223)) (.fork (leaf 135805189939383) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 66524279136309)) (leaf 4309253)) (.fork (leaf 70927023349823) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4292941)) (leaf 136903762026697)) (.fork (leaf 55073325) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 1049843277800703140339202981928)) (leaf 58383297)) (.fork (leaf 96214716899371) (leaf 4243757))) (.fork (.fork (leaf 4407791) (leaf 57731139264581)) (.fork (leaf 139103053652125) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4292891)) (leaf 4292939)) (.fork (leaf 1247920940039705221736103870584) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4292895)) (leaf 4243739)) (.fork (leaf 141302345244833) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 4260167)) (leaf 452368769771)) (.fork (leaf 4506031) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 475322802985)) (.fork (leaf 4506061) (leaf 688339999733990172990103502854))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 131403384938543)) (leaf 114909770817677)) (.fork (leaf 51407077454) (leaf 53746059))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4465183)) (leaf 671)) (.fork (leaf 458543538941) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4342041)) (leaf 51944013910)) (.fork (leaf 53332689936415) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4473257)) (leaf 141304358985919)) (.fork (leaf 4342093) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 46574649350)) (leaf 4587989)) (.fork (leaf 647) (leaf 54483429))) (.fork (.fork (.fork (leaf 56367819) (leaf 127005338427527)) (leaf 141303956300009)) (.fork (leaf 55530505150469) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 130306155323589)) (leaf 53332689952847)) (.fork (leaf 4522497) (leaf 4334095))) (.fork (.fork (leaf 4440533) (leaf 4424117)) (.fork (leaf 96217938911367) (leaf 926053502751125314043747418166))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 66528037642341)) (leaf 52822711)) (.fork (leaf 812149115309177476872504115208) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 4489723) (leaf 135805726941411)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4424129) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 64328745918563)) (leaf 114912858317001)) (.fork (leaf 136905775308983) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 134702591025205) (leaf 99513654550581)) (.fork (leaf 55401045) (leaf 4260151))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 822053844696854088489839919116)) (leaf 99509896388659)) (.fork (leaf 64328477483107) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4243805)) (leaf 1064700371882249584611865968782)) (.fork (leaf 458812007165) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 58039191)) (leaf 95115071070253)) (.fork (leaf 95117218521101) (leaf 54628696190))) (.fork (.fork (leaf 130307497500845) (leaf 4342113)) (.fork (leaf 645) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1143928535577249675704961974350)) (leaf 4440531)) (.fork (leaf 53330676293661) (leaf 56711925))) (.fork (.fork (.fork (leaf 4243787) (leaf 125909316690019)) (leaf 4473301)) (.fork (leaf 583) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 827006209981051255601953849414)) (leaf 469282267927)) (.fork (leaf 66526426865689) (leaf 470624609051))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 85221614641283)) (.fork (leaf 4309265) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4292989)) (leaf 35737953542169)) (.fork (leaf 99509896388629) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 476933612333) (leaf 458677773053)) (leaf 24740957888517)) (.fork (leaf 1223161534459014884902752075886) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 812149115899509319876720754696)) (leaf 56892171)) (.fork (leaf 4358441) (leaf 113810124955783))) (.fork (.fork (leaf 31339772813353) (leaf 88521357615255)) (.fork (leaf 4325759) (leaf 88521223397525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 67626072694811)) (leaf 45501833335)) (.fork (leaf 44535388905489) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 42145980485) (leaf 1129071441495734758279226654792)) (leaf 139104127393965)) (.fork (leaf 58384761) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 68727732084829)) (leaf 70927023743073)) (.fork (leaf 66527500738601) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 70926889525313) (leaf 1247920940039705221737177612408)) (.fork (leaf 822053845287203943693542785036) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 445120127705)) (leaf 46843117578)) (.fork (leaf 140204578660475) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 4571523) (leaf 4489665)) (leaf 5218911)) (.fork (leaf 4424149) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 4456841)) (leaf 911196409186092209084383756336)) (.fork (leaf 62127843385361) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 136905775554777) (leaf 57731139051561)) (.fork (leaf 4407731) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 57072417)) (leaf 464718308107)) (.fork (leaf 4276503) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4588033)) (leaf 56138415)) (.fork (leaf 70927023611969) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 96211495673871)) (leaf 1158785629363639204299945443412)) (.fork (leaf 134706081079523) (leaf 4424081))) (.fork (.fork (.fork (leaf 48453926946) (leaf 841863304062557166928214392852)) (leaf 476799378221)) (.fork (leaf 437603017411) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 87421577420827)) (leaf 58006419)) (.fork (leaf 4276505) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 732911281978543932467369508872)) (leaf 732911280207620468745741565960)) (.fork (leaf 4555201) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 121510330736797)) (leaf 111610833232003)) (.fork (leaf 439213826761) (leaf 53188935))) (.fork (.fork (leaf 4424097) (leaf 130307497681093)) (.fork (leaf 139100905971885) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4522453)) (leaf 40669405231)) (.fork (leaf 4210971) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4358521) (leaf 1158785629363652716749034913876)) (leaf 970605442699177659059233914888)) (.fork (leaf 88521223397517) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4522395)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 45636067449) (leaf 463107498759))) (.fork (.fork (leaf 4506083) (leaf 68725718491165)) (.fork (leaf 4210967) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 767577834835439091427274276902)) (leaf 53332555767885)) (.fork (leaf 464852542219) (leaf 44025258081))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 1030033818471898054197563752480)) (leaf 822053845287149898848545570828)) (.fork (leaf 70926889525345) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 53331750412305)) (leaf 1049843277800734667185996464168)) (.fork (leaf 70927023825015) (leaf 96210421866511))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 62129722466349)) (.fork (leaf 457066963705) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 35738356146207)) (leaf 4227413)) (.fork (leaf 92918464454791) (leaf 4440451))) (.fork (.fork (.fork (leaf 4292893) (leaf 47380054034)) (leaf 74225826193411)) (.fork (leaf 1030033819615609698666218127392) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 85221748859011)) (leaf 53330676293649)) (.fork (leaf 4374789) (leaf 64328208916533))) (.fork (.fork (leaf 4571561) (leaf 53332555735073)) (.fork (leaf 86322065793051) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4440571)) (leaf 1084509830362490931464203714614)) (.fork (leaf 57662313) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 85218258296859)) (leaf 4522389)) (.fork (leaf 4342047) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 86322064891931)) (leaf 131407143362735)) (.fork (leaf 29138736029701) (leaf 56335047))) (.fork (.fork (leaf 53332690051161) (leaf 18143888220177)) (.fork (leaf 58186665) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 438945358537)) (leaf 70926620958785)) (.fork (leaf 444985893593) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 55450203) (leaf 99517815234611)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4497955) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 72018481422339)) (leaf 105015105904687)) (.fork (leaf 693292364427837485998026178580) (leaf 4227453))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 55024167)) (.fork (leaf 35736342732817) (leaf 53331750363153))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 461630923525)) (leaf 120407194820635)) (.fork (leaf 58384725) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 56924943)) (leaf 56351433)) (.fork (leaf 1059748007188411278803332268172) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 643)) (leaf 123709890928845)) (.fork (leaf 105015642808479) (leaf 29140078338053))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4235779)) (.fork (leaf 123705863938193) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 70926621089889)) (leaf 48934106603603)) (.fork (leaf 453979579121) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4506057)) (leaf 53331750412365)) (.fork (leaf 655) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 457335431929)) (leaf 454248047345)) (.fork (leaf 53008689) (leaf 4456873))) (.fork (.fork (leaf 4424185) (leaf 4325657)) (.fork (leaf 4243763) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 123709085556937)) (leaf 693292364427837485998026178568)) (.fork (leaf 53795217) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 11545744547843)) (leaf 4407803)) (.fork (leaf 4506001) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 88521357615247)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4374813) (leaf 57252663))) (.fork (.fork (leaf 53017886822) (leaf 5021748)) (.fork (leaf 4407759) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 118209782145159)) (leaf 911196408632676376074215096368)) (.fork (leaf 673482905652448238364382035976) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 437468783299)) (leaf 67626341195803)) (.fork (leaf 46734143692805) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4325715)) (leaf 62128917192777)) (.fork (leaf 4235779) (leaf 58384657))) (.fork (.fork (leaf 138003407790235) (leaf 52228882915351)) (.fork (leaf 4522421) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 62126769446957)) (leaf 955748349207967563039883952259)) (.fork (leaf 127008828317795) (leaf 4260175))) (.fork (.fork (.fork (leaf 43756789853) (leaf 138003542139035)) (leaf 35737416605713)) (.fork (leaf 665) (leaf 4456935)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 693292363247137775041065943048)) (leaf 4555235)) (.fork (leaf 437334549187) (leaf 4473271))) (.fork (.fork (leaf 56548065) (leaf 96217938927759)) (.fork (leaf 53778831) (leaf 119311441764563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 140204444672215)) (leaf 124808194449539)) (.fork (leaf 822053845287203943693542834188) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4227393) (leaf 137997098901595)) (leaf 455590388467)) (.fork (leaf 4522457) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 861672762837914890463374573596)) (leaf 4342043)) (.fork (leaf 4407767) (leaf 51129237069837))) (.fork (.fork (leaf 4571585) (leaf 827006209390692394298373619726)) (.fork (leaf 54532587) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 114912724066501)) (leaf 439079592649)) (.fork (leaf 4530727) (leaf 4407751))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 657)) (leaf 110510650499207)) (.fork (leaf 105015105871919) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4366867)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58384693) (leaf 4456911))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 141304358969537)) (.fork (leaf 127008023044231) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 107212249784323)) (leaf 443509318355)) (.fork (leaf 58203051) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 87421711769627)) (leaf 463241732871)) (.fork (leaf 4555177) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 125908377215173)) (leaf 55958169)) (.fork (leaf 1005271995260933923337441165334) (leaf 4440469))) (.fork (.fork (leaf 136901614280873) (leaf 4325717)) (.fork (leaf 66526426767385) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 127005338443943)) (leaf 4276521)) (.fork (leaf 4522451) (leaf 4456897))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 55531042086981)) (leaf 54335955)) (.fork (leaf 100615985488007) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 4440525)) (leaf 96218475782191)) (.fork (leaf 100617059360903) (leaf 123708011454621))) (.fork (.fork (leaf 130303739125805) (leaf 4506087)) (.fork (leaf 99509627953173) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 911196409186092210183895384112)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4243837) (leaf 43085619283))) (.fork (.fork (.fork (leaf 455724622579) (leaf 53332555702301)) (leaf 85218258313243)) (.fork (leaf 53332287348809) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 53332287348821)) (leaf 4522491)) (.fork (leaf 50601672770) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 140204577906811)) (leaf 96218610196615)) (.fork (leaf 35737953558581) (leaf 4489729))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 1218209169838954549289179250796)) (leaf 136905775440087)) (.fork (leaf 4391295) (leaf 4227345))) (.fork (.fork (.fork (leaf 4407727) (leaf 54499815)) (leaf 54680061)) (.fork (leaf 4243835) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 5021876)) (leaf 653)) (.fork (leaf 128106594902153) (leaf 41743278143))) (.fork (.fork (leaf 44535523156041) (leaf 125907840344261)) (.fork (leaf 68726792233005) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1257824460501553204927940493436)) (leaf 53332690001951)) (.fork (leaf 62125695672361) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4260137) (leaf 141304224768237)) (leaf 31339772813337)) (.fork (leaf 59928820162629) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4407755)) (leaf 140200686117039)) (.fork (leaf 4325729) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 55531042021381) (leaf 4522419)) (.fork (leaf 940910596906454227163330347068) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 625)) (leaf 123705863954577)) (.fork (leaf 4440475) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 926053502972490749277473914966)) (leaf 4391281)) (.fork (leaf 1163737994057491022556762914902) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 443777786579)) (leaf 4456953)) (.fork (leaf 1158785629363652716749034520660) (leaf 141304358985967))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 698225385127853240133640929290)) (.fork (leaf 4407703) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 56154801)) (leaf 98)) (.fork (leaf 623) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 29139004465157)) (leaf 473980461859)) (.fork (leaf 4211023) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 649)) (leaf 110512261111943)) (.fork (leaf 57105189) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 122) (leaf 4555191)) (.fork (leaf 69826572574767) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 58384671)) (leaf 4407783)) (.fork (leaf 136905641205941) (leaf 478410187567))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 70926889590881)) (leaf 4325655)) (.fork (leaf 138003407855771) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4473303)) (leaf 52231030431771)) (.fork (leaf 464449839883) (leaf 120406925860891))) (.fork (.fork (leaf 55614063) (leaf 53002939)) (.fork (leaf 99517413531813) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 970595771292620742025836265480)) (leaf 105015105675311)) (.fork (leaf 113811198697607) (leaf 53401953))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4571567)) (leaf 4227357)) (.fork (leaf 935920755438411884356153589818) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 58384737)) (leaf 4399639)) (.fork (leaf 4211071) (leaf 121510599237781))) (.fork (.fork (leaf 57056031) (leaf 48185458718)) (.fork (leaf 4571527) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53332287299657)) (leaf 4440557)) (.fork (leaf 1049843277800734667185862017064) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 53926305) (leaf 112705378295877)) (leaf 812149115899509319876720771140)) (.fork (leaf 473846227747) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 4555239)) (leaf 599)) (.fork (leaf 76425118900227) (leaf 440556167885))) (.fork (.fork (leaf 54663675) (leaf 4522493)) (.fork (leaf 827006209981051255601953816590) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1163730740281207899548793618518)) (leaf 54876693)) (.fork (leaf 47834058006599) (leaf 4424141))) (.fork (.fork (.fork (leaf 53598585) (leaf 18144022454287)) (leaf 1143928535577245169356555534414)) (.fork (leaf 136901614297269) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 136904835915945)) (leaf 131407277777123)) (.fork (leaf 4456839) (leaf 4522489))) (.fork (.fork (.fork (leaf 450892194535) (leaf 58384767)) (leaf 70927023808625)) (.fork (leaf 1267728283084202655529647472768) (leaf 4489709))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4227369)) (leaf 69827243532351)) (.fork (leaf 4571529) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 7129)) (leaf 58384669)) (.fork (leaf 4473315) (leaf 119311039013063)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4260209)) (leaf 134705544077493)) (.fork (leaf 4432411) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 4587973) (leaf 69825498701855)) (.fork (leaf 54303183) (leaf 1030033819615609698665949691936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(limitC h true)⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 53286355050)) (leaf 35736342749201)) (.fork (leaf 461496689413) (leaf 4440517))) (.fork (.fork (.fork (leaf 4374829) (leaf 633)) (leaf 470758843163)) (.fork (leaf 48856629288) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 55040553)) (leaf 931005867666333555936184696888)) (.fork (leaf 58022805) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 40132468775) (leaf 4538755)) (.fork (leaf 24740152582149) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 469148033815)) (leaf 136904298930377)) (.fork (leaf 48051224604) (leaf 442032743119))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4227381)) (leaf 141304224751809)) (.fork (leaf 871577492225609516479488393248) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4268551)) (leaf 4596271)) (.fork (leaf 631) (leaf 55810695))) (.fork (.fork (leaf 120407060602907) (leaf 681)) (.fork (leaf 4505993) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 62127843434573)) (leaf 70926889607285)) (.fork (leaf 4358513) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 54843921)) (leaf 135805190037671)) (.fork (leaf 101716972740661) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4571571)) (leaf 123709622509769)) (.fork (leaf 35737416622125) (leaf 4276531))) (.fork (.fork (leaf 4292987) (leaf 440690401997)) (.fork (leaf 792339658304644129070137081888) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4342039)) (leaf 114912455172233)) (.fork (leaf 1168683104938148213610415063128) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 871577492225609516479219892256)) (leaf 41877512257)) (.fork (leaf 37934560485379) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 106115557138605)) (leaf 30238650343447)) (.fork (leaf 123709085556881) (leaf 54319569))) (.fork (.fork (leaf 53565813) (leaf 66526963769417)) (.fork (leaf 4227353) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 1267728283084220674327277469824)) (leaf 69823350956063)) (.fork (leaf 100617059377319) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4309321)) (leaf 87421577486363)) (.fork (leaf 130) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 48934106112023)) (leaf 85214231765019)) (.fork (leaf 53823291506) (leaf 51272843340))) (.fork (.fork (leaf 57729796874309) (leaf 172)) (.fork (leaf 122606352326811) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 53331750395921)) (leaf 4260161)) (.fork (leaf 95115071037453) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 4440523) (leaf 4276581)) (leaf 113811198828687)) (.fork (leaf 69827243729007) (leaf 140202699579599)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 53762445)) (leaf 4227333)) (.fork (leaf 4473335) (leaf 139104933028021))) (.fork (.fork (leaf 58384665) (leaf 4211015)) (.fork (leaf 68725718556749) (leaf 53332690001999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4243717)) (leaf 46732801122309)) (.fork (leaf 1119166711812874212685653246020) (leaf 4424073))) (.fork (.fork (.fork (leaf 42817151055) (leaf 99509896421429)) (leaf 871577492225609516479488393296)) (.fork (leaf 85214097530891) (leaf 1168690358751333830316596068440)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 70927023808609)) (leaf 4358525)) (.fork (leaf 1079557465668652625655670014100) (leaf 451160662759))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4555257)) (leaf 96218744414255)) (.fork (leaf 68727329169461) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 14844950634499)) (leaf 4440573)) (.fork (leaf 457201197817) (leaf 133))) (.fork (.fork (.fork (leaf 4325659) (leaf 931005867666333557036501762104)) (leaf 4301323)) (.fork (leaf 4358501) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 35736342732825)) (leaf 53942691)) (.fork (leaf 53332555767837) (leaf 53328528777233))) (.fork (.fork (leaf 96210421899303) (leaf 452771472107)) (.fork (leaf 5014110) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 127007486189767)) (leaf 965653078595662189055595044870)) (.fork (leaf 128107132035269) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 58384681) (leaf 70927023824991)) (leaf 53582199)) (.fork (leaf 56908557) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 56875785)) (leaf 445254361817)) (.fork (leaf 443643552467) (leaf 4342033))) (.fork (.fork (leaf 4538769) (leaf 38655893521)) (.fork (leaf 1119166712108040132263515553860) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 53328528744465)) (leaf 4456961)) (.fork (leaf 99515801968661) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4571543) (leaf 473711993635)) (leaf 57269049)) (.fork (leaf 85214231748619) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 140204310323383)) (leaf 250)) (.fork (leaf 52212482138) (leaf 4260121))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 460288582399)) (.fork (leaf 4456887) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 443375084243)) (leaf 95111849811981)) (.fork (leaf 53205321) (leaf 4473289))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4374849)) (leaf 4440493)) (.fork (leaf 99517816021045) (leaf 114909770817673)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 30239724216359)) (leaf 822024830477183337389646970892)) (.fork (leaf 131403384741935) (leaf 4391245))) (.fork (.fork (leaf 95111044505613) (leaf 43488321625)) (.fork (leaf 56531679) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4358445)) (leaf 639)) (.fork (leaf 575) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 136904835899561)) (leaf 55433817)) (.fork (leaf 51132727140365) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 68726792429613)) (leaf 4571547)) (.fork (leaf 4325697) (leaf 5014111))) (.fork (.fork (leaf 42682916941) (leaf 4227441)) (.fork (leaf 141304358985975) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1138976170440675999679115264076)) (leaf 56171187)) (.fork (leaf 4489679) (leaf 4243789))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 51129505521691)) (leaf 44535523156043)) (.fork (leaf 4424105) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4342101)) (leaf 96214716899343)) (.fork (leaf 127007083520135) (leaf 4260119))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4276563)) (.fork (leaf 4309361) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 673482905652448238364382052364)) (leaf 45631544647683)) (.fork (leaf 44) (leaf 4587979))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 47832447000599)) (leaf 673482905652448238364382052360)) (.fork (leaf 139105067245805) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 66524279119897)) (leaf 18144022437905)) (.fork (leaf 931005867408065628105368862776) (leaf 66528440148023))) (.fork (.fork (leaf 4276601) (leaf 693292364427729395758477246472)) (.fork (leaf 57645927) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 57730333745221)) (leaf 1247920940039705215139034103928)) (.fork (leaf 42334217707533) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 120406926254107)) (leaf 140204444672231)) (.fork (leaf 112711552868493) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 44535522664463)) (leaf 629)) (.fork (leaf 53330676293663) (leaf 58384765))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 136904835915977)) (.fork (leaf 80823433846787) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 70926084087889)) (leaf 127008023060679)) (.fork (leaf 55528894341157) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 54352341) (leaf 53332287348761)) (leaf 4309293)) (.fork (leaf 101716973494325) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 53332287234073)) (leaf 99513654485013)) (.fork (leaf 4456905) (leaf 26941055115281))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 139103053717709)) (.fork (leaf 53331750395977) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 55630449)) (leaf 57088803)) (.fork (leaf 106115691372719) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4325757) (leaf 66528305913909)) (leaf 4358451)) (.fork (leaf 123709085196433) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 1247920940039705221737177874552)) (leaf 4407799)) (.fork (leaf 4489725) (leaf 95119232573485))) (.fork (.fork (leaf 112706183635021) (leaf 114912858317003)) (.fork (leaf 615) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 136903762043093)) (leaf 4325661)) (.fork (leaf 137997233119323) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 4407775) (leaf 109410601984131)) (leaf 119311441764553)) (.fork (leaf 35738356211759) (leaf 1005271996146404661023355322390)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 118211393151111)) (leaf 4571537)) (.fork (leaf 68727597867061) (leaf 43354087511))) (.fork (.fork (leaf 4374801) (leaf 62128917192783)) (.fork (leaf 29140078370853) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4489633)) (leaf 98416693764227)) (.fork (leaf 105014032031895) (leaf 4358465))) (.fork (.fork (.fork (leaf 4563499) (leaf 836910939368709853920291733522)) (leaf 1084509830362490931463398277174)) (.fork (leaf 83022322917507) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 577)) (leaf 461765157637)) (.fork (leaf 68727060930605) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4391269) (leaf 136905641074869)) (.fork (leaf 114912858284177) (leaf 96211495690287))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 454113813233)) (leaf 1138976170883411369896697167948)) (.fork (leaf 34636696870935) (leaf 55990941))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 33538661785629)) (leaf 435857973953)) (.fork (leaf 48934106505241) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 46173003905)) (leaf 42336097181701)) (.fork (leaf 130303739076653) (leaf 62127843418185))) (.fork (.fork (leaf 67626206978075) (leaf 26941189365777)) (.fork (leaf 62129453998121) (leaf 55531042054213))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4243741)) (leaf 1143928535060736335292688089166)) (.fork (leaf 141304358985951) (leaf 4276553))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 56515293)) (leaf 125909315919971)) (.fork (leaf 841863304062539150880236142612) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 117110136348821)) (leaf 101717107974313)) (.fork (leaf 641) (leaf 55417431))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 742796666782183246296282071052)) (.fork (leaf 35737416605737) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 58219437)) (leaf 114912724066449)) (.fork (leaf 70926889607261) (leaf 4243813))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4407779)) (leaf 4506063)) (.fork (leaf 455456154355) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 69827109511223)) (leaf 53332287332425)) (.fork (leaf 58399683) (leaf 472235418401))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 1005262323854377006304043515926)) (.fork (leaf 4497955) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc45794b7d95e206a45794b7b95e20d3c5794b7995e219c45794b7795e20c5c5794b7595e21b842dd4b7395e20f4c2dd4b718c8e01aa5b7c8bf15e12db6323883296d7191c2924b698c8e11b419d4b678d2a2bca5b2c38715e52d8e0208af296c324bc5794b5f8c6a2bca5aec2ef15e52d6e579802f04ed27e64fc8af296b32bcc333827696af23dc5794b558c0a2bca5a9c2c115e52d463bc8af2969f11645794b4d82122bca5a5c83115e52d262918af2968f07645794b4587062bca5a1caf10ce62bca5a0caf106362bca59fc7cf15e52cf657984cf15e12cee57985a915e12ce6579825915e12cde579870515e12cd657883fd15e52cce57980b915e12cc6579890715e12cbe579861315e12cb6579846915e12cae579893515e12ca6579824f04ed2c9e57986f504ed27564ea8af2964b2bcc1338af09647101c5794b2181822bca58fc91315e52c7630d8af296370b545794b198f1e2bca58bc64703692c4e3b8828295d32ba428982ba95eb1d2457989f913ea2bd258ac82b0c321364585852b07ee2c545748aaf160a0b9c20282bb064e144c217825502222c4a58ac2ab06e60aea589c49903992c2e4028aaf16152c4612486ef153a2a844054b0f84420732585c86b03992c16572894b143e287411e81590ca62baa586caff137a26ec4da8b0d137626d4582826b14ce29ac58585b2961b24545348a6f04d616cc33580ac96172bbc3358217161323ec583c52712592c1657f8311015a1bcc33585270b6624b4538821715dd2bde2b3852b07ee0dcc15d4aef931a263c424847900e610a24dccb0115fe26e426388fb0a4e1f1c0568aef125a085c0398af708f226bc535826a95ef182426388fb0a4e02b43e38af693732bfc58087c7098e02b44d989b9160709ac53385b29603182457fc1db15fb26444c78afd051a1b143d582ed042e24540398a4108f12bf6214898d109228ec51e8479122a174c17686c495f70aac1b983f695f316cc4d7826a95ef16cc5778a71125a11e410b807295eb086402b4af191862bc2579c5cd15e31b5c1e34aef95de26bc4db826b14d22452577c5b314ce29bc13589b112292bb61f08a1b0dd12bae1f08acb0dd12ba64748ae790fe2b964a582fe95c7056c2734ae18b12139a56fc23f09cd2b7637184e695b70f5c2734ad986ee139a56bc03909cd2b5649184e695a7188c2734ad183fe139a567c4e704f2064a566c4e70fd6064a565c4e70682064a564c5390b752b1e0f485ba958b146c3904ac383a21c82560c03b0e412afe4948720957b18b43904abb8f4a1c8255cc48b0e412ade2e28720956b0a143904ab38e561c82558c6830e412abe390826d08252ab6390891908252aae390879308252aa627381ad01992a9e273835301992a96273801901992a8e273896d01992a86390872706752a7e390841d06752a7639080d306752a6e39087f306752a6646d85ba952f0dd42dd4a958b7600dc13b4a938b760b7c13b4a918b761e6c13b4a8f8b7607f413b4a8d8b761abc13b4a8b843e0332544c3bb01992a1e03c80cc950b23340664a838bb20332540c01b019929fe33d80cc94fb0c940664a7b8fb2033253cc403019929de066890f0fd129d606682d10fd129ce06684750fd129c606688450fd129be066853b0fd129b606681eb0fd129ae06683950fd129a6066804f0fd1299e066893d0fd12996066872d0675298e066841f0675298606680d50675297e06687f90675297633485ba94b70c3c2dd4a598f8a16ea52bc33b098a033252ac33b02e20332529c33b112a0332528c33b0b320332527c7ff067529364b7833a949719d419d4a49863e0cea523c7d10675291619d883d0001290e19d81e10001290619d838f000128fe19d804b000128f619d863d000128ee19d82f3000128e62258192946f0dec0c94a35924e064a519c627032528c61728192945f01940c94a2d9172064a515c27f032528a63928192944f106c0c94a258326260c2734a2383261a242734a218666064a50fc19304de139a50ec193123a139a50dc1930f32139a50cc3c304ed285e0418276942b235c13b4a138bca09da508c29f04ed283e3a68276941b060c2094a0b9152104a504c5b10825281e1348412940b1c4c2094a03882614fc3904a018326044c3f449ff832620e43f449fd832614b43f449fb8326077c3f449f992be09da4fbc14504ed27d6436827693e715b413b49f1844609da4f7c6cf04ed27b61df827693d7234413b49e98bbe09da4f3c29b04ed27963a2827693c709dc03185ba93c316fc13b49df84ee09ec2dd49dd84ee105c2dd49db84ee13a42dd49d984ee065c2dd49d784ee031c2dd49d587de09da4e9c4d30fd127462d687e8939f097c3f449cd8e161fa24e5c90b0fd1272634e87e8938f24dc3f449c58fd21b4c06649c38fd2020406649c18fd2235406649bf8bc61fa24dec7e901d203324ddc7e90a0603324dcc7e906ce03324dbc7e9004603324dac7e912aa03324d9c7e9060e03324d8c7e90f7e03324d7c7e9097603324d6c7e908ee00024d5c7e9023600024d4c7e9108e00024d3c27705d216ea4d2c13704ed268e43082769343156413b499f841e09da4cec6c104ed266e1d5827693330d6c0004997803a00024cac94d0001264e00085150675264600083a10675263e00080610675263600088b50675) (ReplayFast.packedGroup 6 0x197c585843709b215d430c83969a0f10a44c6884897b72f6c682cafb17b9340e36483989a0314741064cff94062ea45938945024623ac403867f162e2cf43ee4cfd8e5e0a9c2708c39987215f267dcbb51272293429a4cf9902a338a581c31111f61bcc3358b0298ff0aec63f8b0a99ef28441b280de99eb2a7c54d8ac90b9e1df25efc55703a602843e088130daa24fc48882e7160b2c145ef82ba99e7074c2ab4b07947e306c0c24b0994ea29cc5368311161209ac4c886f3160e2452678c05b166e1eca576cacf159a2b9611e8ae517ae2bb2677cba1020a1ce43d84c3381ae30ca676cc2b0fe933ae230834c99d301543eb856899cf103c5be88ae99c72ebc5ac8ce299cb1d942e080fa99c720045a7854099c32e84318847f14b617b45da8cd917e2062266fc85f0e51337611e85f099b705943db88b099b32a6c54e81e499af0b2c4bf8ab099ab2e8c3b74cd3829e238a668cbaf15320dc426e4c45866a1f8a589c2e7189a07b40a482a1004e16444178b130dd62c546224afb95960f8457d82ba999f0e64666c6c905ad332e21e8bd50b65332601285c3127132560b28c94986b20ac2958c3507ed31462058c510655331e3758102998b0d840524c35959e30d450d8cc38dd20aec5eb8cc186e608f41554cbf96ca2612587cb0f036532ee2588cba997b11141ea8cbb8b0a1ee45764cb790562abc65b81b299732edc0f34cb78576259c0e68901196b1a641104cb38daa03aa658c2ad00122882657c80509b132b654d8a9d0d3d32ae64783f70a5620aa654cbbf067d329e5df8984994b259c0594ca389a20672650c48d0e51327e58584d8989715d46258282993b15d43a7820898b331644154c9b8fea1cbc2704c9981360f8457285f0992f15d421b865f048e01a405089590d761f044098875187e04cc28c828107fe02bc6464c0998120f3264ac2b70099324e28c8335015d324622286e90f720f52647c4b1047a0aac1b982ba98f32f6c2b3842f064e186420284d905ce201463c86cc991b117c54a810c985713c46154c29831630a2574cae90b412c0611a8b00989b31341324c2f985e1262645c2bb0ed60dcc37f4c899202259c15d4c7b98f624e2643c283190b147435f4c83866a1462640c461000528d65e48663146a06fa63fc37318b131f61c980de98f7100461188b098f32b341f082bb1056161434c844512ce240263bc7c107c931d624f874e98e702f4638c11f067931be5de8a6498db10942bc81d698d70cd430b4aeb888a0f542c287b915d531a65db86a298cf0cd44694bdb97b60aea632c6ff0ed5318e153866a98c304cc034849f048e10dc32f4c35986a0aea62fc49f086d310632f8c4098bb09744864c5b8d321b3262cc3f70a55302e60588aa98af2e3c4114c5586c20a72629c2a7024201642be4c518242016443c4c4f922224fa626c97505260504617cc2f15d2095261fc0a10f8230fc4094c4b820610dc624c65f0dd5311e1f68311054e30ee61d857c988b197c1cb8c438aea10da620c24700d12b9e1b98ae7013530fe2ba8875086e04cc32f8af3048e0a040344af3924a2bcc3124c3d8e321e5261dc0590fea048439784e1081530e6205812100b130de1b08142986b2b341f08afb90562b9457d852a94cb29945508aa7033130ce4558c318db603142a18942985f04444154c2d82860d841944c2b8b6a30a648d81f30c920f2c5804c2797aa10f436d89430a86031445580d70d7e074c28e85570e5e1384205812100b215f4153866b11f6149c4c88915125a085c6028282984b204c3e04c2389a20652610cb73031d307e1178c1d8fea068439787e0983726344248429137210f436d89430a86031445580d70fe9306651183a2982f200c4ed8290955b2dd455683290cfa0b2c48487850a2e2da45288a55152d30562728a4b04e5304e4cd8ba105f2272e0a589cb04592f8e5f1891498231b6c3fa894301ae150c45580c4981f28ec23c4c0d8a4e1bcc1354c0b81ae1fd25f7cbef1311300e19e8c03031130261b08336980f160c3f24c05947e290c5774c039142069a600c33513112ffe3af88fc97fb0d841e64bfb91420d125fcc8fd0ebe26025fbc4d109dd2fd61678bf38ebe07225f8c61717df0cd40094bed93122fae19a897897d329144c88914961326bc4d885b3122a19ac5844be791f6149a5f2caff098e10f40c24be3925a085a580c185102e05cc5804be187c20aec5728bdf85560dca5eecbd70dd12f6e11e82ab06e60fdc295882a97b311142c283e097af252c3294ae595ca0562573cae701252f563e38b0095ff02b457f4afd906a2bf25e9c08b11bd2f462f582a4979f1d4c21c4bcd8a1207025e5c36d00592f264ae8664978f0c343e14bc5898605b25e1c8930b2d2f0612486ee977f0fa40544bbd91ea180a5ddc2bf0eed2ee622b8106976f0e0401f4bb5925618ba5d9c2eb0f4d2ec62478138975f218c2ad4bad84261b0a5d5c3af00dd2ea606d87fc974f13cc0d54ba586a200525d1c3190f992e8644f85a6973f095c3814af189962bc25cec17515e12e6e2cf8af09733094c5784b978df62bc25cac647040d2e4e32386b89723191c1d34b8f95e20f142dd4b8d95e2021c2dd4a9995322bc25c5c1bd15e12e260148af0970f19845784b8586162bc25c1c4bf15e12e060b48af096ff0a1c5784af395e2)) (q (ReplayFast.packedGroup 6 0x16ac5b44dc58366229a6e1c7c10141370621083309b7f0fb40854b0192862c0267fcd1919fd35065d48d4099932ed46644b6197a22d824e5cba1139532fe5df8cbe9b7b2efc0024dbb97861c1a5dccbb9087d36e65dc87589b6f2ee440c4db59786096a6d9cba50cdd36c64f188429b5f2e843d84dad974a13326d5cba5006936a65d5851e9b4f2f442554da5977e12126d1cbd10e3936865df87a09b3f2efc0964d9d977e0b8a6cdcbc1101536665e083629b2f2f040724d95978206da6c9cbb5072136465da89389b1f2ed40f24d8d976a01326c5cbb50a69264e4c984269b132f444a34d8797a216e26c2cbd10191360e5d289649b032e943e54d7f974a0c526becbc912b535ee5e481be9af32f242834d7797920daa6bacbd105ed35ce5e8864c9ae32ed446c4d6f976a08a26b6cbb907e535ae5e9838a9ad32f4c0234d6797a620ea6b2cbc90cc5358e5e4802a9ac32e841164d5f976a15ca6aeca030fb9356e5d088769ab3270c3e94d57974212826aacba10aed354e5d0814a9aa328943b14d4f977216726a6cbb91131352e5dc86f89a932ed434f4d47974206226a2ca2512a134ee5ac8d3a9a872a945e386f097ab2ebc5ea4d1f93f2347a67ecba919f932b65da8cac99b32ed466c4af5975e2bd2579cbbf15e5339e5e88ce696e3297c5b84b17964e2c5a60ccb5b183133c65e88cf0982727dc6094d4193aa2d4c4a24d3f826621d44094d3d88c215fa69dcbaf00ae08c42a04b039a5a149c58182a70309314e5d5877496132eac22a4c8598661afc3fa81d30a3a155c642872f042e1384584840b18a60612603cb73175208546034beb97d61f8a69cc3350dd934de1b482469a6320544f38ce29a6b1cd46464d0b8912204c35286d498fb037407180fa981f2da41b087849a0f174c146898f181e341a669c7190f2a0e746694d2f804e34261508aed82922bde0f68c4d989a02fc1938af705562bb42178d090acd30ae61587f499170c9c2024c338fea30cc5f24bd78c8233e60428be98a0a2c4e25e8ced8c022b9657283a919d92c2e09a8c27984e2c2c6938b129a13349c1734c27986a2c2a572c03d0d7e0dfc5724c1b98361afc28e8a45050526e60c28a3d1371306e0c28a3d18352b965838282990b30141414c47988e32145724c4794860a0a63fc185147626e6683843d13712b960c28a3b183532ee4f28ba913aa225c5a38544996f2f441384d2d980a085c522892d13222452587cb0f0dfa2c3c58386bf007a180425e8505010a19045368d2d05ce0b4c4538cb7088a32ec490882b15ca0aac63f84d9122224fc36a88130f8202840e9855714ce301410b8a450fea06146238c27021616cc6848be9125a1174583885f19f21ca2699ca3f1a0e26e421e818496c32d8414c84aa99f30fd438a861d13e633e2587ca7f161d32ee65d83d4961f2c1c35f803d0c0212f428280850c8229b469682e705a620ac57282ab114e32dc2228aaf161e1a646998bd70972322a5ebc6e917ae16141f08365191534ce58386bf007a180425e8505010a19045368d2d05ce0b4c4158ae5055631fc26c8911127e1b5440987c101420c2411588a7196e11145578b0f0d322b442a682cb06f2182c54f8a9b1a662c1c35f803d0c0212f428280850c8229b469682e705a620ac57282ab18fe1364488893f0daa204c184822b114e32dc2f8844507aa2abc587869915a2153416583790c162a7c54d8d2f0d76323452e8bbb03ba278c63e858507c2286c3c08d0b0dd234d44f587b901361f9c68e4d339a661ba450d8d3107c21aec646858514ba2eec0ee89e318f934ce5eb8d330b0a0f845088c8a98fb12c45eb87e70dd20aec1b986ff18f934d65508a9b02662dbc5cd848498fb1dac4f58c7c9a670f545508a9b17ae1ee42c2868f07c22d6c60c8b4316ca04cc5b784849a6332dc222882b155e2c3c34c8a67148a286c1f082bb0fea16141b984b10dfe22cc3b58581030a309c2d985cb174a00aa697cb070d7e00f430084bd0a0a02143208a6d1a5a0b9c169882b15ca0aac63f84d9122224fc36a88130f82028411588a7196e1114568854d05960de45338aa11536291430787ad08ca0f84099858515e612c45eb8bc311661ba43fa8185184e16cc2e58ba512b534b65338a1d07c22c1c35f803d0c0212f428280850c82287c3fa86e91a5a2f5c4538585088a32da696ca6d14d21e34169893f05ce1b544dd8185102616cc3e080a1184d34ae5dc850a95ef10bc57b882a9a53171c1984d27943e28745ed4d259756219257fcaff04d5348e5298a550ad134665018b27166e34625eacb5901de279c0f84af9830a10f426388fb15fa1c525f2c18514e629b421e8be517aa2be2690c393085933364f38b590f7a0e4c39d81f1199a0eda614c0d7185129965de87ed14c9347e4e081e29a3b284432d882909f1346e496855e9a331f7459a819f162e12cc14a4d1791d61ac44f04d158a8e11f2689c47d0a8e1e42688c78d127d343e36a881299fb27540fa4ae795ce0aea612c0a10daa3092586c619072e15d421b865f0dd62b3c4c98283020606142ab8c1b0d7e147405087c110261b5449f891105ce2c3467e87f49a1b113459a85f69a170aec50d86e917ae08f415583730dfe1daa684c13b13220e1448a4b0b8ace10bc19380bf03da052415080270b2220bc3b886eb0506) (ReplayFast.packedGroup 6 0x318c6968c3918923c82796ca1f143a3cae66e8c991e532b2c5ee4f1f886a1d245738c649a37328464d8c39137626d45f38f139e26318a793cf23137626d47938f2312c226f44da8a6f14ce043c6638d1a9e4f3c947148d29137a26ec5348f271872326c65080b119a63c7c68d4f279376318a520cd1b14821874319813a948328f45208aee9e4b3af457e4f239a52334a790c55719353c7e75e8e2a9e3b30ec75f4f1b970e3b1a78cc13f13be21a278bc80917713c564dd89b516053c4e75f8a6718193c4650f8a1d09622baa671c9bb137a346c6318be698f72ed45b98c7a974315845d089f319c6333c3d84f0f96b22ebc1b78540992b124c5da8c949abb2ca4364800d1ab93c36594854712f63572785cb2b0a8e1a6c31c4f09965223741a38d5c9e0f2cac46e852f0c713c16275889b01693c0e1b083f901693c0659585f5009218e277fcb290aa219fc6ae4efd965615441c6863898af288c3af844718ad36c63af84731b613bee3af870101693be6594819f1ab93bde59481911ab93bd651182af18ad3bce511809518ad3bc651185f318ad3bbe3c58db09ddb168c05a4b6196ae2d82601cba91716296c5b98ba10c6211fc4088c0304e5336e5b98ba90926336a775ca6117460af266aca6119a93ba65308ba30bfd3b9e5e781549dcb2ecc54e81629dc727545d486aa9dc327545d4894498d328046344cb9940232e276fc9fb178a227276ecbcf12c53b6e5d981ce93532e8c4d487f09db32d645d786a89daf2d645d780569dab2d645d7839a9da727545d489449da327545d485449d9f2d645d781f09d9b2d645d785409d972ebc54c84dc9d932f341ac4ec796e62ea43f24c219752308260acba916e63052762cba916e609ca761cba916e613925dbca9f176e2aa438649ad953e2edc5548260977b2ef44d6891e96e32c943af86bd16e13b06592855516e12e4e5d88a9b17252e465d88a9b17212e565d88a9b17292c2e3fa81a11616171c3434c298fea30a40d04d298fea2c2c6944c3d865630f41ce84a696030cac58080c50a85318e0c28c630b65332e665818499a7334c0c24ebf830a0a9c1884c2b830a10f42634cc784d61c542cd845c95fb09ac38a86f315f92c4e135859b0215329615d8ca50ed5330666082ba99f30b9c2448cf912220142645c2e7085e322a627cc4f05cd2f5e5eb82d305cd31d6099820915ee31d25f4cbe9045604ca62fc13315ee317a576caed0bce0822659c20919662c4a684c2830d7634241b48cc69a5f0a0c0348d2f111a040a680c2830e5234046154c49850631240814ebd806216ca66eccdd01353136626853d09113aee35284889a6f1aec0348d091a6d2b9635d806915ca25641f24eb98d7625640504ced99da0c2435d4c7780d231dc5724cb5905632d40e64ae990561dac574852a98b7316c4154eb79056011403d4c2790d60732617cc2f039932866138ca093c31b242a789e0962f1b242188b169d6b1b241db4eb38d92010a758c6c912753abe36487969d5b151c0708b169d57151c0fb4ea98a8e16da753c5470c7d3a962a382449d47151c1024ad1823e1e745684ea1823e23cc0804ab1823e13b45584e9f823e184274ec11f130d3a6e08f85929d3311842fe81009d2f11840d28ab096d311843848b689d2b11841784e9388c20faa748c46107e13a3e19a834b1561264e19a85d113253a3619a80bb16d13a2e19a82fa9d130cd40554e87818604ac4f049bf81861ebc4df4d1f81860b3468f4e8581860a5458b4e838186245a740c0c302c139fe06181ee944323743f78a209cfb237442b89e0983323742438c189cf7237410d4e7991ba049273bc8dd0c3d39d646e82d896ff13ac1088b7e94f313ac26b8a789ce713ac1d989929ce313ac0bc8b689cdf13ac3ae4e6d89d6059a735c4eb049539a627588909ccf13ac4994d4586c2007c6a24e6586c215345684e6386c2114c0804e6186c21c3c53c4e5f86c21cdc4c94e5d86c212ba72dc361036139661b0816e9caf0d840674e5586c2228a729c3610cb939461b083e29aa317d41598d509ab317d41908d589c9f17d411289be9c9b17d40194e4b8bea0c4a724c5f51081391e2fa85fa9c8b17d41d24e438bea1c6a720c5f5092138fe2a8834314412cfe2a88017167d38f62a88571137d38ee2a88203183138e62a8883f1a3d38de2a88807162d38d62a889689c6715443914e318aa218da717c551023138b638a824d058938ae38a83ed08b938a638a88fb15f9341e48a861d070a04ea68dc9150c3a346c6834e278ebe21545684e258ebe00445584e238ebe23045bf4a978ebe145c54b4e218ebe098c53c4e1f8ebe18545b44e1d8ebe106270dc75f02f538663af862a9c2f090c6a84e1587b23542709c98b1aa138463d18c189c1f216460c4e0d825e3062705c6b5183138263478c189c0f03445104e0583362882701c96b167d380616e8b3e9bff08044f04dfd890227826fdc9711ab137e61aa8d589bef214c6ac4df5822a347a6f9c46f1a3d37c63c38d1e9bdf14cc68f4ded8a96347a6f5c871137d37a60a389be9bcf12744df4de58e7e2c5a6f1c4fb162d378602f8b169bbf04a45684ddd85c22b426edc48315a1376604e81009baf1fdc5584dd58b922dfa6e9c3ad16fd37464108a969b9f060453c4dcd914a29e26e5c0711325372614589929b8f))) (q (q (ReplayFast.packedGroup 6 0x370c6878c4f13fa27ec5828d630e9231927ebc1d30aae326a66cccf314da27045838d2d19b234a46698a671d7e30e44dc8ebd13763f5266ccdbf1f9233647eb8a6714da3f627ebcc9f13e629b47eb8c391fa21ab44908fdd110a355266cccdf1372346c0e98c391b862c0c6878c4f193e316464786ad13d23f827d0ca6d1a4e326c2ab81d31b86343c6278bdb1fa224846948cd314ce34b476b8b4f1c563f5475e4f1f9a5a3afc5818e2b1e2a2c541cb8c4317862c1c07188cf00fa3c7c7f58c4103a6279c66f4f1f9f6a2abc5838d3315422a6c78f8b0718b2323c4908fa118b2323c4908127162a0e5c6218d33153a2a8454d8dc3188234fc579882518ba336422d86311b162f2c6a08c511a6226e266ccdc318b2323c3f38c43153a2a6c66c8d9308fe0e7c5e58fe31d713e860e98d3119bd3c7e64f8c4f1f7628846448d0f15e6370c41281d318ba155c66f8c9b169e3f947f48bcb1a8231444088cdd1e3e12c44908ed69fd72c541cb8b0715422a6c7f58c9f18b22b9c7d08fe9059e2fcc5798d3f1b86074c4f38cde9fd73c545838c4f1a1e370c0e989e719bd3e8669988111f422ba27f4ca9d1536364c22d8d8a9fcf2a7454d86311022364a7f2c1271a2a3f6c3c88ed69fc72ba464e8a130d4210b25facbf51b1d3f860828d549fbf31cc7624fdd98723ed45578ed50e923f746878c4f160a31927eecdc303a6155c64d4fd19f6a2abc7a38fd09faf3ed45578c8913e627045818fd7020a20547ed8ed505ae340c6aa4fdb896214041828aea9fb3316464789210d5a349c4f98d2d17ce3f5c6318c391936155c0e98dc31a1e313c5ed8ed5110a35527ebc6ad13e604146aa4bdb97b6327a7eacfd11242279c536881519363b542ab81d31b86343c6278c9f17b714041828bda9fa725846948cd29fa329b46478c591936327c2ab8fcf989e309661281d29f9b30e475f4fcb94ce34b45f38c63193630e27e4ca45180a3ede4c88d069f8f2e5c7784fc19d7e326c61c4cf394f629fc0588cf31f82316464786ad14da2c544e08bc3148a2a8454d8c05129e01f45738fc715e62e6c7db8ebb1a1e370c0e98557193630e475f8b031b7e26dc5bf8d069f8f31640718c8f0d5a29b458a8397138229146028d3f1b86074c2ab8c9b18723afc5818dbf136e2dfc6834fc5971220742ee8cb717d63e6a587cb8908923edc6518b97161e3f0e2ee8f9a9f733ee45794fc19a5a38ac6948cd314ce3af44b08e2d180a29144db8d071f7b316464786ad1f7a27640828d549f7f0a243508d6c9d2731747498a9d153628fc66c8b6d9b160b0c5b64fbd98b2323c3568a9299e729b458a83971886299c6968c9f19e63ed45578c8914da2c541cb8c4314ce2f0c5838aa115362bcc7de8f391e5e370c4a7807d1a1e3cb47dc8eba9f7b2f0c54d8aa115e627045368d2d189e343c6e181d30aae326c61c8ebf160636fc715894f00fa33e47dc8c05136e29146838fb5155e322466e84b10d5a2dfa679cfbb01c63cbc7158c4f1d7e343c61c8dc319e6326a7ddcb15072e2c1c5f48d3f1e9f3d3c6274fb997363eda5bfc9e9020a3552549c9e91deb04146ad4fb786f2315407c8e9d190611245c68a4517123edc154881d161e15ac77a8a9316fd3ede5c48fa9196e2b7c2b58b0e9f6b2c1c6888bd71a1e3d3a7d9caa115362e746d24fb189be37825bfcb7f1e072cac7814aaf9b8a2abc65a4faf91da3eb675287909f5708ec7614fa995422a746cb4fa794e229bc70f4fa595f6159a7d1cd270acd3e864f889f5137231427b8cb970b9e21bc62b8f709f3f183c2808e089f3b2e2c7614f9b89463b2a7ccca6b14d22da27cbc87d1d853e564da89bb18c62bfa7c9c36f1d9d26e66508c9a98ff34cc63f89b91c3d3e466158ccb1c52299c4638afe9f1f1ef40dc8d049f1b08547158a40944331dc6878619189e0e5c6428c4318813e2e6318afe98c330ac6658a6715fd2bde57b81a30d0231827c4cc871a023e246058c309f1330ac4cd8f891e76266c5938b59076a2c7c7c586a7128239dc71c8ed501de03dc73e8a2f14413e2e58f83b513362c9c5ac8daf110a1d8476a82d7162e28344f04f8995fe299c665842b102a041476a82d71a0636ba79ecebf1e793e1e6448c5a9f0b343c65980fd18ed3e0e6818f819da21b946d74f7f9a0636ba7a9cb651ea53df62e58d769ef72d3c07d4f799cbe0cda7bbcb4d1da13dd64cd8dae9ee73afc6064f7189c632da7b7cc431b863ae47b68f591a7d3db66218dc31d72003c69f4f6b9d7a30327b0cebf1ec13da65c58c149ecf332c61589af15fd3d8657e8f611c513d965c58c069ec736fc4b08ebd135e2c4a7b0c9af18c52f5e6888bd71a1e370c6424f5f90523bda7aec5a518313d6e5b38ef69eb3268c7abcb231bc13d561b28e08997b12c465e4f539b7a32fc2068bbc9ea3302c6184f4f9b863ce27a6c92109623a0c5ec8cdd00422d747084f4b8ece366a7a4cc491a5a3c8c4b089b5198e299c7974f479e2232227a2cebf137626d479e4f439c56331c5338ebc9e8328044fd8f191d713cfe4fd89fd1af61a446bc4f3d9c522bf45338c629e7726ec66589b514ce30ac57f4f3983a6321c2ab8f3798763c5279acd2d1c493cce6328cc11e533ca45f04f31936a2bfc79189bb1d7a30346968c4918c6155c61d4f2f9e4626ec75e8e291c56) (ReplayFast.packedGroup 6 0x37066e0901119e6404c6df8ebf1872326c2ab81d31b86343c78f8cf3135e36fc75e8a73136a313c64f8c5919823ed45578c891d7e30e4801892112c240447168b4f15d2279c8075013936a3ed45578c891f9227cc4ce8e6d0d5a190c35389411cee3f6c76b8ed5166a38e405b80ef1961403e7c78ed6a00b2bcc5e284f5200a3ae2679ccf32022370478f8fb5155e32246968f731872400c35689611626403c7e44fbd9a4e30d4627500f93e6266c6b04f1f9a52334a808d0111e3e30e4806c1d30aae326a808cfb5155e33cc6448f1f1872400c4598bc31a5a370c68790111e3e30e44dc8dc11f6a2abc6448c392006370c8068fc90d5a403c4f48e6ca01f37046798dc3201a3f2464f8d2919a6258461a8c591a5a30348078fbca02318647fe9011072e32844fe89b513f63c8c62189611e622a1c5418a89198e253c03e8d631d763cb45e98b1117121b446518ecaa023370c6878fb5155e33cc6e08c891e3e30e480186ad1a5a313c5398d2919a625848088d2919a63ed45578dc1191230e480186ad135e3af46df8fc913d239b2808cc0d16263af47e4899b1525403e7e28cc7171201f45734fbd9a52334c7de8ebc9f8b34a46698961162a0e5c6878bc31a5a2a8454d8a8715062a2466380e3129e01f469f8ebb15ce2c445cd86d10bc2328c5f98af31f8a2b5c7654fc59f8a389a806ccf3193e34a46698961186a2c541cb8c591a1e2f0c5508a9b1b7e2c4c4d78ebd150e2a0c5448e2d01c6253c03e8d3f1d762b9c5888b8917363f1436885e119462fcc7138ecb15ae2bca7f4c4b906ca20347954d578d42037a6aacd5513b2355a801cfb5155e323c7a38c591936327c2ab81d31b86343c6278acd159e32f278fcfb5155e33cc6e08d2d1e2a3afc7b98f371b7e29cc5418a891f92267478f8cf31b823afc6df8fc91a5a3dcc35689e91cd93c7e6478c59193e313c6878dc31c562c6478f8bc51c72250473689f718c939b64ce8d609b83370462c8d2919a630d458a83971886323c3f38cf3178634b45228a43198239b457d8be117ba400c61c8c9b0aae074c6e18fe91b82349c61a8c5919e639b45f08cc115f62f748018c391936155c0e98dc31a1e313c647892117b6402a7f4c9b9021e2ba46e68ff518ba038c4678d3f188229e47f48eb917960e4c4f58a130859402e4f38cf581de3b5253cca5b1b86343c58a839718862f0c5228aa114862a6c2e78af3104a11241bc8e9114f2315467a8a83151211fc5888c4106063aea801cc59191e248461a8b15072e34b47b98f372012043c8018b4f13ce34ea801cb1918862f0c5838aa1153e337c0e98dc301c6233c7f88d3f18823ae42e790029cdb370462c8cc1191e30d46798a1b17ba3fb45748fd7142230e46968f73016e2d8c7aa4fd79a52334c58a8397178634b45228a43193626e42ab810f03a6373c7fa8dc31d3a343c071894f00fa34fc75d8ae7173620745c485dd196d330e5888eba9fdb279c62c8d2919a6258464789211a5a140476b8b37166a2d3c7f68cc69fcf16948024f1d991a3ae2804cd2d1d7e38aa6e0cc9f0c320e5c6218cf31b822a8c8048dc1178a2a8c6798b071a5a2a0c544810f1e3a327c7da8aaf1ffa313c65089fd160a3d1c4598d630e92319278ecd0f1b86074c2ab8cdf1e3a370c0e98557160e3ce47da8aaf1912327c5e18d33169e038c467894f00fa3eec5108cf9162201fc2f083c118ba2fcc74e8fe917963f9c6e181d30aae3ed45578c891a6624843f38cc315ce3f5c3188e6d0a020c147954fd79f6a2abc54e8a9b1fd2363c5e5847f19da31944f387491fad3f9e2588cdd19363f9c6618c5105ae27b47578d40a0133cc479b8c4f1872343c6e181d30aae326a803c3fb16ca3822802cb19134a37b2774cb1b13460d246f04cd9966a37b2661cd3315422a6c5cd8fe71b422dec7368fb5155e2f4c3a48305196e319440e8cc29cdb3b5c4f68c9b18a1370664f8619072e310c5e18aa1153637040e98dc31a1e39b45398a831512313c7a480e3129e3eec66c8eba9cdb37040e98dc31a1e327c6798619072e310c7988c4f1a52334c5678aa51f6a2abc6448bc31a5a2a8454d8a3f1cda37040e98dc319e6286c7d44e6d97ba3fd4071894f00fa34fc75d8e6d19b93ea66878c9f0c320e5c6218f31189e34a46698acd154a3ed45578c89178634b45508a9b147e3fd4071894f00fa34fc75d8c991cdb2bcc22483791cda31547d48b1105523ba2801c47f192d3fbe4908acf159a3f747f75001959e2b347ffcff71981370664f8cf30aae3ff46878dc30aae37046698c9f19e62f0c6968a451542290c54d8c851ffe043c7fa80e31f762bcc53c84489fff155c64f8d2d1ffe2a0c5448f1f1e393ffe6428bc919e629145218e61038a36ca7fbcff717c13cde6968ffb17cd3ff67fe8a731e6e313a7fecd2d17ce326c61c8ffb98c626bc7b94ff9993233747fbca1b17b93fd64b08cc71c5626bc75e4ff39ace3b2a7f8c9a5120637b27f7cfef13ce3b527f7cfdd1242279c0778ed717ba2cdc59a8bd91fdb02dc6f689df1c113f8e4f388151da93f7628083051fb32f745ec4fd7942613e278ecf1d1c553c7e5838f39190a2f0c5508a9b01c6253c7dd8cf919b32bcc5888c5506f133ce53689c114fe33cc66c8f1f187226e47e888b31fae30e44f38fa09faf327c7eb8fb5155e)) (q (ReplayFast.packedGroup 6 0x343c7f68a8315123a4c412807f16223aec32b8883129e2b9c69f8e2d1736341c6d0899d164a37b27f6cc35177629145218e931b99406e6e080a718b2323c7e289b1148a301475f8dbf1a0e267458f8dec99eb33d40e985572036326c61c501ba036279c7e289b51fda33d46428c4f1a1e33b40e985571b8221cc510816b1e923ed45578c89138226c44fc8bc31a663cdc8048ce116322d3c64d8c511dae3f944ea8d411976047423d8f01140e2cfa80dccf503a6155c7e289b51fda32146278dc113822eec2868cb32036326c61c501b97862a7454f8f3720122a0c5448a85129e36e467c823718ce2c4267acfc5136a3fb46e0887302d618641cb8fb5155e32244e08bbb17863c7c6968aa1153e370c6878c4f14e62a8c5668acf197a248467a8b3513ce3b5a67acff1192e038c7fa4fed9f8a27046e08c9f18b23fb46478cc115f624845ee816b014e33d459a8bd499eb37b44ec8cf49e933ed45578fc5136237045228c051e92406c0e985571f9a341c0b580a70c9e33646478c649f9b36fc64d8fcca0373ed45578c89135e26c44da8f1f148a30146e18d0f189e29cc5668acf1d7a32f46df8d0702d6029c66c4f499f8a370464f8c3518b22c546478397188621cc0b580a719b23f246df8ebf1872326c2ab8f491f8a370480d8baf13822eec5e18dad1d2603d27a4cc4103a5336649089f3133a336476b501b993e3f1480d8c9f186a2c541cb8c4318b2323c7e289af1b822eec5e18f1f12c22a8454d8dc31a1e403475e8a8315123d245428a891506370c6878c9f186a2c541cb8c431b822eec5e18f1f12c22a745508a9f1536401464f90111b8140167e48e2d0e860d7c69f8ebb162201fc2f08d3d17e636e45798c9d09ea070c75c4f4998823a4c412807f16223aec5b68f491f9238b43dd90051a7d406e0e98557193630e475f900c9e93370c64f8c35162a0e5c6218c59191e3f146e08bbb133a21ec75c8f1d1f9f2f1427a8ded164234fa5b6ca9d153628fc5b6500d98b2323c4908cc1136234b45228c051b7e38ac6838b19169e27cc4ce8ded1dae34ec5158d04a0230be45744fc59b823c7c4b08d2d1f8a2c4c808900d1f9e327c30c839718863d246618d1a9e9337047e28f1f12c22c4c8088d2d1ee630e48068f4910e63f3c64f8619072e3ed45578d2d17762f0c78f896115422a7c6278aa3190a400466380e3192e16046324f499a1e370c0e985571935330e0878f309f9f34b47b98c391e3e258461a8c5919362c546608fd70aae0e5c5ee8ae903a6310c50d8cc71b862f842c080e31d7229e653c8d3ea01b3c7c4b08fc51a5a3dcc61c8dc11f6a2abc64490031242331c5a7816b13ce3b5a7bac60b1fa72ff46dc4fc594da2c1c6968fc5193e3f4c7e28c9f14fe299c5368dc11eea21cc0b5900d162a0e5c6218fb5155e3d1c7978921169e279c76b500d989e28846878dc303a6155c8068c9b18713f4e7e990110162337c68d8fce9fd72d3c715500d82d6370c0e98557201a323c4908c9b18723faa806cbbb17863ed45578d2d15422a6c75f8e2b01c63eec57988251d2240542c08c649927324c5794fc594da2c541cb8a7f1b822eec5e18b071a5a2a8454f8fc514ce40346e04fc59fa640440588cdf1372074c61c8ebf1c5621cc0718c970b022ba2806c16b18b2323c4908f1f1a5a40346478921169e279c76b500d9c563f8c75e4feb975e2f0c6968ebf1c562d3c071807d1fd63b5a7e9cdbf1d7e30e45e18a6d14ce29fc53d8fd31a5226e46698ebd1c5a26ec64d855703a6370c6878c4f193e3164071894f00fa3ee457350119a5a37047ba8fc920223dcc61c900d1f8a327c30c839718863c7c4b0901117762f0c6968dc31a1e1ed43278c412032313c7988a831512331c749894f00fe330a80ccfb5155e40046324fc59e3e258469690111ee630e45dd8bc3148a290c61a8c5919362c544dc8557072e074c6218dc30f6a31046638e9300fa37345738b891f894046808864f15d1404653f8a6d17762f0c5838a9d153628fc64f9011193e34a46698a6d162a0e5c53f8a6717762f0c6968aa1153e370c6878c4f13763af471587b510f6405a808cf39189e343c3da887b144240545b6c25116da02ba80bc0e3192d3ee65368b15072e2a8454d8d0f1a7e3ee475d4f759e3e25847ba8dbf16263afc5338c391d7a26ec7ea4f759a5a3dd47b9901720223ed45578c891a5a3dd47b98c392006303480c9011193e18641cb8c431b823f246e18d0f14e6313c7ba8ffd0aae3ed45578c891a5a3dcc61c9003124227cc0b58ed7169e3d2280ccdc31a1e327c30c83971886248478f8fb5155e322475e8f31189e2b345678fdd1fc5405e0e98557193630e26cac1b91fb140467e48dc10c9e2ba27c7cd2d1ee630e462c8cc11f6a2abc644900312423c7c4b08cc7169e3b5c7c78ae896db39ac6358b6d1b1d3dd67ba8dc31a1e29b458a8397188629fc7e489f31f6a2abc6448dc117762f0c54e8aa1153640447e48dc1193e193c5745011989e3c547a38c3903f6248464d85571e922d3c8088c411d26209403f8af31f760a6458e87bb1e5a23b475d8ba31b2a0aa47878b0a9eeb074c2ab8c9b18723f244f98d2d1d7e2c0c0828e2b1a620b5c6818f74a02b2a7c54d8c8d19d933ce59a8de09e3b2a7c54d8f1ca0233ed45578dc31a1e313c58282f918c9) (ReplayFast.packedGroup 6 0x3e3e6e08a351f9221ec7c74cad94da32b27c7cf8f1b86074c2ab8c9b1f6a2abc6e08a351f922b5c7c78dc3191232145838f39133e3f146968c391d7e3dcc5818a7f14f638ac4e684b11526190c4a080531cfe3a940448d0d13a21f6c6bd8d7d19f2183c2328b1b1c6e2f646588fbb09be221c7d98a2119ba15bc5874f8f9b8228d47e4899f1f8a3c7c7da8aaf1a5a343c51f8c391912400c35688b3199e313c5368c0d15263af267ac4b91fb1333e4fe89fb1af5273635681fb13992b5e6e08a351f92267c7da8aaf1ffa27cc6448ad71872400c3568d6095af3ed45578c89133e2c0c56b8fdb1526333c7f14ad7933e1ab45494a3f9a5a3c547b98a6d189d3ff65838d2d1942337c68d81d31b86343c6278a6d1ff928d678f89611b7e2c4c75f8a6d14ce30e475e8cad937636826e0cdc1195a28d451f8ad71f92327c3278ae895af2eec4d78c9f186a2c541cb8c4318b2323c0fd8d291f8a3c7c4b08a9d153e36fc7e68ebf1d7a155c6508a8715122a140e98dc31c5a2c645508c3d170e2ba42f7884f193a36e40a886dd1a7a328c5ff8ecb1e3a2f1456b8ded17c2376c4ef8e090bba2d745734f17993a11046204aa196a603ea51fca35195a28fc43d8fc8947f327c62c8c8f1e3e25847168b6d96323fc251accad193e316464786ad146a26744f48d60946b32b44d78dc1193e30d458a83971886316464781fb1f8a3c7c4b08fc91b7e3f3475e855719422a1c0e98dc31c5a2c647f88eb901f63ee662c8c8f163230d458a839719822cdc5a08b5715ce2ba47dc88b313be272451a8f551a093ee66f68bc5058e02dc69f8be11cd72e6c564856b1de6328c7654fbd9d962fb47d54cad993e3c7c4b08cad14ce2c4c7e48fbd0c9e2ba27decc9f18b233646474cad9792327c61a8a45148632b464f8fbd1cd6193c5744e6b977629ec53f8dc1193e30d458a839718863f1478f89611f9236fc75f8ebd1872326c4dc855703a638b47358c9f1f9236fc75f8c391936155c0e98c35162a0e5c62183cf1882327c7e48dbf1d7e30e464d855703a6370c6878c59191e07ec61a8b151a1a1f6c75d8b1b134603ec6f08b57001e2b9c31d8fb89cd73c74128860b184639ac5fe8b6d193e3f246df8ebf1872326c2ab81d31b863c7c4b08e2d18b2323c0fd8c35162a0e5c6948a9d153e28fc5da8aa11776110464e84fd1e2d2a865b58f1b163630f45a980fa96db31045508b6c9f7b29f453d8a7f1b823f1478f89611f7a36fc75f8ebd187226e47168c9f1872316464781fb19ea327c61c8c9b0aae074c6e18c35162a0e5c6218c59191e3a4c6208f8f193e316464788b303f634344e887db1af6119458d8fb9201933d667a8d0c9f7b327c62c8c8f19b23f22656ce61038a360a7efcfdf19592a8664f8fc91b7e3afc61c8c9b0aae074c6e18d0f18b2323c0fd8c35162a34343ed8ebb163618ec8064c7398e6352267acc9f186a2c541cb8c431936155c0e98eb918b2323c4598a9f1536274426d8d7b1afa2c2c5e98a2b170208bc5f090119d962b240058e9103b93f3e4e8901b967a0ad2806d00d01f53e3e6878c9f18b2323c4598cc1186a2c547c74e93963636b64d18fb099b327a4356899b1ac12dfe5bf8b02a01b2d5c5734f8f9f1e172c2118bdd1d762bec31d860f15ce254c6b24f8f993e316464788b3186a2c541cb8cc11af635f4307846515f634fc5ee8531110e2b9a4e6cd55139a34326e0cc9f186a2c541cb8c59191e22cc4908cc11f8a2a7454f8baf1b82299c5448a851f1e2f6c806900b1aca35dc66c8bbb09923f247e6855703a6370c64e8db902a239bc6d6500d97b637045338c9f18b2323c4908f1f12c234b45898fc913e63b5c5a78cc6a01702dc57d900b17b93e3e64f8c35162a0e5c6218c59191e24846608fc51e3e25847c7900d1d7e30e464d855703a6370c7498e2d20263f245dd89f3133a406c573887b1d723f3c8088c9e9f9f31047e7846b19e93e3e6e08a67193e3c7c4b08b131f9227cc7c74e93993e316464781fb16323dea6e0cbaf193e30d45228a43179237045ed8c9f18b2323c4908f1f1d262a8464f864f15d12a867e48dbf1fc63af26e0ce61038a35fa749cc9f1a4e3c7c7498fc91b7e3afc75e8fd518713f5e5ee860f15f53a4e5ed8c9f18b2323c49086ad13e63b544428d54a0372d4469d8ed717ba008457d4cf596da3c727e2cb071f8a26d467a901b1d2630947da8aaf19123f144e08f371872400c7eb8e930c320e5c7e289c1136a37045dd8bc31e3e34b45508a9f1b86343c6278fbd15463ea44398ff51fce405a7ebc1d30aae326a612ca73021e3092749d01b19ea3f144e08dc11e3e34b464f8c3518b22c54660839718863a4c61c8c9b1fae26e4574855717ba043c2c081d314363fd46e18eb917c2038c53c4e939b823f1464f80a718b2323c8048b19134237b280dcfc5136a370480d8e9318723d2461c89af136226d478f8a45180a3af46df8d072032074c2ab8c9a9d27406c7e289c1136a37045dd8bc31a5a3afc79b8a7315062a247158873129e288467c8e9300fe2c427a4ca731b43313c7f6cc9b1a1e3fb42ab50199b86343c627864f203130966278c2519bd3fb66e181d2a0373f144e089b11b822eec5e18f1f12c229145508a9b180a327c61a8c59162a323c1cb8c4310e6029c80d8c391936155c0e98dc31882)))) (q (q (q (ReplayFast.packedGroup 6 0x2c146324ee99f6a2abc51a8dc101623ff47748c8914fa29fc5368fc51a5a3c5475f8b03147e38ac6568d0f1a6224843c88e77191e3f6c7528c6513a62eec2f784ad202a3d3c5108251011a34f47e749d38bd235f44e88d0c9f9f2fdc6a34d2785622782774ca351dd2349c2c08fb5155e28d46e080b11ffa34b475f8b031c56319464789211a613d3e30c8397160e32cc64e8f4e9dd334b478f8a67187232b475e8e2b1dd23f42693ca3514da3f146938c391fa222cc6678c4f1a1e370c0e985571935349e7da8aaf191228d46e080b11ffa3f145818a3f1a1e370c0e985571a4e3f3c7ed4d279a5a3afc7158b4f16063c5469389d31dae3b646be89db0876273c07685e90ea232c4752860f20363062693c11d1cee17a46be8d650b96183c6584fcf9b82326c6968c391d7e38ac49080b11a623ff251acdc11e3e25846968c9f186a316458a8c8f072e24846218a351f9e327c62c8c8f1242349c6e08f1f1a5a299c0588a3913722f6c4f38fd51dae3af47f54a399b8228e40588a7d14fe28d45dd8c9f186a2c541cb8c4318b2323c49081fb160e34b461c8ebf160638ac6988cdf03a6370c78e825117ee2ba42f784ad193a31040468d3d1a8d3f3e7b98c0d198e30e464d855703a63f3c64f858115d13f3e75c8fcf021e3e3c4dc4fcf9b82296c5dd8c59191e22cc0fd8c351f8a3c7c5228a43153e2a6c6e68ebd1d22323441b8bc513c62b245748be1109e3d546bb8b371f9d28e651a8c9f0b022ba24e9cd2d1d7e2c0c71589d3169e3b6269ecdc11f8a34cc3188c5116362a8251acc9f186a2c541cb8c4318b2323c4908dc11e3e25846968a351a7a327c6e080b1147230e44dc89e71f4128e66e080b1146a327c61a8b15072e310c62c8c8f0fce22cc4908cc11f8a2c1c6968ebf160638ac6988cdf03a6370c75c8ae91472370453f8c9f18b2323c4598cc11f8a2a7454f8a9b011a192c646860b17fa36e45dc8bc70fae35f425c8bdc947327ac51c8c9c9a7b3dcc6068cc71872326c2ab81d31b863ae469e810f1f1e26e269ecdc114b6327c62c8c8f0fce22cc61a8b15072e33047e28f1f153a29145218a9f153637346e78ebd1d2234f457489eb14723274046864b177220dc3eb8ac915a13e3e5ed8fd793ce2d3c76b4a3985121a846be8cf70972341251acc9f18b2323c4598921198237047e28f1f12c234b451a8a67021e3dcc6638c3913722d3c5ed8d7d1aca3b643078a391a0928d664f8c59191e22cc0fd8cc11b823f1478f89611a5a28d40588c0d198e3af47eb8f8f1af627446864a35993e316464789211e3e25846968a35193e40644dc89e71f41406664f8c59191e22cc0fd8cc11f8a34b461c8ebf160638ac7eb8f8f1af627446864a359ee630346638c391d7a34c44dc4f8f993e3164660860f15f62f7425c8ae89faf35f46b285cb1fad37067da8aaf1a5a37047c78a35136a40645398a89150a313c6878dc303a6155c7e68c9b1f9230e475f90131c562c647368bbb13d226746878a9d153e1ab46f68daf178a223c80a8f75196539b6647864f18c9404e51a9019136a37045398c4f1a1e370c0e98557193630e475f8f8f1f9a3f244f4899d19da2a1c7e28fb5155e34b48098e6d1ffa1ab44a08053191212c47528e2b163203ec71c82c7016e2d045ab8bc51f762f647358cdc9fc319f476550199e3e28d44d78ebd1b7e3f244f48d2d17ce318c61c8fb5155e322480186ad1cda37044da901903a6155c64d4d8399a2360a51acdc11f6a2abc6968a351f923f845338f73187233643279011160a3192808d01903a6155c64d4cd99f6a2abc6448cd920053f866e08a351f9227a478f8fb5155e34b47f08f73181a30e475e8105191240448014fe19b8228d47e48fe11afe30e43278b7f1f6a2abc5828c6496ff40640e9855719353f867f08a7d14fe370451a8fc91f1e3f145bf8c3919b23f426bfc9e91f6a2abc58181052022323c3278c64a0231ab44cd8dae96ff3ed45578d33186234b454f8a9b1d7e2c0c51f8b7f1c56343c35680531cfe370c67684b11d4a022468681d313a2136c2ab8d7b1afa307460f8c8914562f4c5c0901117b13f866e08a351f9227a478f89611f6a2abc6968ffd1fc2299c7b98c391912400c3568921198e2d3c7668885133636ba7f0cfe11b8228d47e48619072e310c5228a431afe37047fe8a351f9227a478f8d2d1aaa30e47e88cad0d5a248475e8e2b169e3b34442899b1b5d35fe7988bc91afe40642888c851c4135566968ebf160638ac082881513362e827f0cdc1146a3f247da8aaf1a5a3f845338f731872322466c90029fc3370451a8fc913d23c7c7da8aaf1a5a3f846e08ffd14da37047e28d551fa222cc79f8c4f1fd93f867b98c0d18723af464490030d5a3f826aaca351f9227a47da8aaf18722c0c6aa8c891fb63f8c16b8d031fc135567e481050d5a35527c7cdc11f1e26d456b8a73189e343c6e181d30aae3f347e4887b1f1e26d46e08ad714e6313c6878dc303a6155c7e68fc91a5a326c61c8ebf1c562c644d28fb5155e273464789031c72250473689f718c9273635689e91cd92b5e7c789af1e3e3af46df8fc910f626bc6968be718c630e47da8aaf1912400c35689e91cd93e3e6e08fc51f6a2abc6968a351f923e3c5398a671ee630e46449003116621ec6678c4f1a1e370c0e985571935) (ReplayFast.packedGroup 6 0x367c66b8be9158e0cb434981dd14422c462548bb6980b2d2426d88ec9363266c5d08ccb181630c25d0c105102a2e827a4cb531976136c73a888911d929e64c98cf8a02f200426d8fae932711fc3b38d471326004a7d6cb4f1a623eb46724fe79ada32ca7d7cb4f1f5e3b327d4cfad1ef540365a689e51976344c7874b0f97b2008466e4fb3990e2dfe5bf8e28939b26744f487b51ac135fe4d78c871afd2b5e5918e6a9df72cac77d4fed81fa08cc72f4f519ea23f3279fcc111f9935565f38b7f9ea230aa6bfcc11199540466058b0099b3173c7794e6b865a38da7ddc15f19213dd65a28f0e9cdb0bf46295013933637f27e4c2b71cbd3f366158afea0333b347d0c6911d9d3e3e4c88be29e3b321c7f58be7181630c46154feb932229027eacc111e7528e630c8397188633b475c8d0f190a313c79d8c31190e302a7a1cc8718153c8e7918961137626d47a1501b974a3ed27acc00f1eb1273e64e89db8ee6354a76cc4b71aa534f63b48f4f942e3bda80ac2c71bd9274e5f98af2960727540938dfd038e3b42656ca171eb533d61ed888915f639ec06f4a3799e228dc60b4fdf91c2356267fc5f919fd3c565ad8dfc97bf2d4c4f883df1da530365a98ed09fa301f407d500b919e03ea7e9cb171be52bee25c836519613f3e25c839301bd341673d86a69f7327ec500821c962b2ccc5988dfc945f2ccc07780f71a2e28bc6584d5b81be277c6ad4a458ee61a846a54a43934a279c76b8ed5166e2cd40778d1f1bde32c4699ca191c2128d635389411cee28d471c500f97862bca51acb351dad3d762d289a5166e2cd47ae8df097b72d3c7664f3397de3b1a612c2890d42028c6a54aeb896206e43de8aea9f3f28647cf4a9b83721ef46584f2999820c142808f289fef33042ee856b1fed3c5e6218f171b852a7e2988d8a95432e5c62b4ea99d5211c2696c60f1432254c5ae8e089dd33ba460e4da19eee025c7664a3f8fce049c21682411dc53ff650780ff08593c7e5ab80faa0073b34583c8851b5d327e4cf82391ac13ba665d8c509b8327a47e2c1051b5d3ed67da8aaf1f8a370477489c1193e2c1c61c8c89200607ec78f8ffd147e2c6407d8ee9160e30e47da8aaf1912400c4da8c9f1b4231946e08f1f1ffa34b459b9009138228fc5a48b571a523f140fd8b19154230f45c38ff1116618641cb8c43153e2a6c64d8b0b0aae08bc11d81d31b863ae46878c4f15462b345678bd919322f746128c8d04a2308c6518e691f563b2c2a48d0d174636a2612cbbb0c9635f43998c9c9a5b326c2ab81d31b86343c6278acd159e3f2a78fcfb5155e3ba45838c391912400c0fd8fc51e3e2c647bd4f1f9dd226d464f8b071872270478f8d2d1936155c0e98dc31a1e313c5398ff4a01302dc5088e089e6f2eec6464b07993e3ba44e089b51b823f145838f372012309458c8f331fae1e447528f7a97f32fe46a34c9f9dd23f1464f8c59191e07ec5ed8b1901f6327c5748c591982323c4908a3513d62f6c8078d33137234a47e281fb1dd22c6455089af1a5a2f9c6e0810f18c630f45c389c1186a290c5228dcd19022c541cb8c431936155c0e98eb91b862d5c5a48ae7161608bc7d58fb9102212b46204a9d88fe351a699cee91382327c6e08ae918b233046478921146a27ac5ed900f1f8a07ec58c8aa1186a2c541cb8c43160e34cc54e8a9f1872314479b8a89150a043c66f81d31b863ae452d8d05177617bc2568c9d188236e43188fce9a0b370464f8c35162a0e5c6218a3515d231646608c8f124227ac5ed900f160e043c66f81d31d72296c6e18a8515123ba468288b31f8a2a7454f8a9b1afa35945e280b715f62f845ee8ac90e66077464e860b0c963f4a7e7cfcf02a1341625c83651a09403e5a7900e97b7327c57489eb18b2323c4908cc11dd227046e09009147e30e44dc8bdb15ea402c76a8b37166a03bc6f68bdd13be3d5457d4a35993e31646478ee9146a2c647f84a35946a30e464f8c59191e24845748ee91382370451f89b91fe22cd457a4a35993e31646478ee920122c647f84a3f9e3e34b40878ff49dd334b47748f73187228fc51a8fd11ffa3f146968ee91ee630e47da8aaf1912400c0fd8f1f181a37040878ebd12c2331c5ef8619072e310c7988d29187a2e1c3f388b3153e2a6c6e18d0f189e2a8c5668acf2002319478a8fb5155e34b47748f73187228d430c8397188637047e88ffd021e3cc46878c4f200231945678acd1f8a322480181fb1e3e303475e8961198e2f7c6948c3d170e1f9c45985811d2628843188fdf073e32744f58cf49fbf3f7c4088fe919593c5675c8a5b1e2a27ac5dd864b19ea327278acc8d04a22fdc6118fcb1e2a28843188b02947f074c2ab8c9a9607351c27e8ec69e2b12b46be89d11a193f2e25c83651fb132b66be8d650b96183c7ec4cf585121a846be8cf719e92f7e58d8aa09fa328d46968ee91ee630e47da8aaf1912400c4908c0d1e3e25847e88a73198e2d3c7998ed713ea31945ef8c9a9fa33ed45578c892006248430c839718863c7c7988ebd1fa23ed45578c89159a2b3c7ee8fe29fa3313c6878dc303a6155c64d4f339f6a2abc18287490a023cca6d0d0011b413ba651a8dc11e3e3ed45578d2d14da299c0588ffd13ce3ba461c8fd1195a248475e8fcb1c56155c5a781d31dae370c3a48d0f189e)) (q (ReplayFast.packedGroup 6 0x1ab44909002a073279c444858d1cee340c8014cc98926332464a8f34a06f160c1e489e91a1e34446e2849313620cdc5418fed1f9232743b98daf0d5a3d1c65a50358f6a35846bd90339cfe022276ecac91ba139065c38b1b1a1e18641cb8c4f14da29cc53a8a7715462a9c5f28aff1862326c61c8f7318c63fac7c7900b133613dc577894100a638dc2c18ea51762301460e8c1f1b06300469c8c831e3626c45248a211cda39ac5bc8b771b4a34fa789cf1317cd3dfe0478a449f072f0c5f98e1d1b86343c1cb8ebb18de1eec69f84f5187d338e5a989e5143e26ec6718a671ee63fac4cd8f8313362d4c4f28b1b164e263447680fb11763dfc42581231cea39047228e4d1c6e1a9c4d48daf112e22143b08edc99c72d4c4f28a1f13760e5c6218f3114d2338c4cd8f8313362d4c4f28b1b164e263447680fb11763dfc42581231cea39047228e4d1c6e1a9c4d48daf112e22143b08edc965b2d4c4f28b1b164e26444c681fb024e23b407d8ed3197622ec4d4885b0d6e3c1c8118a09167e27746f04f839112163473a8f829dbb01f45068edd1a2e2cb469250059636370c6878397188629b45398a7514ee2a945538be515fe30c464d8c3918a2318c7b989e516a63e3c7f58aef2016266c27b86a71282014c7a48e751c6e3a9460e8c1f200a33944768b8118822f0c45d8ba31b063aec6338f4aa0633f546278c1117c940be10a875714b6301c6008013103e351c16d8db29b07207c4bc8d829f7f17bc7df502d82ca3892805c9e91336041427b8dae9f8b27a44cd8fc4a04b3ecc805902494f3231c58c88cf1ef53cce52d847f0c623ccc6a34da193ce2d3c7d788ed012e222473a8ed09a832dac78d49b1970e26c2805ca39190e302c6188c2b17ce306c7c7900b1fd635fc6238aef0792268458c89b5190a35040878d01118e36844f382150b06296c23f8d47002630046038b8318520dbc7d78ba312ee29e26d0ca21119e3dec2c68681162d35066438c0b186230ac5f38c1b1f1e402c7f58d7f188e2bbc1e48b19136a28e458089e516a635046438c0b186230ac5f38c1b1f1e402c7f5810f1afd350668088c7201a30a41be82fd1a8228844678f7b111239d473b8da0a0572794091847b1b4140a677e8b3e9a83296c23f855d1a8e1a144c08e551f923fb45ff8bb713662b1c71249b3934220dc2948bb1178a3f4a7e4c9491f913f9e37380faa017321c6bf8c4715de302c6428cf91602402c5a78b491a0230a41be858313d217541e489a1136a313c7f3837d079226d46278b191342250471b85d51c7226cc3218e491972160c4da80b71a821dcc3408f789a83190c3408e4b0b063de44728d409fcf36bc6b087730f6a3de2805cc871816311c67c8b0113d217544d08b27131a2bbc6bf8c85136a313c58c89f920160f245418fe6a01734046708daf110a1d845ed82d713c2283458b4d4199621ccc6a04ce18d4e2fa473b8f749fcf160c4f485d5134226d47f387731ef2338458c900b00a533863da8d609fcf160c4f485d513422c644d989b51b5e190c4a080531c92392c71c8ea5197203ec05b80a7119e07546588d411ef1402e752900a9a83045c6a54cf993d217544d08b27163227e467c8cbb024639d471b86a71b5e1d845068d1699f32d4c4f485d51342263458c89af17d236bc3728ed1109639d4722888920412fa658c89af0c86014c7228ea5204140966439024936326c478d50279d8e26c61618ec29dd72c24629809f1dd540968128a6715fe30ac7a18c30a04b3ecc60d8c471ea235547c78aef204a26c46238c1b1aaa3e3c5778b1b14723d4452e9027188e306c6aa8f8f15de3d447ea8be90aba288467c89e7169e34c416b8eaf0bf23b4a67ccccb181630c25f4ca3914ba3f546428ba5201a30a417e8be913ce2d3c3ab8b1b1a6220547d682d71f5e22ec7578ba319f23b4c4c985f914412fa66658c0b1861409e8088ba514fe409c10a858313ce1d5c6428fd5189e311c51c88151f5a405c7d788bb18522e8c67c8b831326301c510868d066e1d0c70d8bff1cbe2fa447783dd176e335c563806703b9409e6658c0b186126c668080b11ea140967f59025136234044cd89e9163628e452e8fd509ee3704353894100a639d471b8ea514fe29ec8138d41149a26c46808b1b09ee266c6e080531d4a30146148b81045e250471b8bb10d4e39d43218e4b1c8e04144f4898d190a3f546278a39176a124c8088b531da23b4c67288ed04822f2c5e188bb13a23b6c7f38d8b059e1e245f98bff1c3633826a0c6811441409e58d8c0518522e0417e822f1c6e3f548138b5314123b4a813d0111e361a3419b8e1b17fe38745f99027198a0bf45d88c85188e28e46a08d0d17461f6c6d48fed19f20f445db8cd7158e0772813c681144140966658c0b1861407e2c18a5b08fe15746a38013034e300480f8c20a047281c769502181f623b445d89a8a03f05940128ab0a03b039c7674adf9cea222407d4f7994423e142498f791e352c463498b1103b93dfe4f48cbb1da226a43728f7f0aa536665f98b811b3e2de45ce8c531c4e3314734809106521b446cc8adf1d9540165a98ed3101e33927f3cbbb09523f9a6a0cbb1189e2f0c0d18be91b3e2bcc5bc8c6f105a314a670ccc505fa2ec458d8c85189e311c51c8ce511da2f0c45d8ba319f239b46d48b7907a2) (ReplayFast.packedGroup 6 0x319c81fcc490aad28e65d28619147240946e18d0f206240fc73589b5189e325c53b8a75135e0e5c6218c490aae326c61c8a7318c62f9c7c78aef0eae2f946188acf159a2aa45518a5b136628845e48fad16822d3c5a98b4919be314460e8c1f0b060854603833718463004482801312f2351c7658bbb0c962f4c6b38c9d1ca62e8c4168d0d1d763a043fd80891af93eb64d08b1b01f616343408b16a03f2f9c74d89b5135e326c6278c3914e6318a729ccc51b520aa47294ee593ca3b4a729ce53198a397c6d48ac31dc926ce3ab89a114b62c6c23f855d1a8e1a144c08bff136632345638bb11e6a38dc7e486e71746343264bca7714ea26bc1cb8c431892155c64d8c3914e6318c5f38f8f15de2aa45538aa51546233c64b4e6b8c320e5c6218c490aae40946e18d0f1d362e9451c903f0c320e5c6218c490aae2c6c8128dc31a1e40c46888dc51cd6337c5a789e7203e3eb44f38b4f16b22c6c593899114da29cc53a8a7717ca2bfc7c78c3119362bbc61c8c631a62205416b847b0f22405c7578f0b183a2cfc811902e9f5b313c4678f7b03f622247888e771dae3adc3a48ca4a03f18641cb8c43189240946e18d0f206239ac66f89e7169e2d6481f855716362c9c4c88a391882407c5368a7314ea29dc5518aa5154e2aa457f8f8f19362bbc61c8c971f5a318a80fcc4f1e76326c6188c391d16407c628900d205640e42ae875714b640346d08c1d174622ec17e89931d7540e677e8f7b167e40e44444c838aba296c41689929fe72b1c7124e9b98ce313c4dd8c9b18723c4a633ca6d18763dca817cc51170640ba81cce752045407e3ab901e9cd740fc30c8397188639ac08780b11e6139ae51c903f14b618641cb8c431892155c58d90251b86343c6278a6d14e629d453b8aa3154a2aa45668acf17ca2bfc7c78c3119362bbc61c875718c639ac53b8a751f1e2bbc3ab8397188631242ab8c9b17ca2b3c5668aa9154e2a945518a9914b62c6c6e18d0f1786325c1af87431d7634fc81c8f4918a22dcc5c38583042a3b1c633868d066e004c4bc878302ee2fcc74d8c551a8e2bcc1ee88c91b2e374422184b51fe539ae7358757193630c452d8d0f072e157423f8d470d0a26040098bfd17fe30042948ac71e6a252415b8fc91e3636e45d18c51193a34344f28b531e92028c4448ea5183a39d44168ed11d76025c6fd4e6b944239ac58d89e516a633944448e750bf23b4a735cc51170e160c10a8ec70d1a0cdc6118c0102ee3314482801312f2351c5dd864b193a028c73580a30fb601b41058d0d07b6392c6ac815d1ad939ae75d8e6b132e320c5d68c1f09b630141ed82891ab1320e0518cc51d96359c64183db0b1a3ac46b78bb31cbe2e8c4168c1d0eaa0a246ac4e6b97e62f946188acf159a2a9c5518b1b1cd6307c602858d0d022c5a735cecb1ace2c6c641858d0dce2c5c7358bb11a7e21bc5794e8f963627945a980fb111239d42fc8ed29d1739b47ca8a7114de3a2a736ca6b14d23a2e7c78aee9e6f160c4d84c83980a343460e8ba3055236a26fdc06d1bf540e65f28c31159e2b345538aa5183a307c17e8b81105a366c74d83e70cfa119c6d48cd11d960aa46b34e9b954e2a8c5f98e2500ce2bca6cdc82d07ba0f446cd8da91d360f0264bcbc30eae296c6e18d0f072e310c620855d08fe351c64b86851302004c3dd8c5517fe31ac75d85290ece2b1c6cb8d8d15763cd281fc619072e310c6248557163626348128dc31a1e40c451c903f136a26bc4d08c9b189e30e45398a7514ee2a8c5528aa71552318c5f38feb1f1e17544f48aef207218641cb8c431892155c81f8c9b204a370c68789b5189e2f944d78c3914e6318c5f38feb19f2314453b8a751f1e2bbc2c185d518622b3c5548aa7154a2a8c4d089c11636263451c8b8719062e1c2c18b1b13621a3419b8c0117fe31546c18c1f16923cdc2c680fb11da2f0c5d188bb1e963aea641ca21119e273407d8d0d16922e8c60e8c1f1b06300469c8c831d1630547368da916f22ddc55d8e8f1566255c6d28ee71a7e2f047359004a073337c5a78ce1207236bc07d88ed110a1dcc5e18ba311762f6c64e8ebb05ae23bc6cd8f371d2201fa802c6b7135127362c68d031399319e6008c671e3629345248d9a9e6f27a46818b171ac22ec479b503f8c320e5c6218c490aae2c6c593898d204a370c6879031207e18641cb8c431892155c8128dc31472401472089bb193630e47898feb174a266c4f48397188631242ab8c9b1872370c6718c431b8629ac5348f8f15de40d42c1899b13d22c6c24989b1066e308c6008401138a1ab40fd8de11ac236bc5d88bbb0ee6327407e8fed1b1e2e8c5e18d0c938b343c6888dc51d6e25e452e89fb13fa27145b98a991e22410425184b51dba3772820cb871d962f4c820899b13d2340c6b0864f194941061518d630c9e329281acc4113d2266c4fd89fd119e40d2671cf9514e229bc7c78aef206e31044cd89fb13fa233c81a50058c320e5c6218c490aae40946e18d0f200a313c1cb8c431892155c64d8c391e7631445d28ce2a07f337c5ac8b4f13ce40fc5368a7315fe326c61c8f7318c63fac4cd8ba0a07f313c4dd8c9b18723c4c7f58561133640e407d88ed117640f46d788850ec22f6c16b8b17141a278281ec9e70c861a9c7228e771e1e26a281dc9e72007))) (q (q (ReplayFast.packedGroup 6 0x3d2c6e18d0f189e2a646888dc51d6e326c5f28c31159a32f45538aa5174a268c30c839717761c5c8398c510b062e1c78d8c0112f241ac5988b49183e3b2c5e98cf508122eec4d18b27073e396c6528c9d13ae284c3508d171196037a67aca2109be233c67a506b8e2e370c6878c4f19362f9430c8ba5154a2a9c6888acd197a30c46e28eb720e631442c18f1b066e1d5c8354f4b9e96314410a85831e3630040098d47151a41e2825ccdf16b22d3c4f38d3105ae40a462882150b06412c6208cb51842300440f8db3065e34c43c88ea5023a20545a78d0f1a22371430c906d196a308419b8c2320ea356482c4e079c0e34ce3078d329f733ee4759cd4720af004c5fb8c011842059482b4fb99776329450987491f723acc7eb507193ce2d3c5ac8f1120523f5c3a48ca4a0972c6c4d1904a996b32240b28cb49ab3343c1cb80fd0ece327475d80a31ab140a616b8eaf197640a283ccb1b1b86343c6278d111b8a3adc5f28c31154e2a8c51c89a320f2160c78d8c0112f20cdc72e8cc5186e1a345f98c23170e2c6c6e18d0f0c320e5c6218c490aae28e44d1907120f62d2460e8c1f1d9615a45278b7916ee41d4686858d162e2ec46d28f6ca0f72c6c4d180fb0b1a0d2458b50799442137c46783cf1bc633d457d8ca4a0eb2e8c3ed9074a0e32f0c4a790590ece3aea7a5cb1b0eae370c687839718862d4c7478f49188230742ae82fd20ee23b44d980fb17463aec7a5876720e141de58d89a30b1a0d2458b4f4b9786253c75d882d1e9533d658d8b170b1a0a8c68689d11af941ae58d8d0f1a22371475b89a30c3241ac5dd8d0f072e0e7c6528c9d14261a8467a88ed13662e8c83acebb0ece397a839cbbb16361d5c6e18d0f072e310c5a98e8f1e92310460e839f05fa329464e8a130d4233d447689b301f62e8c75d8bc30ece3d2c838ce730da141be6368a38a0db2f0c24d82b50fb63aea835ca2109be233c58b858d01f53a3e4678e8e9d932d3c4f68ed09557284c2c080de9ddf39dc6f34d5980da3562773c0a305123562527cc531612293c4168abf20b221447734e5b96e611fc310839f180e160c346833718022a5c61b8e5b1dde15a45558ec8a0d330040098faf8eae351a828d0511f65403e0ab8b83204d41465bf8c97990e3d4458d8a39134602c46808c9705ae0d2458b4c979a623044665502996362c9c4c882d708f63abc811902896ff2dfc64b905d1b85325e6bf8b7e99c303f46dc5053963e26944da894120a6169471c505d9a1e18641cb8c431892155c80f8feb13d2326c61c8b1f147226944e089b51ec2175482e8a39135e343c30c8397188631242ab901f1fd6326c61c89c11ec227a42ea89b5189e29dc53a8f8f15de332c8218c510b062aa45538aa5154640c46188b1f131a26942498ce10b0618641cb8c431892155c64d8c391ec228e45c38be91e6e415460f84330e820cdc4128b4917fa325c4a0805320a238dc7528d3f1762403c07d4c9793b634ac64e4ce199be2d3c6708d611b5e2eec4428c9717463eba82eca21193f137c64f8ead00a534ae07e8d2a97d32e1c4d88c011b053f4e58f89a51fa635844a08e370e7a38e2821c9e9163e2c9c4d289f90baa2d4c8218b53131a1a9c5f48e751975410e6d786e50ec23b4482190679c6e048a7e9cb1f134a06bc4b98fd296ff2dfc6e18d0f0c320e5c6218c490aae407c7f59067137618641cb8c431892155c64d8c3918c64174714506796fe18641cb8c43189228e46e18d0f189e29b457f8557193630e46318f611b86343c2ab901f1fd62c6c4d1900b12820d2471b506589be28044fd89a31c6231b44344eb39d660b5a831c9a31d5a24c450b86caa0bb28e482e8ba51472268c4f4887b1ac141867ba9020a0bf32ec810505d9636268c4a083491c6d416e1828501196141662008d8d192a415e0128dd6a0ab320466d8c15004a3a5a829c6430d4e39dc69d8cb099ff137c4d18a1719fd41464d1800f164638da4edc9e901e2276a827c68d1f5a4122826c9e9102a10ac7664b7f990e2dfc8208feb209a30c46438c0aa09b28e476e8ccaa097137c58b50499802377a823cd9f1b4a15bc6375045990e302a821c9e91ac236bc19186e51bfe34547684edd93462c6c8058941069238da820cc871aa927167568dfe9c831ab44d28e40a06b3b9c6d44ce38d5a2c7c4d285d513d23784720cded0faa3582802c99f0472272a532c0211fb1395e4c08bf30d0a395c6d28a651b3d2ace5c38c149b4327ac65e87e71f9612b46d04ed993d213e460b89df1db1264e4f48cbd0fce193c7e58da1941e13e281ccb47207129165dd84a918ca291464e4ce98af633a281cc89719f940ae10c828f1f1540be73d8ffca02f1ce43638e3c939f27a45dd84a9139d3a064a08b39166a1a0471b4c9795522a945cf8773193a03f473981511b712ce63538e7512822c9c7688ed3038e28145048e7d167238da812c7390d8e3e2a51cc619072e310c51c9025189229b45398c969ab727a45dd84a918ca32743b986a11ab5359e60e8c1f1dd739446628eea9ed7037403a8f6a9f5b2b2454b4cc38162330a4d9c0fb117623b264bc55718763d827c0c9e9024625047c05025a04a370c68786191472313c1cb8c431892155c64d8c391e893e861b78fa11e1d344e806869113ca0dbc65d8d131d9d39ae2c18ec698cf) (ReplayFast.packedGroup 6 0x349c5679045189e2c6c4da8c490aae3a6c7f589bb206228e44d18b0d13d232cc6938acf208a313c79d8619072e310c6248557193628e47e98c5113d218641cb8c431a4e2b3c8228c4f163640c46438a39134631b42518b7f170e18641cb8c431a4e2b3c8228c4f1892155c64d8c39136a3a6c7458a39134627ec4fe9055174a002c765887b17a640cc6b04cb399be158481e8cb29fa727a44dd8f78a08b343c6e19045190e3f5451c8a6720a63f4c68089e7169e302c6188def1f993f4e6878dc320823f4c7f5810f20893f4e7e98d0f1b86311c60d90411f1e2bbc8228a6720863f347a18c309fa741147e98a389823302c5805053a0a638a27e9c9e91a1e370c5338fd3206a3d0c61850459a1e370c82090451fd628e44d18fb31636304416b8349162d30466438d7f1ea202c46808d311822332a816cb730d1a308c54b8401158e40b46a450459a1e370c7d98a39208a30c476e8ccaa06740cc6b14d4f976603f46a78c9c9ce70f245388a83151239ca693cd270c320e5c6218c490aae28846e18d0f14e6313c64d8c39136a270c79e8619072e310c6248d271442370c68790310aae407c8318feb14e6313c51c810f19be2d3c58d8c6d134604f4764834914713b267428ead162e1a5c3c8858d1e823f5c0b580fa9a272d4c58d898d027a344c4d988ed1d9a26a404b8ec910b5418e4f48d271442370c6878619072e310c6248557203e418a659c87b092a3582831c619072e310c6248a731b86343c62790311472418c51c8c6d0c320e5c6218c490aae29cc6e18d0f189e326c61c8f3b136a268c4e18cb3193630e44da89c31e7a270c7bc4cb398a23cf458d8b7f14e229bc7c78aef174a40da831ccdf18da268c6219063133232ca6a7c0f10ee6276c6a78e4b0c8540f65a780531d4a26cc81e88ec996721ec24a8f411ac239fc34b506393f631b4500834920c52dfe620823909be2dfa7bccb1b1346219c43d8ea300a63582764ce751d9128866938a211ef2279c0878d009ef3288451c8d27190e3de46058c311856043c6808e291faa2d3c6f7cb1f134608644818df11bde39dc82d8ed69ef3349c6438a671f9a302c6185053982230aa583cb1b1bc128866438d2714de29c45108d271e3a2c1c8218d27190e299c7e68c0b186128865778f8f17ce30446155043990e302c6188c2b14ce40d47148c87181628e48218b011faa27a458f8c9f1442124c2c183c92062268c5388a831512414c5418fd50b062c7c1e4903113463de44ed8941069238da829cd01169e414c4ed8d6119663e145dd8e739ce619dc0a889ad1b71327e4d18c9e960f31b451c503598563f342ea8e289fa7299c7e98fcd1e8630c264bc9a3192d397650b8dfc9a97279c7ba506981fa08cc2548db89b932e8c7e44eb388fe3aca532cff916a23b5c69d8a64a0bb255c4458e24a0a32bfc61d8c62a09730746184d279a4e40c430c8397188631242ab901f2096414482e8dc9189e27f45008f3b1e623cbc787c619072e310c6438a391d2631046248557193633fc6e18a591862155c64d871f1242049c5d280b119be2d3c4f38bdb1e1e025c442815d183a3b24628900f20d22eec1cf8d4b193932965098d5793d6355a6e4cba50c320e5c6218c490aae326c8288a391a4e40c45368c391ec22c6c4908dc90c32414451c89a3072e310c62485571a4e40c4643901f20962a8c5538be5186229b464d8c391ec23a4c620905d0aba31b43ab8ca518a2160c5d28b871e6e0cdc3468bf31cb9372666f8d3118c63fc457f4f6f8a622e6c6ce4e5d9cba331458d81fb072e37847b78bb115e637245e1856f0a622d246868c1d183e2e8c7e49034994b1d5c2ae8b1b024e07ec1cb89e516a630346f08f6f174e2ec45d28dc991da03ec4d98ba317863aec579876717e6372282ed031190e370c30c8397188631242ab901f0d5a3fac82e8ca52062321c6e18619072e310c6248557203e412c51c89a30d5a29b462789bb1e763cbc7498c4113b632744f4855712421ab458380fd193627a45968c510926160c79b833718463fb45d1849303f61ab45d28d611a1a2eec5e19058960f337c2b08b0717b5329657f8c9b18723d848058c62965b2e945964d279a1e370c6938fb2992f08e46b04d279a1e370c82090511a4e3fac6bf8c969a4f343c6e18c870d5a402c6658c0b18612a6e4da8e391bde11ec54d8ed6a0a341446938ba51949349e8288d0f1b8635fa652ca39136a2f5c6278dc51d6e2b3465e8b1f13f2268c59389031be637bc6938ca49d4734547528ea3131a2d4c82f4d279d6a284c4f5858115f6349c06f5067a0ce32ea67fc2150aba314467f8c409f7331442c18fb899ff279467f4b7f9e823a1434b5051a0a2370c6878619072e310c6248557203e2dfc825c619072e310c7368f31189e29d453b906f9f1e2bba5bfcb7f20de1d5c5d290511b86343c8188d111b8a18641cb8c431892155c51c89a320963cec7888f3119863cbc64d8eb714b2337c58d8b4f20e2314410a85831f72310446783cf20ca3f9a825cb7f20de1d5c5d290511b86343c8188d111b8a18641cb8c431892155c51c8c4f14da2b345f28aff197a326c61c8c631ec22c6c8258dc31a1e313c6888dc51d6e2b3465e8f4b13d632927a5cdc31a1e313c30c8397188631242ab8c9b17ca30c45668cbd154e2a943ab8ba51472)) (q (ReplayFast.packedGroup 6 0x403e4c78e6d199630c458d8991201e370c52e89c114d6310c62485571862266c6f58e4f19363074756864318a208ec5d889cf1e6e3eec3468a7f1c362ffc7f98b10a01f321c6054be997d22d248078d7f0baa326c6e18c511be62e1c2008c6b184637a26f9cdf30baa27e44cd8b2713d236043568daf0ec228346fe4d818baa27e45a4899b16362c9c4f48caf1956360465584b11762343c4fc8b4916362c9c4c686431282014c71c8ea5136603ec5e180b703aa31e45068ebb184e345c22781650ec20ac47238d8a9b03273c6d787730ec232745d88a0d184e37fc0b288271d4a362c5e180fa9be738dc58b89410dce37cc6b080a701f5403e624855715fe318c64d8c389bd3360c1ae89b097d3332c6188c9b17d23142808cfeb09ee26bc6068c431636266c8058c491282014c71b8ea5176230148088feb163613dc80580531d4a30144cd89411c6e2ec46218c490aae326c4d78e9b1bd2370c807900b0d5a32ac2b3898f14da39b46458a44a01f3f346188be918a1404666f90111ea230a4736900f1802207c5c68a5d0d1a2ffc70d849314d629fc6c08b11109a34d45478bb701fa40b25f4cc1d183e08ec5f44a4594da29ec53f8d0f163613dc80580531d4a30144cd89411c6e2ec43218e490d5a32ac2588caf184e252415b81a31f0e32e462d8d3f148a3eec5808c1d183e2e048188b5719ba163c3ad8b9b0a62362c7ba8da2a06323b467289b317462f0c6cc8eba9eeb3a7405e4fbb856e124c4d8816518e529163218e4b0d5a323c2548a45051232726f4ca99188e306c6428c871f1e40447a88c2915de2dcc2c18b8713622974117868d1846300453f8e1b17fe25e45888ecb151e2b1c8278e2515ba239c51cc165056e3762606cc43181a310c51c8de918863eec7ba8dc3189240c46218c490aae2f9c6938c311f02049c73a8cab137a2d4c5d28b1b111203ec5e188ed174626cc2b386a7188631242ab89911d3632bc4d7900b1e92326c60f8c1d18ce30e46458ebf1ee63aec6df8a6b14d229ec53f8d0715de31f417e87671a7e0a046cc8c26937b318c64d8c389f032f9c7c089bd13aa2d4c58d8cbb13ca3b4c6278991174a26bc64d8c1f183a30e475f8f731b7e29ac5348a7b14fe341c5778b8116a6279476882410dca2e9c7698bcb19762c6c47680fb13662e8c4e88bc3208a27746b68b1b132226345a98bb513aa391c5038e031dfa23c43368eda9adb35b40718d3ea08b2f0c5e5898d208a391c6b680e31a7d411658d8a091bc526f66318c9b187140c666f8d54947331242ab8fc11c562e947148feb206228e2606cc0d188626f45f38c43208231246208557208a28e2606ce291f66310462485571f8238ac7f58c0d13ca266c7408cee981b318c64d8c38a08b2c6c5a990451cea22244678ce4a08b2d4c4f285f91da526f64c78feb132233e44de8b5313ca2c6c4cd9045199630347698c310dca32cc6a98deb18163ab464381bb188126f65a9899b1966402a818c9e5020a266c6d786a7128239d46598b31166a38dc828c9e513aa28245068ee3038e345a659c9e5167141866058c4919bd40fe81f8a38961b364c42e8d8c9473318c64d8c389b332e041e88d9907ce36a2627c99107b616343738a0714123c0458b89dd167d35b61408cfb08020b3c7348bf318a62de46cf4e47976a391c7258edb9db62eec2548d6d193937a64c78feb19f237a47c08feaa08b212c73a86a72016393a6f4c9911cea3abc6f486a71fd62e947e24f8193ca2d4c7698ba513362c6c7c08a091c6d349e5a989e51856332c5f38feb09ee266c7e28b1b1f021a9c71b8e7514123b4a7bacc871ee93eee6878dc31f66343c6e18c871ee93bae6aa8ccb09ee3faa7bacf75181630c27bacba516a627946aa8ccb1fd6266c7e28b1b1f021a9c71b8e7514123b4a80ec9e71e7630c45c18b8b183a3cb41b7901c97b7279c5ed8f75175a3bac60e4fb1934a2c7c7d850079432401a587c4b1161e33745658fba950b11fc52d8a851a8d36564fa8d3b1b2a3b5a775cb831dd60cdc8134e4195f613e27c9cb451f253f7e2e58fde93e727cc4d18b1f076a39046f04c2d985a15a274dcba51d36349c5679045189e18641cb8c431892155c64d8c391e8a2d3c58d89e71472268c4dd8b0d20c20d2451c50619c6e11ec37386b720c13a6e8228d270c320e5c6218acf189e26d462485571d3632cc7f590512062043c66f4cb3a0a2349c5679045189e18641cb8c43136a31242ab8e9b193630e47459031190e28e45868cb318723d145d289e91b86268c79d8a01137a26ec4fe8c431636327c6208d4f207a2e9461c89a31e763de481b8c50a07b337c81e907713b635846288c9d1776160c2498e72996731b451c4f7993d226ec7bc8f449f432d147d05051a08a18641cb8c431a4e2b3c6278c490aae26ec4da905119663d047975077969e279c5ac8b1b164e41dc80688ed136626a442d8e451cea3c1c8118e029e8318641cb8c431472349c8229031159e313c6438b1b134631b47a08d27159e411462789fd1a2240c430c8397188626d462485571d36326c61c8e8b1376280479d8f0f1e221d5c51c8c6d190e33fc52c89a31b8a3adc5d28cc319be40a47dc4f419882137c7568931079e3d02814cb4f13ce2d6483b90291a2532ce8228d270c320e5c6218acf189e3cbc30c83971886) (ReplayFast.packedGroup 6 0x3fbc61a8e9b195e309c6e38bbf1b3207ec5f28c31190a3bdc59b8f251a2232245678acd1b413c966978c3f0aae326c61987b711163b0c640868b1b46110c3ad8c4d183a253c7b7c977056939be6888c89159e2b3461c8c9b0aae34bc07f8da099e329cc5368cf11a2232245678acd14e629b403a80dd15fe318c61c8c9b0aae34bc07f8da099e33d8461c8c9b0aae34bc07f8bde996f32dc55d8d84986736640938be514e629b461c8c511ec22d4c5624bdf9a2232245678acd1b41312e7498f60968f283c6cc8b470aae34bc34080ff18962cf477b4c4b941e36640938be501fe3bdc59b8ac518a2312c6948d9903f62f945398a6d18a230f45ef8b0a9897326c6268c4b0aad2d1e6cc812717ca30c464d8c1d18a22d1c4f884511da52b164f88ed297bf3d844bb835f0ec9366e6698d111a5230d474d8caf184e371c64490011b32049c5678acd154e2a8c53b8a7514e629b470f8aef16d21a342718f8f104a37cc5798c391762326c2ab8d2f1b363fe45cd8d9d16f63fd46328bdf187a222c7618ac51b45366e6888d991ebe31927f7cdc71b3232145398a6d1fde344453a8a771b3620945b48c331b8e280c678868d191236645678acd1cde3fe47b2902b1edd3fbe6978d370aae268c1a48c9b18723d8458d8de0a0571a0409389e50bf23b4c59b8b351d773bdc7eec9df1bc1366e6888c331b8e280c678868d191236640938acf159a2a9c5518a7714ea2bcc5d88b95039639c46cd8e6f1ff22e6c7b28d9d164a3dbc4f285f91da6378459b89df1ded366e6888a7714ea280c6e38aa3154e2bcc5ca81cb1ce22ec4678868d191236646428acf159a34bc69b85571346326c6cd8ff9173636745928de09b3736645f28b5f1e9e2f2c15c8bf518a133c65538aa31c322fcc5ca8af29cdf34445af8c351d3632bc6138c891b320ce45f28c31190a2b3c5668aa7154a29dc53a87690bb639bc6848eb90aae310c64d8c391be626445f18aef12921a0477b8a1517b22f744438da719e22d045a5860d183a307c6cd8c4c9cdf061c7a74c339a2232246198d091b8e34bc6cc8acf159a29cc5368e6f1fba26e461c8e931ec139be6888dc719123aec7374c339b3224846198acf159a29cc536855719be326c7ee8ab118723d82532cc3314e629b42ab8cdf14ca326c61c902a9edf34a45398a6d187a3d846cc8be518a2326c7b785569cdf334c6cc892114e629b47b08c39137239bc7f78fe31e4939be6698a7314da08647374ebb9b3224846198ab119be3dbe6978e931a112ac609e8fd69cdf0a3c7924a659b3224845678acd14c92fd610a8583184129964f38a649b8f2f246888c89200236643f38c85159e2b346e38bbb08fe0e7c6328fcb13d6283c27c8fcf01be281c5ee86a117b22bb4704860f1d71371e6948cd31d3632bc6cc81fb159e2b345538aa314ee29d45398a6d1b8e34442ae8e9b186a32bc5678acd17ea2ec43ab8f87184e400415b89491f86363420082cf017a399c5fb8e6f17e63a746a38a8d15622a9c5518a7314da2e6c7b78b7b1b0a368c6d987111d752ac67fc8f5f18c9371e70f8aef16d2371c34684e31f1e20945798bb1117a2ac47c38fc31be630e464d8de90aae3fe46248b9b1ede310c5bd8b251f2e368c7fa8c3d08863dac5a989b3189937a668890011b323d7c6324df397ce29cc5368ffa9b3334445678acd197a322275dcabf0ad13d7e5078b5f1ebd3f0e6889001159e2b345e5858f1ff231945af8a0f1ded2fd674d8caf186a2fd415b8c26994b206c6524bf5954e2a8c5fa8af2999331bc5794e8997ce41846188c2a9b07322c62c85669e732e1c6168eca9483332c6158be71322043c52049b7935e26dc6158fcd17ce02c45204aaf963630127a8ca5b14b23ae46bfcd7f190e3d42688cd11155e3a6c62d8cae97af29cc6698a6d1ec5343e4b08cd39a52334a688cd111a1e370c5eb8fd59e723f525f4cac714ba29ac70d8bff0d2607742d78bb69a872b8c6a14a3995323cdc5b98a5d0d1a308c2c18a6d151e2b1c8278e2502fe2b6c51c4d419a822fa46068c43199630c48308c431fd6360c4c78991199630c44e08c4313362c6c6f58c0b1d5a321c3408c409b073fcc6218c490aae332c618899b16363a6c6578c0b1936307460f8c8718a22e0411d8d8318823a246008d391e363eac5248da915761a046f08cab184d3fce5a48c490aae332c6188b1b1816326c6438c391882318c57f85d5139a233c07d500f9c9e190a6a0cbe91fd630346218b1b1336402c4a08e371a823fac58d84f72016014c752899b128238dc62186ad195612c44d789e9201e2c6c6028e370ace310c74d8a6d1cda322c7f98cc9170e2dcc52e8a6d15322c9c6578b3116ae28346138d1713ae316c6448cdd11163da4600904f12f23f0a664ccc9045e160c5368bb116363a6c65788ed19ca26cc5d18bc30d0231dc6878ebb0346309c69f83dd16de23146cc4cc99852321c3408c409fe72c6c71b8c431822321c3408c40a01f3d44643868118813506680868118813a265c38c1d183e08ec6c18e89180235025f4d011181a310c6658c3120c2310c624855719963fac4cd8b1b13d23a6c5f48c431892155c665900f16923fcc6e1898f1cda27044cd8b1b132237ac7278c9b1d4a190c62889cf1e6e1a3461184011cda2e9407d8bc319913fce6188c871815))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40045398a6d15e640944f4899b1b321ab46b04af39a22193c6324bf99a2240045fc8c64990b2d546cc8339159e2b345af82b91b4e35d45188bdd17b228a46e3c9e5172128de58d8de097232c9c0938ed31dc62cdc59881c71dee265c6fe4bf99a222fe46448d9917ca2b3c5668b9118a23f2c6c04b919a2232245c88a13146d2e466888acd159e32247e58a7717f230e46f9899114ea2f8c577821517221d5c2c18da11b8e2eec2f78c8515e6344453b8bf9187237cc4c88a7517c62bbc5c88acd159e32247e58da11b8e2eec2f78c850b061d5c10a8aa9154a29cc82b8d4714b63d446788aed14ca03f479b8c091b712bce6978af314ca004c6008f1a990b1d5c10a8c8515522a947b2833718022ff40098af318063ae46708aec9b8f27ac6cc87e7141e13e2579cd990fce321469b8c4114b6351c5dd864b182e3f0e3508aec9723344453b8bf9187237cc4c88a7517c62bbc5c88bc3191236643f388b3190a2f945678acd01fe3f0c52d88291ff23f2c3ab845118a208546018f65188230045d280131a8e2eec32589eb1afa2bb4350873319ee3f627e1cd1101fe32246428fc31a222b345678c8917222bcc7fc8bf918722f0c5398a6d0a6218ec7b08a0f1a2229dc61c8df3132229d45f18b1b15de1d5c6448d9903f632145f28aa9154a28dc75c8c4318be31346e38bbb0bde2bb407e8db902a2308c7b28c51174a2d4c4d94dc79a2227ac6448d990fce09d45678acd1f9e2f745038a091b8e2f627e1cd37142628da6e3c781194d28de5668acf1f9627ac5938d990fce268c2c08aab1f9e0ac45ee8dfd16b62f625fccd11172232248008acf159a326c2ab8c6517f234245098a3701fe34bc5798ff90a62371a51bcd112002319464d855717f232245678acd1f9633c6688900118ca342450989eb1b321f9c2c084f897f3344461a8c9b0aae31245fc8cf118be296c74d900118ca2e445e18c89195e36643f38275159e2b345548aa5141e2d9c6138a371a5e068c7af8ef71f863fe42288f8f0aba2c8c65387810eae27ac5ec8d4717ba1a147e78bfd0bde41a45764f8f9a5229dc53a8e1f15de1a347c78b471be528de5b38a0f0fbe2f7e07f8ef697f334448008c651936155c6448acf159a11fc69780ff1b4133c66888cf1200231945c88bc31912366419c87e7159e2b345548aa314ee29d47e58bf91a2240046328c9b0aae2e442988d2f01fe2f7a5fccff917f23a340578c8d0b0234b45ec8829146e2f727f7c6811ebd2fe66888a5b2002319464d85571b322aa45518f5f0d020d245fc8d2e99e334448008c651936155c6248c4317222f0c6448d9911662b3c5668bb1026234bc5078f5f01fe3fe477b886f16c631345ec8fcb095a2f7406c8cf11af9355e1a48b2308ca2d9c6534e9197de351a5f8c55d0eae36345f88d469b3b3a4c6204b919a222e448008c65191236643f38c85159e2b345078d9d1d222eec3258fcb1aae34445668acf191203fc6d04d579882355c5764e919a22367461a8e9b195e309c8008c65141e280c5c88e911fde36640938be5190a2aa45518a7714ea29cc5368af71a2240046328a0f1fde366462f8ac51a2236745c88a5b1d2240046328be514ee29d422880ff1a5e155c64d8c3918a237cc5c5899117c62bbc6f482151802004c3ab8d46958b068c7ad4af7989231042ab80ff193630e46f9899117c62bbc57b8ef7166e2b14628888b171630543468e1917fe2e4c6258c8c9b3b34446948c351d3632bc613900118ca283c5c88e911fde366453b8a7508fe163c6ce8e91186a3a6c6578c270b1e15745c8847f056e36342008bf714b61d5c6a34d9d9c3e2bbc746868d1f1e02bc6f98c391936155c6248c5f16ce367477b8451168f30f45c586311d8936765548aa3176225f46464cdb9716336a5c8cd11186a3a6c6578c27200231945078a031d223fbc6448d99082232145f28acf159a3f2c6e38557193636046288b8b11162e4457b8d9d01fe34dc62085811346317c23283b89b3b34445668acf19123f2c4f58d990fce321427c8da10b0234da6c0ca0f13d61f9c09384510e7609047714dc79a222b345678c891f9627ac6cc87e71892342462f8581200e3f3c7ec4b9197ca29dc53a8c3918a237cc7cb863113222f8c3468c2315de386420082b71722364a748cd1119122b3c5668ff915e734448008c6513d632246cc87e7159e2b345948a0f1ebe20a457989eb1b321f9c5ad865b0e760ac44cb8dfc95e72f645ee8d9b8b160e4c39d4bf98aba1d5c5fc8c8c9fdf344464490011b321f9c5678acd15522a9c5518fef1b363fe46328a0f1ebe20a45d8834915e620944f58e91191a2eec40684f89b3734445cd8d9b186a3a6c6578c271b8e40045538aa5154631946c08b7b17162e146ce8b4706f2110c1ee8c551b2d3606688900118ca36045f98aa717362a8c6ce8b251b363fbc61a8e9b195e309c6e38bbf1b3207ec5f28c31190a29cc5368cf11cde3d847928bcb08a203fc6978c3f0aae326c6288c1519021a2c6d184430eb6313460e894f16923dba6c0cd11186a3a6c8008c65195e309c6e38d811796222c6198c9b0aae2f7c6974d819a22138c3468c351d3640046328b9b1b3632bc6138dc7182a368c221875b168d37a65f28bcb08a203fc6978557193630546284f25954e2e6c5518d9d164a2bcc5d88a0f1b36) (ReplayFast.packedGroup 6 0xb5c75a811d1e8e32c41c98a0f0e7541be5d2906e990b0b5c75a847b19122bac4f38b5914221cec1588b2916c627844e48e3aa0df3ed46448aeb13ce2d645518397188631242ab8c9b187212c476b8fe31daa2cdc599906901ee05740778aa517b2284439d88cb1c76272468b4c1b851e3f8a623cfb5188e306c820906e991b283c27c4e7194d629a473849d39f6a29c45378e7099e71d845068dfc9fe32c7c10c8ff09547323c7a38d109b3331446158be71b3239b47e64aa795fa38ac7364c359f6a4182609cffb1fd540966178b051be52f8e6878a19160a37ca7e5ca6f14d230ee61d8ffa9b2b19dc0a889ad177128965128cbd1911287e4c8898f143e0a3c10c8de69b3331446cc8c2b14e229bc5f3906ea0d33c4c7368aff18c6416e5388a6f20dd37c64818df09d5f049c7a38eaf20b6212a757ceaf1a2a1e4407789e7174a3b52757c1271e8e34543c8884b19623abc51580b720d22e947f14eaf974a049c68a87911e8e212c757906920b63f8a706cc2b17ce3faa7f2c99b1fd53abe4f381271e8e212c6588c891a2a3abc10c8fdb1fca2cdc59a8e0d13be37d2825d04b1855289e59b8a271d9d41a60938f47131e212c4c88e4e954b2b2c6488c88955333bc7f54f57943a34b46478d1094eb406c7ecca1d143e3f624f7c9ef05722d547694faf8aba3eba7c3ce1b17fe2b343be5047904a09f48234f8b9f163e1c5738f2d1a212a7e1408a9e97af32ec60e4a7792920adc74c4ccd975e3332785c7b71f753d4e50e8f529a4327ac6904d3d96be061c69e4fa193ce3e82782cb2b1e093bb65958eec935726ac7854a5793563c0277dca631df526b652b89ac959b295c5db49ff93fe2ef2574cf8b15d2309a62ccf8b18b2309a50ccae90acd28fe62c85669ca72e147294a9b93ea2a6a801c9e720052c0e4f28b0293e327c451f4c7b975231ea7b8cac91ee13a8e58d8ea2964317bc6124fcf93d63f3a7dfc0a31f7d33be4f48cee97cb27dc5f2503b8ac240ea80acb212029276e4cf89da9ebb28647ae500986ca40227aaca111ea93e4e4f38f92960f266c5834f7793da3dda793cbaf1e4d2b3e2f78cf698a71b1c6f64ffb9ff62f9a530ca6114c6314a7facdf30ace2f8462c50019b323f3464d8c509b3326bc64d8c5119953e2e6578e9b1f6b2e947da4a8b951615a261ecb5102be2f52669ce2b198e299c75e4fab97063eaa6bcc2a31af13ffe5a88ece9cbb2ca472e4d839d9e025c67e501ba0363ffc6c14f15a036322c6c18fa51e2a323a688d01b1b05413e80d904ea093406c8244d5b9ab634427b1ccd31ec5343e6328d109e8f3d1c6884e2d9a1e38b26e6d01b1b99398680d8e609d7b334c75e4d299a5230f2568d01b15a1376e80d8dda9bbf406c6ef4ddda0363772732d01b1cc9389e80d8e269b9f406c6e74b139a1e2c4a710d01b1c4137ce80d8c8a998f343c6634c89991234425fcd01b094929ce5a689ed1da52bce6888c651fee2b9a80dd01b15e532b64be8caca077266c5a7903a95e729b45798557193630e45398f6117f22bcc2ab8c9b187237cc7f58f8b133636645838b270d5a29cc53689e9201636bc631876115fe27e45068dfc95e7334c5fc8af31b3240044d18feb14e629b47fa834920013fd66f08b1b1fe940066888c8920022b3c5668a771a5e319407f8da094ef34448008c651a2229dc5eb8a7517f22bcc4c88d0715de3d5c2c18d091fd637cc61c8c49191236643f38acf159a2aa455289eb174a41a46888f57191236644908acf159a2d045c38d95137141a6813833717fa41a457686a11f9617bc50780de95e727a4579864f13362e946cc86ad1ac12bce688900118c9324e5a78afc97cb266c17c8d609f1729cc53684f70baa3e2a7abcd291a222fe48008f57187a37cc7f58c6513ee2f945dd899b1b321ab45398a6d1ac2272c63186c715fd2f966948d11200231947ab8c3d1be62fe47f5899b17ca314464d85571b321ab45398a6d192634a46888acf159a3a6c6448af31ff22f947ab8c511936155c6248c3d1be62fe47f5902517c5324e6978c93182637846318b1f15fd3d667ac8c5e97c729dc6f9899114ea2f8c5778c35195e2a9c5518c270b1e33cc5d881a319f6317c4e982ce9fa32d5c4338fd099273d5c5f28c511936155c624902515522a9c5518bb109be0cb46848c5f19263232579cd291a222fe47ab8c3d1be63fac8008c6510522bca679c99b1b3229cc5368b071ec13d5e6cc8dc71ead27661178eca9b8f28245068dc69eaf34445fc90011eae11446324f5799a636640938a7314da3d5c7fa8b53146e2764769503993ca40e27abcd991fd63d5c4cd8cf295e734446448acf159a264a7b5c75b0b1e339a812cd1119122b3c56690251ff23dac5798cd3166a29cc5368b53190a30e464d85571fea31245fc8d991fd6266c6f081a318be14c43408d2e990b29cc5368f6095e734a461e8af29ed73dac6428d99024e27947694c859a5230f45794f579b32049c7f589ef1da53dae6888d2919a62b3c5668c89204a3fe45fc8d9903f629cc5368f6b15e634446948acf159a32248128ff91b3230e461e8c9b0aae312450485f91a5e14c462f899b1ead3dae7f58df3187230f464d85571892310c2fc8d2f0a6218ec62f8ff5189a2c8c7b589b2a04b34a48128d11178632146445025987a2bce6f98bf91fd6)) (q (ReplayFast.packedGroup 6 0x41844f38c0f1f6a360c4ce8a3b147a37346408f6718622a8c1cb8c431892155c64d8c390b062fd47d58c21182630742498f6113362e847f94c0fa002303c2288d0e9b073ed44f3899d147628f45518397188635fc6248557193630e44c88c89131e3d1c2588bcb1b061e447528c0f2002398451a8cdd18823d845a883bd16363dec67288c717f1360e7da89e71d5e2a8c1cb8c4314ca31242ab8d831f6a26745518397188631242ab8f67186228ec51e8dcd14ca3e4c60e8c81193630e45c18c071ec2304c2b08fd69b0740045a68d82981f3abc5a68ed2933b3ed45518397188626746078d5b20c23a246188d5da0b63d9a6adc4b11912356c5ec8b631aba175c4658fb517b612c46478c891ab62f6455183971886311c75c8c490aae326c7c18d99170e343c7b7898f1c9232e472583651422303c6dc899d1b8630e47a38e3b016e41a47b989c31642350464e808d191e2a8c1cb8c431e1a316443e8f330d0231026aecfb50962323c6448d5b17b22a8c1cb8c43188e3ae4624855719363e0c6cc8d0f06ca28444f58bdb181e370c27c84ad0c9e17bc6208d5d193a31643188a5b011a21f47594f6f93d62ca47b74f83991e12c46448d5b17b22f6c6078db913aa279455681231a2a343c7b7cb63142a3bfc03b8b5b06ca1cec15889971bfd356e7da8c8f15460e5c6218c490aae326c6078db917b6356c6cc8aad1a2a01dc42589e5154a3d1c6878393141e2bec39d4b1d991e343c1c98a0f18f712e439d4aad96a627947694adf96a62b7c7694b7596ea2ab26adcc4717b6303c6dc8c8f1ab631647c7cb87191e2a947cb8d0f13d60e4c5078aa3072e310c64484b11cc2059466e8c4116ae2d7c2c583bd1f1e369a6adcfb5170e2dcc55183971886311c75c8ac9181e36e454c899d1892155c64d8c391e8e1a346408fa700163fec6a08a5b152e295425a8dcd1d96297c5318ad31ba53e3e7c7873a97b73ed455183971886323c6248557193631645ed8d9908a2343a5edcfb51796303c6dc899d15460e5c6218c471d72323c6248557193630e46448f4709622e1c7cb887d1a1e1a3464080ff10523e9c0058c4119ba3fec6d98d411d9610cc7994db3991217742b58cbc9cc3323c6d5c88b18b12ab633e8aad1813297c5318e22a0df308c6ec4f8f9d5601da607cfb515460e5c6218c490aae326c6078d99133a39b47448a67188e3ae47a380b11819303e7da8aa3072e310c4ce8e6d1d1229ac5348c0f0c0e0cdc7c78c8f10fa31627c7c9b11e3602c45b5499d9f6a2a8c1cb8c431892155c64d899d1b323e3c346906f14d629a470f506f9f6a2a8c1cb8c43188e31242ab8c9b133a36647c78c8101ea1a347d3906f18822ebc60486311b5530267da8aa3072e310c6248557193626746cc8f8f0d1a3e9c61c8c091f6a2a8c1cb8c43188e3ae46478c490aae326c4ce8d991f1e308c532868d18fe30c460080130802320407a8337198a3e9c5ff8e1b20de31044f38baf1b8630e464484b108fe296c6a38ba514a613f4219808d1cc232745668a631ec236cc5a78bdb05ae1e446878eb51d4a3aac3508d5b1f6a2a8c1cb8c43188228d46e18c490aae323c5c5846b14c231ec6c68c1d0502316469f844f163a342c7c18f6e9ab73374414873b16c2278c69f8281106d30266ae8f611f6a302455183971886311c75c8c8f1892155c64d899d1b323e3c6118a65080241bc6208a351b8632242588fd705ae1e4475a8d031d4a356c6c88fb5191e2a8c1cb8c43188e3ae46248557193626746cc8f8f184629946048fd705ae340c6e1906f18823ad46ad87911d4a279c7db8401146a2a8c1cb8c431d72370c64782811a9231644138d0f193a1a844148a0f0e753ede69f8299163a3dea6c8ccdd1b2228d45518c8f163a3dec5e187bb1b1a342c2278c589b2334fc14085311b213be67438ef89b733ed45518397188631242ab8c9b18723afc7b08e2b20b533865078ccc933b3abc6478a7308a2343a7c7cfb5188e2a8c1cb8c4320de310475c8c490aae326c61c8ebf1b7e28d47d58f8f14d629a44e08a671cda26745778e1f20d233843c8898118623a946dc8c1d1f6e30245578e2a933b3ed46478c891a1e2bac7368be7185630c45518397188631242ab8c9b18722704834881514d629a470f868d13ce3e4c7678c1d169a3eac6cc4f8f9f6a2a8c1cb8c43188e3ae4532906f188228d47d58c490aae326c61c8f8f1386416c7d3906917ce26046158db91862357460e8f9305ae11ec681899d1812279c5ac8daf0ec22c9c58f8b17141a345a7c7cfb5188e2a8c1cb8c4320de310451a8c490aae326c61c8ffb1f1e21f461086311ec23fac2b08fb515460e5c6218c4714ca323c624855720de310451a8fab19c230c460e8f930f223a9416b8d031d6a279c64d8c39191212c443e8f9718422e2c3188cdd1ec235745579069133a343c6d78a0f105212dc39d4f8f991e3162738cfb51ce133866158f6717ce39b2604cfb515460e5c6218c490aae326c61c842b076a41a26dcc47f0c62296c6a384fd184128d6647816518b128be4a0864313ce2d647a38ed71daa28bc51a4a659fb632226aecfb515460e5c6218c490aae326c61c8ebf1b7e3fac6098fcb19e329c47db8aeea0df323c68780ff20de323c68780ff05ae33c45088b630d023572678cc8f1a1e279c6448aeb01fe) (ReplayFast.packedGroup 6 0x68c8338e3718521b9c6418ce50f76342a6c1cc111b06414c7da8d551fd6266c6058c3119962a8c1cb8f47174240426c1cfb5133a124c3ab8eb295172c6c8295051933627943538941167239d471b8b3120a1303e7da8aa3072e310c6248c0f1516303c6c1902f14ca28d44ce85830926308419b83c9191e0df47e48c5894cb29946078d83205e28d44ce858309263084640868b18460cdc3468b7313ce270c4c88a3d191e32244c78f4709623c0c5a28d0f15d620a466e8b8b1d5a2894077839317aa2e3c5cb811d05ae39dc7118e4f1d6a2c9476089a10a62368c5e78d51143e2a6c2908a0501bd3ab64ce8c8f1912324462c82b702fe143c6ec4a8b9a02418466f8e891516323c6148ead1fd626741be89c31862318458f89a115460e5c62183c920a640d467c8b01131a31043408e3712822f94687498d9706267417e8c8f0926409c19b8fc918b13ab64ce837d15460e5c6218eb90792323c8298ead138630c46308b1f13421a0471b86b70dce26346478d0f174a03fc5078d1920413ab6620855d138a1a147e48c5895172a8c1cb8c431d722a2c62089c3191e30c46308b1f134227e45938f4720a62d243408e371d5a37946f187a91196343c4f580ff141e3c246ff8b2f16c603dc15881c71a4a32c4518873a97df2fbc5fa4a8ba0a62d246478c31133a316415b89491516343c4f58a0f151a3ed44ce89c318c22c7c4d089f907922c9c249905718422a1419b8feb1cbe40d45d188ed1112163473e8d030ec23382546cb011976114468a80770246212c4e18c3118c226844fc8b271e8e27ac5078d1705622bec39d4fff892630824e2c55d1509338681a8dae951726746478c5912920adc4e18c3118c226844fc83c9164e2f2c51a8ab91602343c4f28aad19f2283c0918feb1a2e157454289d70d0a30dc5458e5e94cb303c6c1902f146a26742c184931842300400983370792323c5328aa518b23f241be8b4519c2343a532ca6513ce2d644e18c8f191212c465e8bd91a1e28444e28fff151a05fc62c4fff93ce32242588cdd142a3ffa670c0ef19c12d167da8aa3072e310c6248557169e2d148258e28a05f12c4644902f19ba2d445878c85181e279c5ac89c31322263c7a38ba51dae047423d87911c9e3aac4d08b1f1c723d3458f8b27154a2d7c5174f4d816e2f6250ac4b119122f644c8898f1e8e04747278a15016e3d32517cb3f1b1223fc52b49c593ce2d6407b815d138a1cea817cc8f181e360c6878b5913ce26742c18c851cc22e2c60a83371802004c6448aeb205e2a34552839301de2e3c61b8a2f16e6270c55183971886283c666873b166e232c4e28eff13ae1a046e889a715c92a367da8c37133a0f244e18c8f15460e5c64484b1197a2f6402a8a110ad22a344eb89c5191a1cec5dd86a118b2143c7318a4d0132351c64e8dc31a992a265448d44938b2c9c4c8898f1e8e175c4658e4f1342345a817cc8f191240bc32a8bcd181e360c6428b8b133a398460a8337186e323c6878a2f19122bac6008b7313ce2a8c1cb8c43171e2a946e880ef134e2b944e282d71d6a12b4646502f997a05fc62c49c593ce2e9476a49a79f6a269c6478c89181e343c57589e715460e5c6218a5b138a31046a649c593ce270c4c8898f1e8e1a044e282f9205e379c58f8de4938b3ed46448aeb13ce2a8c1cb8c431892155c64d8c391fd63dcc58f8ba51daa2c5c16b4a2f99122bac4ce858313ce2d641e489c3164e26444c78f4713c62a3c5438569179a1cec2eb88cb0ac6393c74189a11a2e03dc5d28ed49a9b3e2478e4c859f6a2a8c1cb8c43191e32146188c0b190e310407f8d0e990b303c4e18aa3072e310c6158c61190a310458f8c891fb608647d48e28990b303c4e18c61163e30ac5e58d83191232147ed82191f5238a2642cfb5190e30ac5f389e715460e5c6218c7715ca32144ce89c3191e318458f89a10b06279c1e48aa3072e263c7a38bf5042a296c19b8c010026414c7c88a651a8e2d3c76b8d0f1776192c541811d1536327405b8e5f1c92392c3508cb1176632e46a64c859fd629947c44fa9919e3ea45584d4d8e6635326c1cfb51386360c6428a2f18c227144e18a2f18c22c7c4d08c2b15460e5c6218c411c523e445a78ff305ae1e4458b8ea5101e3dea4e2cc87138a3042642cfb51b06279c5518397188631242ab8c9b190a321c6208a7318a230ac53c8b4f1c5129e64e18c61185638a47c88ff30f223a9453c4c8593ce3abc6088b4d1da528be7da8aa3072e310c6248557193630c46288c0b0bf231046434ff393ce32247ed8ed694e73abc5a68ed29b07360c7da8eaf13862a8c1cb8c431892155c64d8a7318a22c046158c611816321c6e18eb9043232247ed89a117ce279c6478ff315460e5c6478bbb08fe343c7f58c8d1a0a273a7f9cd0f17ce26747f98a2f1342279c5ac8b271b5e1d844428ed505ae283c4f04ff39fd6157452d8a8513022ffc7f98b1f1342322425882d708f6321458b8e3917b22ec45e28ac90d253fce7eb8e28945f26845174d839f6a270c5518397188631242ab8c9b1b06323c2288d0e9b0731446158c61138638a458f89a1131a2d3c4638a091c6e11ec37386b71a964082517c6a71cee28ba4e2cb1f13422d344f38eaf16b22c9c76881c7140a28244e24c0f9f6a323c5518397188631242ab8f671862))) (q (q (ReplayFast.packedGroup 6 0x3ea403b504f9f363b2c65e84b5209e3e3c62c4ef19e7a38ac7f589e913361ce47788bd31b66343c66e864f105234145494ef1933a266c0058aa3072e310c75c8a5d1d1e2e1c5b98dc3153232247cd8ecb14fe32f425a8ac9209e3bc479b8b9d19de310257cd00118a230ac5f38af91f6a2a8c1cb8c431d723a3c5d78f4701623502682cd05191926de7478c8f191212c46058c1118622e1c7b38ccb016226dc4f48ba11902002c57c8eeb20161a9c0298e7b1d4a2abc614822f1d962f4c6d98d0f19ba193c4148c8c97433ed46058c311d1e304466589b71ece2e844ce8583170e32242588ec31f123ecc7308b1b201633740298b57077a3ea27c4cfb518223a3c4ce8c0b18623d9c0588ba11aaa2ebc551839718863d1c79b8fb31a822b927d4cea519c93a3e7da8c891d1e34044f38fa91fb63e227d4cfb51d1e3ea458d8fb29f533ed474790411fd6321c6058c3118563ea46088e291f6a3a3c6808c891fb6303c5338c87181630c46658c1b08f60b5c08e8eaf16a627947698cbb163626444ea8a09162e27747809023167d3ea67da8e8f181e299c4ce8fb3042a2a8c1cb8c431ea21d5c7d48c890962274403e80e319ba3d9460080131a8e33b469f8fb5181e299c7478c87181630c46658d01133a3ecc69887911d4a20045a78b73171a32242588bbf16de3a447da8c0f14ce3a3c6438c0b1862332c680899d1f6634c423d811d169e0854551839718863d443ab8b59164e32242588bab1706295c6038b3f190230045a1868b0026351c5dd8d6500fa33747308e769acb3ed47478d0119123f6c6078a67190e302c6188ccb1a623a0c044847b1c6a047440089c11dbe28b46b24e919852136c15a807d19ba2e2c7b28b9b1df61a32676cc7708fe33b24e8cfb51d1e34046448fdb181e299c6438c0b1862332c4ce8fb31a623a0c04487911d4a20045a7821515460e5c6218f510eae0ad426d89d1185235f45c18bbb1d22301a77dcefb1c4539de5e1894f1b460aa46854fa99f6a303c5338e8f190e302c6188ccb1a0232247ed828f1f523eca747cfb5181e2a8c1cb8c4318922e8466f8fb513ce2a8c1cb8c431d72370c533899d191e32244c784b11fb63a3c73b8c2b207e0a3c7f1811d05ae39247258eb51972343c5908c9d095203f470b8a23142232f451a900f1f6a323c6448fdb05ae3ad45088a3513ce3abc5ac899d164e2a8c1cb8c431892155c64d82b1048231644f08949132e26547bb8f5318a234fc249828118e5403e39d882919ba3164287900e9c2f32247ed828f1fc60b5c75a8e83023a20544f38f471962172c1c98e17179e37245e58a0f0e7537264ce80fd191e403c62c4eef8b1e3162639cc73184128d67da89e71d5e2a8c1cb8c431892155c64d8bcb146a1cec6288241169a33f2807cfb5133a2a8c1cb8c431892155c64d8c890962252426a8dd9141e308c39d8451105231447b48cdc9cef3a3c551839718863ae452e89c1133a2f9c73b89c11c52403c6448fdb1322263c7a3900b1dde2ac273bcfeb08fe3ebc714801318d61a145fe8aa3072e310c75c847f133a15743ab8c8f19123f6c4f38dc31322263c7a38b1b169e04f4558811d05ae1e4473b8e491c96393c75a8ea5197220546878b21193a03f46e48dc315460e5c4c78e491972392c5908c9d19123d1c5e58b1d192232c43eb8a111b6e1cec5e3877b096e419c6fc4dc99b1a2f0c15a8dc918b1419e3ed8d0a9d1f3ed44e08c891fb62a8c1cb8c4314ce26444c78f4718823a3c6448fdb051e3f8c56b82d71d6a323c6448fdb13ce2a2c6874e8fa07e38f423d8ab11c513ea658d8fa89b07266c08287b51aa52b5e64780ff1a1d2a2e2568c8c9dbf3d1c76f8f7d19613d4e23d8e33023a390c3c08f52a01f32247ed8991131e3d1c353900f1cee306a5d0ca6715460e5c6218eb915162e82677cd3f19de2b5c4a04ba19f6a35547f5899b181630c46658aa3072e3d1c8298ba11a812a2e6e18aa3072e310c75c8a8b1b0631046478a67181630c46658a7f20a6233c06e8e8f1822419c06e88cf065a3ac41968c8909623ad458b89df16ca323c5528d0f01fe12b46904b6597b22d944ef8c8f1e8e1e0465f8415116e306457d8d0e9d63163445685bd01f6343459b87db13fe32a2833cd3f20ce3ac475a8b7d1762343c07f8d8e96fb2dbc4ce8a67191e1d5c8298c0b1862332c06e8e8f182208542c188cf14ba3d1c5be899d191212c45a08b57180e33743468b9b1c3a2fcc8288d9e96fb33941ed8b7d133a1d5c52e8c8f1e8e30040098d471a1e2eec4f580ff1c812df65fa8ec717962df472b8d471a1e2eec4f58e40a0cf26746448aa30962163407d8aaf1a1a2d045ab8c290fb6301c66e8d0b190239841548b9b10de419a6c7c4ad1ae139065078e40a0a336944378c6ea0cf1a2c6d14d83991e299c551839718863ae452e899d18b225246c1899d191e316415b8a67181630c46658d5515460e5c6218eb914ba370c64484b113ca419c4f28a67181630c4665899b20a22cd459c8ba51b8141465338c0b1862332c4cd9051174a3702833cfeb0eae157423f8d47002631ac545905316a6419c1408d491b1e2e945e58bc315bd419e69f81a316ce419c4ef9011164e222473a8f091976313a808cce517860a645f8858f19b9419e4ce8b530eae323c62c894915460e5c6218eb91b86) (ReplayFast.packedGroup 6 0x3bbc5098d850d1631747428563085a2eec0a98d8d0aba3faa777cc8f1ddd33360778ccc9ea33ed47a850579f6a415a759cfb51d6535067da8d409aff3ed46bf4e899f6a3a22830cfb520c130367da8c0ca0bb3ed482e50419f6a410282acfb520a93e9e7da8fa69f333ed47cc4e8d9f6a3a32684cfb51a1131267da8c489baf3ed46eb4cd79f6a335a712cfb51c493a5e7da8e9696d33ed45b44d2f9f6a34ba70fcfb51c3d321e7da8c869a033ed46804d15936e284c55283931a2a16042164d1580ee34547694e8f9592315a4dbc9b71d1e3ecc57d8d15155a26dc64784511a1d3dbe6058c3118c12bee64789b715f611446874afb9f6626dc7478aad191e343c091884b00ee26dc4f28f4715f63dbc6588393141e1cea556caad01623ed45518397188626746248557193630e47b0499d9f66043c7474fb39f6a26dc4f28e8f175e2a8c1cb8c431e8e3ecc7da89b713ca2c9c5518397188631242ab8c9b18723afc533899d1f6a270c53389b713222a8c1cb8c431892155c64d8c39131e3d1c6f58fb516363a3c0a689c3136e2a8c1cb8c43191212c44d08cf900ea3c747518eb91bea2f1405b8bd915923f844db8b1b13ca01f415c8ade9fc333745c48db315423f826f5cf731bd63fac4338ea2933b2bf47148e2b13f2268458f8c2b1fd630c4363899d0246345471b80531b5e1d8473c4fb3981a3ae464390411f66302c7f58b531862266c59c8aa9199539e65068d16933b3ed4747814d136e26745518397188631242ab8c89096232ec60e837d1cf227bc66e4e79933a0bf47478b81191e36cc76589791a7236a43ad8c58936f3ed47478aa3072e310c62485571936322425889b714ce270c73c8b41170e2e246288cdd185631845f38e29163e3e347f5903500fa340c07d4f8d9d1e043c4db4e799f6a26dc5338e8f15460e5c6218c490aae326c61c8e791f1a01d44338f7314813e367da8e79136e299c7478aa3072e310c6248557193630e475f8afd1c561b1c520c10f1fd539e67da8e79001632044db8a671d1e26744c88aa3072e310c6248557193630e475f8c89096229040878c151e6e39ac7308cdd1f1a3ed44e1899115460e5c621898f1e8e2c6c03e8b5701f60f6c2c68e4f1342340c58b8f1d0d0231027c6d05315fa3e3464389a1163e27a462087b51ac225043408e3694833ed473c8979188a34e45fd867d14823a3c4db814d13862a8c1cb8c431892155c64d8c51160230ac6308be71c5226cc65e8fb5133a292c5248c8f1816321c6e18b1f1d1e2a8c1cb8c890962340c6488fb515460e5c6218c490aae323c64484b116ae2d2466e8c1d1b521d6c62c4c9181f62f0c03e80e319ba34fc6d98b9b196e316265ec10f1fd526ce7da8c0b190e370c4ce8b1f13423a3c0a683c915460e5c6218c490aae3224258810f15063fac68189b316ae2d2466e8c1d1b660bf46d482a901e6342c65e8c91129e2b2457c80d915422f1468f80891aed26ce4ce8aa3191e26cc4a48c589367370c1cb8c4301f626cc47688cf1a162e8c62087671b95340e4f48b1f134227e459388890b1a340c58b8daf141a1d8473e4e799f6a323c74789b7029a2a8c1cb8c431892155c64d8c391d7e3224258810f1d962e945e98db31a1e33744148e7913d6266c3278c8d0ac639fc6b04e799fd638ac5ab807d163620a407d88891cf22d7c6d34a419f6a323c74789b7029a270c5518397188632242588eb9190e302c8298c111862318452089a100ea27a45728c8100163b2c5e98db31a1e337432788291a0a3582572c99d15460e5c621807516363a3c64484b1182a3cdc7308ae519ba233c4e68f1e95f3323c25c8d0e936f3ed45518397188631242ab8c9b136e321c57c8fb515460e5c62189b7190e3ae4747899d191212c45c385831de232047618c071d8e3cdc5e58e61188233747da8e8f175e2a8c1cb8c431892155c64d8c391e8e176c6c18b1b1a822d5c5f38ffb207e270467283db11121b9c7528e791c6a1d445b08953110e32c25b0c0dd16ae2d846d38b5d1dbd360e7da85db133a26445518397188631242ab8c9b18723afc7148f8d207e27a43da8d8300a63a9c3408d709de33ed45518397188626dc6438e8f133a28f451d8c8f1892155c64d8c391d7e32242588dcd138202c47788fb5191e002c4ce8a3b147a37345518397188626dc6438eb91d1e297405889c1170e2dcc5d78a991892155c64d8c391912263c7a38d4117ce3c4c6158c3115ae29a45358c431892155c7e08dbf1b86264474d8c1f14d229ac5368c431892155c58d8e9b09ee402c356805319563a942b38c051916307411d89b10d1a291470f4c1f9a0e2bbc60f8a6d174a1d5426d8bab1e6e308c20083371ca2124c2c18b1b195e30140fd83db0dce3a946558e431c66159c6458d591c9607ec65583db0eaa160c6578bb1184e3eec2548ee71939392e725885d050234fc5b38c27192a2f0c6548bbd1782335472f8fed173e37ec64e4e4b83f632ac1ed8e4b1c92323c2c18caf184e32e462d8fbb177612a46328c251939307e79b8c0112f20cdc72c8bfd15322dcc52e868d17fe386c2498583170e29ac60e8c1f19a23b2c53f8a39152e2c4432a830110ba170c2948e25176e0adc0b28fc91b6e398c4168d4295af310456b904f119e2c6c7478c8f191212c45e98db31a1e33744f58a8b16ae)) (q (ReplayFast.packedGroup 6 0x2d5c03e80dd05692fbe5f78fae9a2f2e2c4088c031d8a294c70f868c980b2c6c06e8c04966732044d84ef99df23faa68acc8117a61a2c6c34e7f983a4184551c3b51a953d765338ee9206b2c9c64786ad1f9a30ac4fc89a117ce3fac81a89e91bfa1d846d74dcd947a28ec5c390550efe3732717ce2f077130f6647892119822b9c61e8bdc9c5f14dc3654e319892155a644cacb17c13f667ec8c8894eb29d4644501d99122d0480e4da19b4232224c9c99319113fe67fc8c889fd33fa46444c9999323222795cf2b1911337666e8c889e5b3cb46444e4d84323cf25b6c07516d9373637e8dcc9c2b15ac7654eb5970227627bec5cb1efa1eb46be49a59dfe2e244bc8c451fb5341e4dc8c391e25333664786ad1856332c5f38ccd1c5137465b98dd095df341c5774afb950e3b2a666d00b1fd53a3e1d88e8e9c7b14c46c24ef993361ce46e04d5d98562f9c7368d5c9f7b08bc7de4e87991e24846984ed1991e049c4f28ed09dd330c464781271dd13c366248c2b0aae30c4774cc9b1dd128ae647892113ce2d3c4638ded14563b5a707cb1b016e01d44d08dec9c232e140798d8696d329c45378b6894ab29545288a969c932e1c4d88c1986ba3b2a705ca3b147a373271dd02518b13c866288d091e4126de2c7902518b12f6664d8c8f024e30c462890391839352e64789211a953d666478cdf20c23d646844c8f991e2f646874f479902002c7654bed970e3e6c5f68f96954b0adc5f84bd997b22a9425c8bd9154a0e4c7a388cb13d62aac4db4bd9896232245ec8365096232245ec8e3b136e3d1c4658ca5096232245ec8a13131e16043078b631412382c60c8e49071231a44d184969c772d6c7a388cb13d626dc50984f90e762ca45b18e3b1c22383c786867905623a1a71dcb29142627ac27c8e3b06ae1f5477c4a9f98ba2a7a71fcca31bb138ee4f58a1305621cea7a3cf471c7612e41b28e3e9c7726dc4f58a13191212c471d860f17b238f407f8ccd166e2bea71ec9eb136e160471d8f470c1e38fc4c78991120638f41c98a131f9e175c4d285cb1d6a238470a8bcf054639342588c8917b211947188e2f1eba2a8c1cb8c431cfe03746be8bc300fa253c66e8b971a2a263c4c88f47136e240c71e80dd13d616043078e3f14263f3c2eb89a516662cc43148d170ec23f7a68acd15179611447da8d1f1b46282426d8c771dce34fc6858c690aca3dc46d990611d1234046188b011cc2310263bcdc318ee321c6238cdb1821347e5e787c89cff27ac4db8581131e26447a38e3b120638f4509860f1c7e3f3c2b18e7f134a347c4c8898f1e8e405c77a4d1f9eba2a8c1cb8c431892155c64d8c391d7e347c7158fea9a3f2a8c1cb8c431a3e2a8c1cb8c431892155c64d8c391d7e02c457e4d1fa0c230c46158e28934b268c4db4e3b974a26dc2c08a131e8e38ec71f8fcf1d6a0a8c2b184b119122f647188e2f13d626444c78d630b961ccc71e8c69134a125c68f8a09166a333271dc9b714262d8c71d4fdb9b0a2b6c6d14f5d991e32244db8f4713ce3d747ed8a4305ae3a0c75a8d0f142616047e784f91c7e281c6994a4399123f6c7ae8991131e3d1c60d8a431c793d765d28f5d132211ec4f38c89136e263c7a38fdb18363b5c76a89bf166e03bc7034f5d9eba3f6c6444f5d88f62e947ae4e0d98a238327aec9e7191226dc2588ed71daa3d740778aa517b1290e4db8f47120608645214e7b97163e5a77fcb891f35366e4f58d9a9463369c5188d74999b2a944db8a13072612c46448ccd19ba162c39d88cb136e2d7c1a48efe95f7061c77f4d15936e284c5528393096232246668cdd0b161cec4658b5f06923bfa666caa5136e284c6668d1507262a8c1cb8c4318922e5c7da8afb17a636cc39d8d0120c2337c74485d700ee39ec6e18c311602414c4c885811d4e2c6c4d18db9188235e47278df11cc12bee68a8aa5136e284c6668fb515f6345455289b7142633341a48eef172e26dc5098aa51d0a2e2c63f8d851af2370c2c08fcf190e232c82989a3163638da742cb97154a2a8c1cb8c431892155c64d8c51160230ac8308e29191e2c046058c871b862a8c1cb8c431892155c64d8d99072626dc5098c59056e3a145e185311a7e16047e78d571c66232a57dcafb1f6539867308fcd18c239b447085cb19b635445e78da29c9f263c7a380dd1c9d36e626f8d71919e35c257dcb971cc22bec6c28d870e8e2f0c5528db91c322a944db8a1315460e5c6218c410dbe137c69080771d4e35c270ccd01182a1a346408e191c3a2fcc005831d18de3b2c5438d7f0dfa29fc53d8db51d1e2a846d28ab7172936e64db8a1315460e5c6218c4718821b7c26f8d2100ee3a9c6b84afb936e2a8c1cb8c4315f636e462384df188136e634589b714262a9455183971886268c57d8c471f3231046dc86df1636379257dc68b190239847b44fb3936e284c5518397188631242ab8c9b18a22c046158c0b134638a46438b1b18821b7c26f8de59a4239ec6f24fb595460e5c6218b89171641845804e4f80ea393a63fcb8b15460e5c621868b000e138c6408ca319b631fc618906113620d747654cdb8d1632046478cdb18b135e64db8a1315460e5c5e185310c7634fc68584b90b023f3c23280d91d6a35e2742caa3072e310c62485571936366458d8b8918a230ac5f389b71346) (ReplayFast.packedGroup 6 0x318460d8cdf1712347a54aca43191e2b647fa8b6313d62c9c4f1873b1dee0ac44cb8f14979b36cc56c8a751c7625246de89e31e762f3454a8d2919d235c46478a431e762a546748bcd18922b6453a8e3b02fe25244f58a8f13c63fbc5ef80ff095a3ff47c58b3709f20574350901917a62bb46508233185935c669782b71ae220a47c58e3f1942321c5588f449ae336cc15b89491ae2290c6478e83143a27ac71f8c991fd22d7c7af873b132e0ac458a8da700fa3d126b8cca1190e2ac47a24e3f82fe143c4db8b891c7e347a616c4a3185a3bfa54acc8f14862f3450e8ad913fe29d471d89eb13c62a545718d711d0605fc4a48493056e05947ff83371846398c2008bcf15b6143c5868bed19322f0c650882916be2d446ba4d719a5e3fbc5ef80ff1ffa3e2c59b84f902ba222c80c8bd317da328254acbcd1c762a5464d8c391c3235c45dd84ad0c9e2fbc6974d719cc2326c61c8e19179a27fc71d8949152a35c464d8c3913d6266c63d4d719fd61d5c10a8eb31e8a34bc34080ff1ae12b8e624817f12922eec25685ef1a5e2bb415b816504663ffc19b8bfd1cc62b8c6db4bcd95b227ac2ab8c9b18723c84327899b18f527fe684855713fe2f346748f3a979b34242ab89ff179a326c5f38e6718552f3656c901b179a193c7f58d010eae3ae454a8bbb095a17bc69b8aed1f5e1f5c07e8bf71b292f366808a4315b23fd41b2901b1be63ae44f589e319ee13e45e686a1179630bc5768a031a3a25246d84ce99936399e6de8c5093ff34046848557193630e475f8eb915b22a54547858313fe2eec256864f0bde34dc7908aed0926415c80d87d7046603f46a38d951fd6308c7338be71aaa3c6c6748e2b19be3a1c63149ff9a02290c2c18eb91a1227ac56c89e313fe290c4cd8d090aae326c61c89eb164e2b644f18a7518f63fd478a82b119ed27fe7908df320363fd41b28cf709f22f343508bcb185e2bb45018d1d1b6302646d88f8b0a1e1db40804f218aae326c61c8a1d1e763f6470c8fa518623fac6058f451772337c08780b118fd2ee66d98c87156131ee63d8f4495b32a544f18acb14462b2456a8ad917c627ac71d8bb91e42290c6808bb913fe38ec5648be313d62a544f183931f9e12e45dd8581095a193c2f7873b1a123ae469b8aed179620a42ab82b709aa08cc7c58c9b1b2a308c5fb8e7b1f5e3832790cbdd18f23cec6bc8f21186234246058557193630e470c8abf1a022eec256864f17de34da55fcabf1b66155c4a48215203a405c4fd89fd19021a2c5d28ccf1ac62f0c7f48b8b196d40767358f1b203a337a55fcfeb13363d1463dcc7710ce35825f7cfeb02ca2fba5dccc8f1a02290c71d8be315922b6456a8a231596278c4ff8bb9148627ac50483491a12155c64d8c391d1631ea5dccf5f14023e2c6848eb90aae326c61c8d991d1621f45c5888b1be63e7451f868d066e32047e78e1b1f4e3a145fe868b1776193c2f789ad1826361c576808d15862afc5dc4e8b9c323a2a500ca43188e16047e78bdd18f227ec5008f1898f737cc51f839318f527fe6de8be29e433cec6bc8dbd1e4135e66238a0113f635e2634ca4313d60e4c3de873a9c5f323c4e18de116362c7c79e4cc796362c7c6634ebb991e2d7c58d86810ed23aea6decc8f141e27ac2288b909467290c27c8a330859263e77a8c471646268c4c78b6712fa285c2328d570d9636f4717888318d23aa44ff49f393e6323a6e1cdc31a01321e79487491a1d34066808c8720823f5268dcb83180d3f566808fd5174a352a51fcd1b147d3f566438d011faa28a46d989e71ede2e9476b4a299b6634044f38ba51d993dbe64780f713ce2c9c5ac8f6f134237f458f80ef145238144d58a0b1c0141065a79052a03336cc80c4d019a02410408780b11afd41068208feb174a31bc63b90411fd62e944cd8c87181630c46e08c609edf20547b74c6f98ee323c4f4899b164e27e458f8de11b5e28343b08dfc99e731dc6478b1f1342378459389f90d8e27a46798dae9eff336c6218aed072e37cc4fe8a011efd34865738a3e9c3326d44dd8f129fa33b9c58d8fd098a7323c4cd8903163e314a6a8cee716362d4c4764d9d991e367475c4fb39f62323a68dccc11fcb32245ee4aa39816155c5c38b8319be2a8c60e4b3b9486323c4f58a0f165231246978c43095a2f7c7fe839716760ac46f98dfd1a363f92719ca4313d60ac46058c311e7634441cb8c43188212b47fe4e378016347c0a68e151bb53cfe4fc8f3e98ff37cc64d8c391f293a165358a691c3d3bbe07f8da09be31d6c5844bdf991e283c3408bde9c9f03fc6874d7993460d243654db997162dcc6c3850f0eb6389c5c78efa9d4f297c5b88a6b1c3d381e5cb8d869a67317c5918d32937f323c6aa9053160e3faa699cef51886317c1cb8b671be627ec6534e838672323a521c7e7191d405e4598c8e9deb09d46474cdb8e3e323a623c411191d39860658c8e9b6724846474f71824e323a773c1fb191d31de3568c8e9e0b11fc7824dd5950e3b2a782ca5b1f5d3ffe2c18ffe93b32e1c5b989d91e0a2e1c5b9868d1902002c68f8da31c4d3c167b489571116335a4ecc3371ed2255c44583291a3e29a45c68dd718b23a5c7fb8ddb13b22e5c53d8f051ba9368e5c68a7b1f69347e2ee8f9a9f6b3204005868d172e38541178efa9fbf)))) (q (q (q (ReplayFast.packedGroup 6 0x332463a4f7b842a160c82b8f0494df30ac7148a6f1d0e332a7c8cc2b1c522d3c58d8ce51f223dea641c5811fd2284c4ff4cdb99b6299c7e68b1f1342320c62086811bc1320e6418d5d19b6299c7e689a118922d646158ed308fe38a46358cdb1906299c7e68b1f1342378439e8ba51bd931ae4e28c6b185638a44e189e71f222d3c6438ed698d7337c6088c6b146d3b4e66d8a671f9a30ac5f38cf31fd531ae52d855d1762004c635898117fe1a1472a89e516a63b4c5818bcb13c6352441b80fd1599320e75c8cdb14ce3f346158b6d1c5129be6158e2914ce3f3458f89a113862d3c7c889e7145634ec51f4a719be638545f14d699fd23292580cd0f15ce34b45f04cdb999630ac7148cdb16023a1c8304cdb989233346158e2919963a1c66f8cdb185235a45e58a7116a63b445d38b1b19ca29bc6ae8757178611fc7828c83002631ac67d82811b8529be75c89a3069228da538d02b188135a67438cdf18222d4c7724d6b9ad62b2c6b44ef59dea317a667cccf1be638545f14be597ca29c45378aee97cb304c5358a6915dd3fbe7f78f8a999f2f8c2568ccf174a2f92667cba51e4e233c6674d1da0ba2aca70ac0ff095a283c732c9eb1f9e27fc7bfc365147d347e2568fe913fd31c651e8a3b170e043c0588c0718e2373a7ecc5dd0ad63f625bacb9916e9269658d8b57077a33926a9c9df1ded271e64d8c389b2b36545f14bf7937634447948c1a9b2b36546438bf713d2193c679899b152632ec4dc8c391e792fde4f4864f13362fdc5e58a0f138e12dc6a94bf79b2a0d9425c8a3f1be627a43278cbb190e2fdc76c89a516862e5c71d8fd917be252468f850f02fe002c53b8e991efe31024d2cd9506ca12e451f8df313d2193c65d8c8717ee2f4c76c89a517862e946674f7f81323dfa4d2ca3d147636144d2800709c6063474e8e6519462b6470a8aa1029a29fc6e74d959336193c4f48a0f1c7e12dc6a949a58bba269265dc99b10ce358276ccf8b17c6193c7f488291db141361a48f4e97ef33cc4cd8a9317ee2e1c5c0904d1e7a2c2c65d8d2897ef26e461c8f3ca09b30e46798f3c95271ce45494aa39c5230ac618905316822e1c5518cdf209a3cf2733c1651c7531ee58f8de10d02310277dcb8f16e62e2c5cb8efa96b32d6466f8f3e9aaf124c7e44a3183721ef451f4d3f9d7e38ac7438fd7118e3c4a80bcf451c322c1c7f5501b93723e4c5854ef99a2237cc4f58a0f1df2283c5ad8a2316c6406c7048bdf1eb63e2c44585831f3a160c83782b718822e2c2878c810d16361c5cd878118bd3be65f08a3f15b20e4c6b88bcb10523e2c5c58e7b172e1a346408c570d1636146dc8a810d662dc27adca0f13d62c9c7af8829132e35c41588fda9b3b36746804fdd991e2c8c7ee8f5a9fbf3b9c7ef4c059dce301263bcc771df13df680b8f7c9c1f383c6474dc39b86038c69f894f18992db65b68c8e9dcb3dc47724e839d0628c26cdca431b353e4e6d98f9297af3dc45eb4e779cee370a685cd0b1b85289e6d98a26983736cc60d4ff19fe2323a72ece5d191d401e8038c8e946f28dc6474ef59dea355a815d02b191d3d3e7a78c8e995b32b46474fef9fde323a69ecd3d191d3d7e7af8c8e9557290c5554fb19f62323a5f7cdb31561371e6e38c8e955f3b9c5574be598ee2f9281dd03b191d40e67b890389db331dc5218ed8994b290c6524fa19b663e8280ad015191d32ee7b88cbaa09b36cc826500b98ee402a802cc772009276e63b89da939f370c63b89ce960f2c1c6474ce399c6323a7e2cc771f89400e8018c8e992f31dc64b4cdb9ee232ea58acb15191d2c0e5818c8e9b5b36b46474e939d26323a7e7ca431f9d3efe66d8fbe9aeb290c7fe49f193e2323a6e0cc771b813f8e6d98fe29f3f3e7c6475009a012323a549cc77152534b66968c8e9e2f3c5c6804ccfa02e333a7ebcdb31fad3dde7b88f76943b3dc465d4de19bc2323a616cf5b191d3bde77b8c8e9eab3d546474ded9bda323a63acc751b852b3e69f8dc29a7736cc69d4eb99d72340269bcd371a01384e7098c8e9bef37dc6474c9d993a370a620cc411a013dee7738f7a99cb3b9c6724e019c02323a704ce09191d3f6e6fe8c8e939731dc4e54cf7948633da67ecf7119f93b8e7b88ee29dc33dc47704af59b662bd276bcdb31dad2dee6d98ed49b5f31dc6d74ed39ee23b4a6d3ce831b4d3b3e6d98ece9d9b36cc7664d899d063622653cef5194d35f680b8d7c9a1b3b9c6864ce99dce03ea6b7cee7056935ee80b8d7a9aef405c6bb4d739d0635ca730ce611add38fe52180de93ff290c27c4d63a02e358a6b0cc771ac1311e62383b89abf39846af4c179486305a6b8ca430e75271e521842c9aa731dc6a949c99b66323c4e489c71daa3b5c07b8b14952b290c6d98c8f13ce2d64594873b02ba0ac47678dfd166e265c77b506f8a1e41bc7ce4bcd991e340452189eb15b238ec53a8dbd129205fc5e68ff506ca2d8c5ef9009152a2f2c4148f8b0a1e35c464789ff1c762b6453a8bcd1fea0d9454a88291f16143c5e58b631eaa1e045e2900902fe25246de82b71c7e398c19b8fff160233a462f8281179620a47c5850f173614c47318e99208e06345bd8fda99d336cc62490610aae306c6748c609ae334bc6208d711cc6026457686a1159d35c66d98557066e0ca473d8c1119d2) (ReplayFast.packedGroup 6 0x404c7f54b359a12155c66f8fa1183a1d6c6c38bd317de3d145384ef3a0c22f8c50780ff190e2a525f3cccd1c7640ac628888b1cf630040098b8b1872333c5da8be71de62cd46848be313d629c42568e1516763a2c6ba8757042a296c3508d470c962bb2779cf67199e302c2ab8cdf19362cd2653cc5f09fe2c8a59acb3501fe2f8a59acbe3199a40ac6288e3b166a3e5c5ef8b431902308c3458c5715b2329c7794c5797be2d0c5078e3b14ea143c6c38bd315292f9e7b38e3b189231042ab8ccf1936418461c8be7199a326c71d8ad9172e329c62b868d16ce2f2c4458be318a227d45a68ee096cf326c5b3902b1f2e36625f3ca750a1e2cd45f38be3141e2f7c5a18b631fea3a2c5b38d1515292f9e07f8be2966b33345e5888b17c631444fa8b4d1dc12d9e666902b1ed23142653cbd317c627d450780ff095a27fa591cb2303462d9c6534abd9d8a2af47634dcf947628f46e74ded98563afa69dcb4f118e34ea54ec9b5153a37b41cb8d111be6086479489e7166937b66df8ebf1872326c2ab8c4318912cd676b8b7b166e2cd40778a3f016e37b44ef8e08953b36fc54e89b91936155c6248c43072e2f9c6df8ebf13823d8c5b48e2d16ae2c6403a807d19d12da67c58b891c6e2da482a8d291b7a2f8a5f3cccf1a5d2a7661c8ebe94a32e1c43e9026985730ac61c4a5394a6294454e5049959237427daca991f6a412279dcca11f813d9e6188ccc985738c464d4ccd999a30ac7b3810f1e7530ae6158be714de27046308c2b201638a2537cfeb01623cea66dc9f70c9e32ea7bfc4b91efd3cee79d8cdb18860e5c6f98a6f14b2304466f8a711a5d30466088cdb18860e5c79d8df31b7a2862608cc111dea336c621839714b23cec4fc8cdb18860e5c79d8d11204a35746158be7179236547f582150eae37cc52d8a19141e33dc6a38013034e300474f8bf51eca2ae46b58fe91df127e65388d3699ef27ac5dd864b1f9e2bb451f86a119ed3bd66158e2913460d2451b5035942616047e74a0d963e378281cc4512071296666d8c43072e30ac5f38d5d14b236547f54ccd98562f9c7f58e29199a2c1c5338a0d206929666ae8cdb18860e5c79d8df3185638ec7148a591f9a3bd44a489a113f22c6c2ae82b700ea383c80a8ded147e317c50c8b27141e27ac7e784b907263f6c2f785211eb635c407b8aed1a422f2c70984d50a622f3c6c68e630f113bd65dd8a191c1e283c7e78a3e94b3336c62183971e7637cc52c8bbb073e2bb450c86a1141e27ac7e78ef494b33cec66d8c43072e37cc71d8a59138231845d28a7f14f63d5c5378d5d12921d5c5338c2b1c522c6c2ae82b71f5e1a144c081a720ae394472a8fc917fe2e8c7ef8d511a4230442c78cdf17e22864684863b179a3354294875b159a13547504ef599ee28fa7abcc2b1c5235742ae82b71e76310c1cb8df313460d247ab8d210b1e3bd47d28bd31692363405e8c5d1d3a339c2878ad115b23f1a7d2cd5d1e76310c1cb8df3185638a47ab8d211dea163c50b8349056e3e4451f8ff51f4a3df456c80e318be28042ae847f161a0a047c38b9b136e0a0425480fd153e411a7c3cf87059d28065008a1896932eec23f8b4914313e4650b8b630c1e38227abcf5700fa28fc4438f7c9deb2f0c2988ef49f5f29647d74ccb9b2a3faa66dcc2b17ce357466d8ccb1f223ae46038c41092638a46718feb0eae314c4c7802517ea32046158be71fd63cec6f98397174a2db46308fcd14b229fc53d8d4717760e7c64e828915e22b3c0718d7a931f357466d8ccb1f223ae46038c4118562f9c7148ce31fd6314c3ab8b1b0926268c79d8df3072e31241a48a17174a2db44c78c611f9a2b3c7438a5914fe29ec66f8d4717760e7c6238c9d0c1e0a240518df71796089c0b28f4f16863a5c8234df797ea0cdc640868b19ae3f245d18fdf1bee23843cf875501ee3cac6148b1517162e6c73b8d6e9af711946bd4af195e222f48234c538926160c82b49bf96be4132603cc2b1d2638a27c8ccdb1e76332c6f98c49185638a458d8f9119b635747bd8c0714ce33327c8cc41119e3e4466f89bf18a635743ab82151d26233c58d8583072e270463080dd19ca34345a08ba30fb639ac685868d066e29fc72f8bb311de0f7478b8e251cc22ec45f44c539f9a26843408de0980f3f346158be71aba336c7bd8cf31fd526fe34089be99c7402c6718c609997336c6158be71aba332c75c8583180e124c6298feb14ba3f346028a591776415c7d74c05999635746158be71d72314c7f5875719b6301c24989a30b0631246308fcd14b238a453790571f5e037466f839f14fe28645098b491762003c6028c291cca346c5e5868d066e308c70e8bf31b262f0c3a58e5f174634326c9c4011b262ecc3b38fbf199129766158b6d1c512d265098fcf188e183c51f4c539346314c43d8b48980f30ac6ce8e2896932a4c6304ccb9996299c7e68d5d19b631246158be71c5229bc66f8b491ef633cc7f54b4994ce3f3403a8d5d163e0f242c18c2b17ce31044678cf319d234347f58b4116922d5c5d1821514b6301c6148d21066e300454380131ca6192c6a34ccb99b635742c18c4918563cec6658f6714ba38a45378ccd01ba337c10a87571ef631044678c051a1a30a45d18d1b066e300472f80131766351c5388a190c960e5c7df8c9c9993)) (q (ReplayFast.packedGroup 6 0x36fe5bc8dad137230e475f8dbf13223fbc6058d2f1cce2f948058ccf066e27a45bc8dad137230e47a28d11198237cc7f78c0b1a5e31247338be30c9e283c70a8e64a017402c67990689ccb3dfc7328e3f1f9e20a43508bdd1f1630bc576850f1ac136b67338bf71f4236b461c8b0b1f561a346438bef17c63af47f78c0b1a5e2f8c6dc8c8717de2de46ca8f7b1fd63c8c5f78df315ea334a75ecfa71d7a29845f789b5154d29866f98af5154d294e5c1823b1e66294c2198a611c3d36b65fb8fef181634bc6dc8c8717c63d146f98af520d23c4c6ca8dac9e8b3fbc6058d2f1b723a2c7bd8cca98173d9c5bc8c0b19be3d146888f291be6155c64d8c3917c63cec57ac9e715ea086459b8b7b20123bca7a2cf670aae326c61c8b791816337c5dc8f449ccf3d9c5bc8c0b1fde2f2c7338c7917c634bc7c5855719be2f9c61e8c9b1a2230e47a24c218c62308443e8e3a99973a2c70c8cca95f73e9c33e8afa933f264475f8dbf133d29567428a5496f32de463c8b8716e630245988a990d1a32040058e371dfe389c56c8b971b462952604ce7b1c75295652a8c091c4131e64458e3a96f33e2c5bc8acb14462f8c4148a0f1b362f7463c89fb13fa3e2c76c8ba5101a35dc03e8f2696f32de453a8e3b16523e2c5c38b3115322dcc7f7887d1f36128c0bf8bed001619f47338c811d2a30245f18d2f157a348c70f8a0f1ebe291c4cb856913d6275c78a8ed91e412de67b38a751c763e2c5af8b8716623fbc5bc887d1f36128c0bf8bed12f20ca45e58abb1cce34e45f18d45161231046978c430aae30745a5880d1b121bdc626877b15da17bc3508c169b733fbc6dc8d37160a333450b8e311fde36e46978557193631445f18d3714262cc46bc8e3b1a22222c6608bed206a2f72582cb051f1536e650b8b311b723e2c4db8b8919422dcc7248fbd000e38ec62b8a5117da14c43468e271df6368c5b84ca1999a32846888cc11c62314464d85571a12285c6dc8f8b136e2cc45f19025176a33346508df31c62314464d85571a1231246dc8f8b17c62e5c5cd8ff518be3dfc8034bb597d640d45ee4beb97123bfc2878bea994333345f18e3118a2326c2ab8d09142635e26dccccd1c6236e47338a17170e328450b8b8717c620a45988a99190230040058bb51d963e6c684814d096a376c2ab8a2315b2374453e8c7f147e283c6cd4ca19f2e38ea6dccc511936155c5da8d08942f2f8c5078f6718163fbc50b8db91942329c7c58db919422f8c7c88a311af237ca7c8cfef1b72155c69789b71c7631247c88be3194a2bb483784d5104e406c3ad8651170a398c6ec8e99031a361c7348b971be2376a50bcd371d7234242ab8cdf193630e450b8ccd1ece329c7c58e311936314461c8be314623e4c60e8c1b17de289c2988f3d18be08644d09014944f2f8c6538f8b1cce3eac5138337047628c44f58fa3185e2eec3ad8e3f1ac23f0a7d1cbe31462399c7d58c1b18461004640868b0d1a3e8c6178a071ed632548348d6320123fd250bcdf317723d12513ca3113d631a46b88e65147e05745138f550b2a2dea6b0c4d5104e398a653cbe31052329a6dccf67199a3e447188c0b1fde326c61c8c511b722c1471d8f8b11162e2c73d8c810d16315c6b08f67181614c450b8f589ac334bc6438cde933f2f940a9899f1ac2272c4d74db999362f8c7f78ca51b723124697906f15d936e66dc8f671816337c5f189eb206a2cf451f8a071f3d36e66bc8df2a0df33347188c511cce3e4471d887d104e13545828f8b17163e74837868d190229d43458ad9172e2a8462b8db90a622a045b84b0597c620a44df4e1590fa30ba718cbe3141e38c459b8be308a2371c77b4c579c76339c6c2850f172e29d2718cbe308a23b92538ca71164638c2538cccd193636f46284e499946308c7244bb597c620a44df4ccf9ffe38a25f3c43517dd318e4639068942f285c7f88d791e7634425f5cbeb1b0d3cee5fb8f2917de3cf24f8c9e508a23b8c507824113e2213c6b84cd399a638ac5fb8f3a966b2cd44dc4e3198be38c24d7c5d520d12cc65988ff71fb234426b1cb3117162dcc5c78ad915a629546048e1e9f232f8c4f58bd31f222f4c5f18581142638fc6b18df3072628fa6b1cbe30b022f4c4fe89fb174a358a54ecc0b1ecd2c4e54e8b1296633e2c5988be3141e37cc5f1882917a6366c51f8b5b1eb530f661e8ca7142232226d6cf7b1fd52cc67c58b311b5a2f8c4f58b3117a620a45af8a0f1b4e27fc03e84c10c9e3b5c79389b89b5b2f8c7c5882917a630e45af8da700fa3d1259eca130b0227fa598cbd317c62cc47ad4ee196aa279415c8ee09fdf3fbc5f18bdf167a36b2714cebf154e38ac71489af20b6318a7f7cbe31fde333c5f34ca793d62d440738ecf02ba35c2667cbe301fe333c65389b8966b3e845854ca797c6283c6438a949be319447088b850c8a2de46f84ef381de28fa5f3cccd1ece30e4667902b18a22f9c7798bc5194e3d9c71d888b1cf632043458b8b199e302c5cd8b351c76222c73d8c810d160cdc5c58ccf176a173c4628be314e203fc62b8e15160a3a2c7ca8d01191e27ac5078a6716522cec52189eb079221f410a8f3f19be312469784ad1ffa1a8457680991506397a79fcc8f13d6283c5338b291e7e38cc6fe89a11f9a302c6184b3b9676337c6aa8f3f1c66) (ReplayFast.packedGroup 6 0x310c7b38337186e1a345798c490aae326c61c899115962b745708c991a462e945b18e1f1c5240245319069155e359a7fccad51ff12b4e5288c4113d6347a519cccd1886325c62485571466310c624855717122bec8008ad3102231045d28e29119e2c6c3408ce91bc22cdc6a94ad397c6310c5018b8915a6310c5c48a991d262f8c5018b8915f62ebc5cd8acf195a33ac5c48c030c6210cc7a38ec49d2731047498a5b16ea3bfc54b8eca9d27310c62485571f823a4c5c48afb175e33aa569ceb9195a2b3c5cd8d9d1c5128ce5738c9b18a228cc6878c5902ca310450789eb1a3d2b5656a8ad314a9274e4e98ddc9b43310c75c8da11a2e31024c8c9911d7e416c0878e2b19b62f92519cc43192e2e1c57d8cdd15ce2a6462c8bed1f2e3fe45ee8c811802002c7658d0f141e28cc81a8eb91ea212d48244eb3988618c475c8f5108663aca519cc431892155c61d8feb13ee193c5194b9b973614c46c2868b190239ec74b4ee39d2e002a714cc431892155c7718e289a2f2dcc5c486311d8a345c52f8fb4952f2dcc1ae84b5152e3e725bac00b16ea320473d8e969d273a4c7d98afc952f1a346008a971592377a5bacac716e933ae6218c490aae3504771cc9b1871325e64b8ee3191f323c675810f191d33ae6218e0b19d631242ab902b1b8e31047828eb9134628dc64d8c391ec1373e2288af2991f310c7b38c490aae323c6e78c43175231242ab8d39170228147ae4d399886053462485571d9619f44bc8d39140636f45fd8e25199a2ea44a48dae97f72b9c6874dcf9b9e2fec75a8bd6991f2f4c5798d81191d36be774837d0eb636a2771cc9717963b8c6668c43192e2f2c6248557079236bc5798c9b18a22e1c60a8337190238dc5418ae718b203fc6ab8c409b5f310c64b8bcb1892155c6d7800b19022acc7c54daf999a375464d8c509dc7310c62485571c1640046408ab298271d6c02e8da8992f325c6098bd91b7a2bca609ce2f192d2f666668c43175231242ab810f1b9e2fec75a8bd89c5f310c62485571c5e326c61c4e2f93ca38bc609899b1dc62e943728dae9c5f279471789df1722323a717cdc71c5d325e6218ccd1892155c64b8ccd188631242ab8fb118e2326c6284fb198da310c6668c490aae3ec45e98af3193631447fb8b269f63310c5d78c490aae3e2c7d88c4317c6160c5c383c9029a3b2c0058ca3152a320457390271566310462c86811572343c7ee8f3917be2b3c5478b4316c6336464c4fb19a82326c61c4c97992e31c464d8c50992f310c75c8c971f622f4c5798ff7164d35c60058e0b1bab2e1c6ea4c97988633346248557193631427d8cc430b062e1c62485571f62382c61d8c811fd6409c4f48c41174a325a593c9eb164e283c6b882b107263cac5ad8b631fb6265c77b4ff78bba3fdc2b58e2718b21a344458e7a9f17310c6668c490aae326c6284fb19886160c5c38c490aae0534765800b1902326c8138c3918823afc7498fb115f935066218be31892155c61d8d411ec12a56005867d19023472621cc4317c70e5c4ddc9bb17c62a547c589eb1dc237cc05889b916a2039c5d28ed69be72f8c6f98b791b7a34a466549bb97c62de47708df3136a26ec6de8d291f2a366c08789b917723cf26cdcbe316f236f46948be3199637ce54a8f8b105237cc5078d9b147e2d6c32d8f5a9dc3333454a8f8b16f23b846284a95999a2a547f789b916f231444f88be29fdf2f8c6668b791fde2cc46978557193627c46284b3196622e2471d867d1d962eb45f18eff09c636e42988bc3136e29d45078a23172e361c5e78a7113f637cc7bf8a3f07263f3c2908e1294e32de45384e3b999a36e429889b716622de471d8beb16862e5c0fc8a7517c63bfc0bf800b12f229dc69c8c451d0a3e9c7338ff516f23a2c6de8d289feb3fd47aa878118be31242ab900108a22f625f5c9b71c7636e42988bc316622de45f58a7515b22a845e28a7117c536e66dc89b716622e2462b84e31c761a2c62e8e8f161a0adc5858e8b1a2233047428b131f4e001c651899119d62a6477f8ecb17c629d45ee8433141e2b645cb8fcf14aa2eec3278a911a8e2f92585c9b716622e2462b800719462de461c8d291d6a2f8c81c8b0a9d1f26dc5988b8918ae001c6518b791d1e30e46948a1d1d6a2c2a747c9b716622e2462b84e3000e328c747855d01623e9c7b08ccd16622de46dc8eb51dfe3ba453a855715b22a846248bc50b9e317c0718b229d1f36e44db8b311712315c27180071946332c6888cc11dfe3b2c5f18a7517ba05345078b971d1e3f3c3278c12952b2f8c5bc8a9508a234a45fb8c871e8a33345dc8c8717ee2a545048e3b1fde2de42288c511936155c6978c491a522f2c6dc8d951b5a296c23f8aa5178614c479e8af51a6536b66438bf71fd6332c6d68f129e8b3a2c8348dad95ea37ca605ce8718c63f5a54aca0f190e2a52733cdf11c752de65bc8db91fde399c6058c491a5e36b44dc8c391e8a34446f98cc11b7e296c610863108fe0cdc60080131a8e2f8c04684fd13d6283c57685ef1cc936fe5bc8dad137230e47a28d11198237cc7f78c0b1a5e31247338db91b7e160c7ff8d9509260cdc6118feb08022f8c4f58f7f141e39945dd85ef15da03f46c68d4917862ec41408c5f1c762c8c6168ae31ac20b1c290817d17ba2f3c68388e11c25))) (q (q (ReplayFast.packedGroup 6 0x3bc5d28b7a9a7f31242ab8c9b18a140ee64b903b20c234fc10a8b8b147a28ec2c18f650d1a0cdc7108cc51892155c64d8c3917a63e4c60e82f506fa36a46528adb1a1e33045ee80ef1b66279c4e18ab11c9a3b5269fcd3f20c132966528c9d1426279c36c8e5f01fa310436f80ff13fd34fe5e98c490aae326c61c8c4313e634fa63dcc490aae326c6284f6997a6312464b855720c23da44088c9b188630e463d4f6997a6325c62490611f2628f451d85571ed21a347108f69066e33143468b8b183a0bd41be8c131406389263dcc7b1a7f34fc7f54b63992e31245b18a9d19be28446248557193630e47438e289423312464b8b63153a337c5f68a1115ce3eac4458ba51f962ba27d5cc490aae3eac60e8ba51a95284664b8b631422312454e8cdf17da3cac61c8dab16693cae5f68f2b11163162795cf2b18c638a2795cbed1892155c6a58fab183928466248557193630e464b8a9d19be28447958d0e9d0f3a1c5b690689f9733044f38fcb17ba32240dc8fd71c5128466318e289e57279c7e58f2b0372284476b8fe3166e41a44e48e0898c73a1c6314fcb81de1ef45bd4b13962631242ab8feb18763f2c6784b35966a3eae75c8b8b16e63eac3468337190233143458fa71c4a1d6c6f88e069f4f3e9c5cc8ac71c2229545c78e2696c7312464b8b590aae2d8c69d8b63147a28ec64b8e0b1c9e3d943468e211cba3d94640868b066e1a3410a858317161d5c5018bcb1ef631045418a8701fe397c6878ae917c22b0c5608cc114362a245ee4e5d9d72268c6248b5920c2310c4f38e5d01ee3fc2727cc490aae326c6284d3b95ce326c6289061188634ec7278eb913ce268c72e80f71fe134ee5738d3b18b1393e7bd8e4f188134ee64b90611892155c64d8c391a763afc7f54ff19fe2324c80c4e0b9c162f2c5048fc91892155c64d8c391886418463d8feb198e30d47b94e079c0e389a7e4c493147628f47b4868d1c420f2419b8a031c4a2a0c7e44e0b9892155c64d8c509ca73d946008013147628f43468e21066e08542c18e52a077310c64b90611a7627cc7f54b6396c631242ab903b192e382a81dcc9b207631425b1cc49192e2d642ab8b63147a28ec6248c9716b22a8c7b2868d1902388434589c51d72268c656904d159e2cdc5a18e3d1b3a414c66f89e71cba03dc5d28ecc96c7326c628906113ce2d8c5738f7b1882343c5078c6917bd2d8e75c89a3209a397459b80f7174a3b32634cc6916c63caa71ecb8b102238f24e2ca031eca30040098c810d160cdc34682150b061d5c4e28a5b1882351c54186811776397c5d9905d1c4a357c5618bc319cd394e3ab8c490aae271452d8d47174a2a0c543864b1ca641846a58c1c954731242ab8c9b18a140ee64b90611892155c64d8c3915ce34ec7f58c591d7f41842c18ebf1892155c81d8c7b15462bf47b090271ece0f2419b837d1aad34ee4f38c490aae326c61c8ebf198e38ac7b98d3b134228ac7954be197c238945cb8ac31b0d382e62485571c16400462190611892155c615858317160f2450190270d1a0cdc7128d5706fa3e8460e4c2b988231ec3408feb1856331c61ac9a11bc14006624855719363142705ce0b187640047e08c3519023fac5c58583204e31ea4f9c9a313e62bf45a78561200531ee81d899b18f62bf264bcc490aae325c64d8f311e5a3f644da8c2b20b637546288c8f17b238ba6eacd711baa320468e867c992f325c5198a1d1b9e37b47144a1d9466325c50e8a0714122ea4624855716a62e047744a1d992e28cc6f68e289cff268c73f4b539892155c57d8e2916a627545d48a1d1da22e9c58d8a3713ba26847008aff16563dc46b383291d6939fe1a48a369bdb2d4c7724c8393d6320a621cc431bd930ae6218c2b1ee531ee6218c7a9ecf3d9c6218e7e9b3b310c6ce4ee99dd233327b8cc431ee23c324ddc9bb1a1530d67b38c4318693a266218e88a0c3310c8308f66981b2f8c6064d679ace3d9a4e7cbe3139d2b3e5f18ace9d73310c75c4c4998863122628cc5119993cc66218f30993b2f8c64e4c419886310260ecc1d1ecd2fb66218ccd1892155c64d8c50946733346218c97162631242ab8a3317962fb46668c4314662f2c64b8c490aae2e244c88af3193617742b58c5113a603fc6208ad30c623b14713868c9323310c5c48bcb1892155c57d9001140626444c98b891532296c5ba8eff152e3b2a4c9c99317123ef43188b9b1d8a1a34640800b1dfe3a9c77d8e269323310c5048b891892155c57d8c3b1fd62c1c7144bed95ce326c61c8c51170e2fb45e98af3132230ec62c8a0501fe21f47cb8c41066e3bbc6d08cdc9ddf3bbc7f58aab17c62f4c799808d193a17bc4f58e3e97db310c5c38c971892155c64d8c3919ba2b9c5e58afb18b221f47cb8bed19022f740058ecb1a1e03fc6208b3d206a3aca59ecc43167a2ebc6218c490aae30ec7f589f71c52267c6a04b3da06a3ae2777c9f70c9e38fa6d0cbe307261a845ee8c9d15b63582555ceb913d62aaa4c9cc431b3a38a2569cc431892155c61d8feb14122c1c7144a33999a310c64b8b131892155c5198af3193631445b98b8715a6310c62485570bba15ac4e98c3b13263fac6d088111dde31026d0c5dd0ad62f4c6d089eb16792b4e5738a0f18b221f45698c4315e631242ab8c9b1872264454c868d1ff2) (ReplayFast.packedGroup 5 0x2ff42c189d9177617bc7854fe98926343c4ec8fe902ca0adc79b8c2308022c345e1833717fa02c462485571f82273c7f58f131c5603746be8bc705123274254823309aa36da785cf0b193a0a0411984d51ac23fb46db86591b75273e4e0899b160e3cf43278a92960f266c58389cf17623c2a628cc490aae326c6284b8d94d234fc5c68b8716e608ec7768a7b14fa374c6e88ab51bad3c6e69f8e850d1a23e42c389b11e3602c45b54be9938234fc61c8f1301623faa712cd3f1e6e1a3475c8e250b8629fc5f44a6794ce34fa4e0c9c11a7d29a65348d3e971b2e3469f4a6b94d634fe69f8de116aa0ae47724de19a7e378421a8de113ce34fc5a88ba51dad37865f690611bc232ec6b88d3f1a7a31045c38a9916e62f44638810f19062ba45288b010d19378675c8de119ae2c4c5e98d3f16be3f44714847f0c6231242ab8b87021e30ec52d8d3f16be280c5ab807d1b4e35cc5e58bcf1d8a1a3419b8c01198a004c79a8d4714a621f414b8c1d1cc61bdc22789ba9fa331043b485db1b4e2d5c7144b1399ae2c4c69f8fd11c512c0656a8b00997734fc69e8c41140632ec51d8a3d1e6e1a3419b8e211c4a0f245418d5699772c4c4f4887b197638a26b8cd711c5234fc69e8c411d6a2db469f8c490aae326c60e8c3920d2136c58d8fde99072f444148c829ae334fc6b889bf19022f2c5594cd79a7e2d7c66b8c410ed23aec3408ef713be310c5068afc9bc3378469f8b5f14062bec7148b571d9631041de8ee30ed2369c74189531982343a57dcb871bc22bec7988ceb1d7133067f28cc09dc72f444148a0f13d6347a765ceb9170e2dcc318847f1d9629444d88ee31831378669f8b5f1ae232045598f37179631043408ebb1dee277c6f08b1f18862bf2765ca5b15321a346408c231802002c0098ecb1f36351c6ee88811f593ad675a823b1666002a66bca3d14763cdc34683371c420f245418d571406335a69fcc49188634fc54e8c9716b2268469f8a9d1dce36cc4f28d311a25268657e89a113da1a444ea49ed93da2d3476780971eed27564f68b4d13aa3b3404b80f719fa28147ed4a9d992e418269fcc49192e34fc54e8cdf16c62f4c6248557193630e46058e289a7f2d8c69f8c7b20761d5c2c18215192e418451e8a3b17a631242ab8f93183a2e0c68d868d066e388466282f506fa36a472f8ac31406389269fca3d14762d8c5e98c971892155c75c8d3f1ed2394c8308f93183a346c3468c811c420b242318d6a9ed32f4c7b48ae719ba2f2c5938d0e99bb3da4624855717a6325c8308f93183a2e0c4f38cdd0b0628f451d8c150d1a0cdc7108cc505ea0df46d48adb17ba)) (q (ReplayFast.packedGroup 4 0x31242ab8fc1193630e473f8e2b18ee3cf269fc0b11a7d31466288dc717da299c75c8c490aae314460689c7202d2fb60588d3e98a331445f68e891a7e2e1c742868d14d229445b58abc94d329a45358d3f170e3a143468e8d1ce23e6478d8b8d13623b1c5b5cd3f1d0a23e40588b6a9d1334fc7448e6c98a341844e08c511c4a31b46208c490aae326a620cc39188234fc6368f370d1a386c4d683370926268c2c180b113b231242ab8fc118b205946e68e59193a35a45738f130a1a2a4c7f58e2b0a1a0a24696807d01ba35f4687888719813c4e4e08f1313b63faa62ccd3f13b231646418ae8988331046ce8ebb13d2401479e4ebb9a7e02c462485571f8238ac7f54e259a7e314405889d91892155c7128c411d7634fc6288e25188227644f58a0f01fe347a75dcae71d7631242ab8fc1134a38ac7f5899b174a370275dcebb193630e272cca671cb22ff411984d51fda358469586591a852b9e5738d0e9d77270475d8f3c98b32b9c62c4e259a7e3ae44ec8c490aae38947f48ae7193634fc61c8f3702ca2e9424982b7184610045868bc3016231242ab8fc117d227045838fc51e792fa67f58be91c562c6c5ab8ce49fd3389475c8c490aae3fa464d8c389fd334fc4e08fe91a7e37342498d0f02ca0adc79b8c2308022c34640831d066e) (ReplayFast.packedGroup 1 0x1061138231242ab8c9b1872321c5d28fd71fc63cf2643cc8720c341846288d3f1382))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000000040180060100000000040462000000040400800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000000040180060100000000040462000000040400800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b48 : plus l z d 48 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ _s 47 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  have b76 : plus l z d 76 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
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
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [5,8,34,47,58,66,97,101,102,106,114,152,161,162,175,176,186,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b29,b33,b48,b50,b51,b53,b57,b76,b80,b81,b87,b88,b93,b117,b120,b121]) rfl
