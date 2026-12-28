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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 124807791796355)) (leaf 54494462076)) (.fork (leaf 56548065) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4555261)) (leaf 56892171)) (.fork (leaf 70927023825015) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 136903762043093)) (leaf 4407783)) (.fork (leaf 4243795) (leaf 55990941))) (.fork (.fork (.fork (leaf 53926305) (leaf 109410601984131)) (leaf 55433817)) (.fork (leaf 37934560485379) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1084509830141125496230477217846)) (leaf 124808194449539)) (.fork (leaf 444985893593) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 51809779796) (leaf 437468783299)) (leaf 846815668756404478836625424406)) (.fork (leaf 99517816021045) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 56875785)) (leaf 110512261111943)) (.fork (leaf 58022805) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 136905641074869)) (.fork (leaf 54532587) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 136904835670185)) (leaf 4497955)) (.fork (leaf 42334217707533) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 140203907735783)) (leaf 4227333)) (.fork (leaf 4473335) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4342041)) (leaf 120407194820635)) (.fork (leaf 53008689) (leaf 55530236715013))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 5218911)) (.fork (leaf 131407143526567) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4325753)) (leaf 56171187)) (.fork (leaf 136905641205941) (leaf 56498907))) (.fork (.fork (.fork (leaf 54352341) (leaf 53332287348761)) (leaf 44535523156043)) (.fork (leaf 4424105) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 88521357615247)) (leaf 105015105904687)) (.fork (leaf 57613155) (leaf 24740957921293))) (.fork (.fork (leaf 55614063) (leaf 4325717)) (.fork (leaf 35737416605737) (leaf 1030033819615609698665949691936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 35736342749209)) (leaf 29140078370853)) (.fork (leaf 1252872095844639916863203786938) (leaf 475322802985))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4440525)) (leaf 95115071070253)) (.fork (leaf 1228113899115946189564484649072) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4538831)) (leaf 53332555767885)) (.fork (leaf 4522451) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4456849)) (leaf 1064700371882249584611865968782)) (.fork (leaf 871577492225609516479488393248) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 107212249784323)) (leaf 52822711)) (.fork (leaf 4276505) (leaf 53401953))) (.fork (.fork (.fork (leaf 57285435) (leaf 87421711769627)) (leaf 1138976170883411369896696709196)) (.fork (leaf 56908557) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 68727732084829)) (leaf 140200686117039)) (.fork (leaf 53823291506) (leaf 95119232573485))) (.fork (.fork (leaf 4424097) (leaf 132507191861423)) (.fork (leaf 4522421) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 57990033)) (leaf 48934106603603)) (.fork (leaf 128107132035269) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4260137) (leaf 132506252353737)) (leaf 671)) (.fork (leaf 136901614297269) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4571571)) (leaf 96210556149799)) (.fork (leaf 56187573) (leaf 70925010083873))) (.fork (.fork (leaf 134702591025205) (leaf 891386950410734484999266435112)) (.fork (leaf 4243763) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 42334217674757)) (leaf 58006419)) (.fork (leaf 4440475) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 33538661785629)) (leaf 132505178595473)) (.fork (leaf 4358501) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4366867)) (leaf 53332689952847)) (.fork (leaf 29138736029701) (leaf 4587991))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 65424633258007)) (.fork (leaf 4407759) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 53332690001999)) (leaf 4456887)) (.fork (leaf 732911281978543932467369525284) (leaf 4342113))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 643)) (leaf 55056939)) (.fork (leaf 631) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 461630923525)) (leaf 114912455172233)) (.fork (leaf 44) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4538779) (leaf 47832447000599)) (leaf 435857973953)) (.fork (leaf 1163737994057491022556762914902) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1138976170440675999679115264076)) (leaf 53332690001951)) (.fork (leaf 58203051) (leaf 4440517))) (.fork (.fork (.fork (leaf 435992208065) (leaf 99517815234611)) (leaf 1084509830362490931463398277174)) (.fork (leaf 83022322917507) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 1247920940039705221737177874552)) (leaf 123709622509769)) (.fork (leaf 4211071) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 99513654550581)) (.fork (leaf 4210967) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 443375084243)) (leaf 464718308107)) (.fork (leaf 53330676293661) (leaf 4424073))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 47380054034)) (leaf 85218258313243)) (.fork (leaf 70927023611969) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4571575)) (leaf 4276521)) (.fork (leaf 131403384741935) (leaf 139105066262651))) (.fork (.fork (leaf 49796268086) (leaf 96218610196615)) (.fork (leaf 35737953558581) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4358445)) (leaf 443509318355)) (.fork (leaf 4530727) (leaf 54483429))) (.fork (.fork (.fork (leaf 476933612333) (leaf 136904835899561)) (leaf 125909315919971)) (.fork (leaf 841863304062539150880236142612) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 86322064891931)) (leaf 101717107974313)) (.fork (leaf 4374813) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 53565813) (leaf 452771472107)) (.fork (leaf 139100905971885) (leaf 4506059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 66526963769429)) (leaf 57645927)) (.fork (leaf 1119166711812874212685653246020) (leaf 127008023109831))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 99509896421429)) (leaf 452368769771)) (.fork (leaf 53331750035473) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 105015105904783)) (leaf 955748349207967563039883952259)) (.fork (leaf 134706081079523) (leaf 4587979))) (.fork (.fork (.fork (leaf 122) (leaf 4473257)) (leaf 4243739)) (.fork (leaf 473846227747) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 14844950634499)) (leaf 4309253)) (.fork (leaf 4571529) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 732911281978543932467369508872)) (leaf 4358451)) (.fork (leaf 123709085196433) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 4440501)) (leaf 931005867666333555936184696888)) (.fork (leaf 31339638497305) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 53017886822) (leaf 4276563)) (.fork (leaf 35736342732817) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 127007486189767)) (leaf 4227413)) (.fork (leaf 106115691372719) (leaf 56711925))) (.fork (.fork (.fork (leaf 4489723) (leaf 1158785629363652716749034913876)) (leaf 4456865)) (.fork (leaf 53959077) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4563499)) (leaf 131407277777123)) (.fork (leaf 443643552467) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 109411004637315) (leaf 43488321625)) (.fork (leaf 86322065793051) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 53328528744465)) (leaf 4587989)) (.fork (leaf 64328477483107) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 473711993635)) (leaf 4309293)) (.fork (leaf 101716973494325) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 53331750412305)) (leaf 4596271)) (.fork (leaf 58384693) (leaf 54319569))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 18143888220177)) (.fork (leaf 58186665) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4588003)) (leaf 4407703)) (.fork (leaf 792339658304644129070137147440) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 118211393151111)) (leaf 1109271653573455062324326301760)) (.fork (leaf 52212482138) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 128107668906181)) (leaf 639)) (.fork (leaf 1049843277800734667185862017064) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4571523) (leaf 112705378295877)) (leaf 41877512257)) (.fork (leaf 48934106505241) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 970595771292620742025836265480)) (leaf 55253571)) (.fork (leaf 44535388905489) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4292941)) (leaf 135805190037671)) (.fork (leaf 101716972740661) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 46734412161093)) (leaf 822024830477183337389646970892)) (.fork (leaf 4489725) (leaf 463107498759))) (.fork (.fork (leaf 136905372803241) (leaf 68725718491165)) (.fork (leaf 72019286728707) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 45099130993)) (leaf 132507192058031)) (.fork (leaf 92918464454791) (leaf 43085619283))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 464584073995)) (leaf 53332287332425)) (.fork (leaf 58399683) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 457335431929)) (leaf 46843117578)) (.fork (leaf 57105189) (leaf 4424081))) (.fork (.fork (leaf 4571585) (leaf 4506063)) (.fork (leaf 455456154355) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 58384671)) (leaf 45501833335)) (.fork (leaf 575) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 70926889590881)) (leaf 87421577486363)) (.fork (leaf 130) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 141304358904033)) (leaf 85214231765019)) (.fork (leaf 99509359501333) (leaf 53328528777233))) (.fork (.fork (leaf 42682916941) (leaf 18144022437911)) (.fork (leaf 68726792233005) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4243717)) (leaf 827006209981051255601953816590)) (.fork (leaf 4243837) (leaf 4235779))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 57629541)) (leaf 4555235)) (.fork (leaf 141303956250817) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 127005338443943)) (leaf 99509896388659)) (.fork (leaf 117111747322053) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 841863304062557166928214392852)) (leaf 35737416605713)) (.fork (leaf 35738356211759) (leaf 123708011454623))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4211019)) (leaf 121509793849421)) (.fork (leaf 457201197817) (leaf 4243789))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4260113)) (leaf 470758843163)) (.fork (leaf 48856629288) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 125908377215173)) (leaf 445254361817)) (.fork (leaf 1005271995260933923337441165334) (leaf 4227453))) (.fork (.fork (leaf 4440533) (leaf 48185458718)) (.fork (leaf 139103053652125) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1257824460501553204927940493436)) (leaf 58384717)) (.fork (leaf 461496689413) (leaf 4440451))) (.fork (.fork (.fork (leaf 4358521) (leaf 836910939368709853920291733522)) (leaf 53331750412365)) (.fork (leaf 4522463) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 577)) (leaf 4358525)) (.fork (leaf 45636067449) (leaf 64328208916533))) (.fork (.fork (leaf 4325685) (leaf 55827081)) (.fork (leaf 1129071441495703231432567619656) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 767577834835439091427274276902)) (leaf 4440573)) (.fork (leaf 99515801968661) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 4571543) (leaf 926053502972490749277473914966)) (leaf 58384669)) (.fork (leaf 4473315) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 69823216607263)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4358441) (leaf 56335047))) (.fork (.fork (leaf 107211712913411) (leaf 4473223)) (.fork (leaf 135805189939383) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 4374837)) (leaf 4505993)) (.fork (leaf 58384665) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4456841)) (leaf 1049843277800734667185996464168)) (.fork (leaf 121509793800269) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 140200686117047)) (leaf 1138976170883411369896697167948)) (.fork (leaf 140204578660475) (leaf 442032743119))) (.fork (.fork (.fork (leaf 48453926946) (leaf 55531042086981)) (leaf 121510062301261)) (.fork (leaf 136905372803273) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 67626072694811)) (leaf 139103322218701)) (.fork (leaf 96214716899367) (leaf 42414448713))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 1129071441495734758279226654792)) (leaf 970605442699177659059233914888)) (.fork (leaf 59928820162629) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 58384737)) (leaf 461765157637)) (.fork (leaf 127007083520135) (leaf 4260217))) (.fork (.fork (leaf 35738356211743) (leaf 52228882915351)) (.fork (leaf 55401045) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(endC h 47 true (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 140204444672215)) (leaf 54876693)) (.fork (leaf 469013799703) (leaf 4424141))) (.fork (.fork (.fork (leaf 4563499) (leaf 125909316690019)) (leaf 56138415)) (.fork (leaf 132506789388457) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 85221748859011)) (leaf 58384685)) (.fork (leaf 35737416622125) (leaf 4456873))) (.fork (.fork (leaf 4506083) (leaf 96218744414255)) (.fork (leaf 68727329169461) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4342039)) (leaf 53331750412361)) (.fork (leaf 1134023806189555049689116655690) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 871577492225609516479219892256)) (leaf 54680061)) (.fork (leaf 4243835) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 812149115899509319876720754696)) (leaf 111610833232003)) (.fork (leaf 120406926319643) (leaf 141304224751857))) (.fork (.fork (leaf 4424177) (leaf 69825498701855)) (.fork (leaf 96217938911367) (leaf 88521223397525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 1163730740281207899548793618518)) (leaf 68725718556749)) (.fork (leaf 47834058006599) (leaf 4211015))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 18144022454287)) (leaf 123709890928845)) (.fork (leaf 132505178595533) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 96211495673871)) (leaf 136904835801289)) (.fork (leaf 53332689936415) (leaf 4456897))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 56351433)) (.fork (leaf 61026049810471) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4227369)) (leaf 70926620958785)) (.fork (leaf 55528894341157) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 127005338427527)) (leaf 4227357)) (.fork (leaf 935920755438411884356153589818) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 121510330736797)) (leaf 58383297)) (.fork (leaf 439213826761) (leaf 4440469))) (.fork (.fork (leaf 135805190037703) (leaf 58384727)) (.fork (leaf 122606352326811) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 118209782145159)) (leaf 4440531)) (.fork (leaf 141302345474209) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4325757) (leaf 135805726941411)) (leaf 74225826193411)) (.fork (leaf 1030033819615609698666218127392) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 4407755)) (leaf 629)) (.fork (leaf 44535523123217) (leaf 4276531))) (.fork (.fork (leaf 57056031) (leaf 440690401997)) (.fork (leaf 4309265) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 469148033815)) (leaf 693292364427837485998026178568)) (.fork (leaf 127008828317795) (leaf 4227433))) (.fork (.fork (.fork (leaf 4407775) (leaf 4227381)) (leaf 4325655)) (.fork (leaf 4276533) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 58039191)) (leaf 131407143362735)) (.fork (leaf 4588027) (leaf 125906229502117))) (.fork (.fork (leaf 130307497500845) (leaf 66526963769417)) (.fork (leaf 4227353) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 50064736314)) (leaf 136905372803303)) (.fork (leaf 4374801) (leaf 4456919))) (.fork (.fork (.fork (leaf 4522401) (leaf 693292363247137775041065943048)) (leaf 30238650343447)) (.fork (leaf 4424133) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4292891)) (leaf 1084509830362490931464203714614)) (.fork (leaf 1247920940039705221736103870584) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4292895)) (leaf 24740957888517)) (.fork (leaf 105015105871919) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 66524279136309)) (leaf 98416693764227)) (.fork (leaf 4489679) (leaf 58384695))) (.fork (.fork (.fork (leaf 55450203) (leaf 66528305913909)) (leaf 4473301)) (.fork (leaf 583) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 64328745918563)) (leaf 53330676293649)) (.fork (leaf 4235779) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 57729796874309) (leaf 4522419)) (.fork (leaf 114912858284177) (leaf 70926620958809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 56154801)) (leaf 4587977)) (.fork (leaf 4571573) (leaf 55777923))) (.fork (.fork (.fork (leaf 4292893) (leaf 120406926254107)) (leaf 96218475782191)) (.fork (leaf 100617059360903) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 136904835915945)) (leaf 45631544647683)) (.fork (leaf 53330676293663) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4292987) (leaf 54335955)) (.fork (leaf 100615985488007) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 141303956299993)) (leaf 4260193)) (.fork (leaf 57662313) (leaf 4227345))) (.fork (.fork (.fork (leaf 4587983) (leaf 1262776220732490710621275799678)) (leaf 139104127393965)) (.fork (leaf 58384761) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 53332287234073)) (leaf 140204578889919)) (.fork (leaf 53332555767837) (leaf 53188935))) (.fork (.fork (leaf 53332690051161) (leaf 742796666782183246296282071052)) (.fork (leaf 4538839) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 57072417)) (leaf 4506061)) (.fork (leaf 4292909) (leaf 4522493))) (.fork (.fork (.fork (leaf 42817151055) (leaf 69827109511223)) (leaf 4596271)) (.fork (leaf 4506031) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 53331750395921)) (leaf 4456961)) (.fork (leaf 70926889607261) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 450892194535) (leaf 140204577906811)) (leaf 141304224751809)) (.fork (leaf 665) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4243741)) (leaf 35736342749201)) (.fork (leaf 132506789404841) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4407727) (leaf 56515293)) (leaf 4456945)) (.fork (leaf 4424129) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 48934106112023)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 4473319) (leaf 4243757))) (.fork (.fork (leaf 96210421899303) (leaf 57731139264581)) (.fork (leaf 615) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4489645)) (leaf 1247920940039705215139034103928)) (.fork (leaf 812149115309177476872504115208) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 137997098901595)) (leaf 1143928535577245169356555534414)) (.fork (leaf 655) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 861672762837914890463374573596)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4325729) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 40132468775) (leaf 136904835915977)) (.fork (leaf 80823433846787) (leaf 96211495690287))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 625)) (leaf 4555181)) (.fork (leaf 464852542219) (leaf 478410187567))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 53975463)) (leaf 4301323)) (.fork (leaf 55530505150469) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 46173003905)) (leaf 134705544077493)) (.fork (leaf 4325697) (leaf 120406925860891))) (.fork (.fork (leaf 4325683) (leaf 139103053717709)) (.fork (leaf 53331750395977) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 40266702889)) (leaf 645)) (.fork (leaf 4276601) (leaf 681))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 66524279119897)) (leaf 4456953)) (.fork (leaf 437334549187) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 673482905652448238364382052364)) (leaf 439079592649)) (.fork (leaf 4276565) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4489665)) (leaf 35736342700049)) (.fork (leaf 85214231748619) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4489713)) (leaf 40669405231)) (.fork (leaf 141304358985951) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 51129505521691)) (leaf 31339772813337)) (.fork (leaf 4210975) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1049843277800703140339202981928)) (leaf 4342043)) (.fork (leaf 693292364427837485998026178580) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 44964896879) (leaf 4538755)) (.fork (leaf 1119166712108040132263515553860) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1143928535577249675704961974350)) (leaf 46732801122309)) (.fork (leaf 822053845287203943693542834188) (leaf 53746059))) (.fork (.fork (.fork (leaf 4227393) (leaf 4374849)) (leaf 132506789159081)) (.fork (leaf 85214097530891) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 649)) (leaf 114912724066449)) (.fork (leaf 66526426865689) (leaf 4522489))) (.fork (.fork (leaf 55531042021381) (leaf 476799378221)) (.fork (leaf 437603017411) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4292989)) (leaf 1143928535060736335292688089166)) (.fork (leaf 34636696870935) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 458677773053)) (leaf 792339655980340863884071403552)) (.fork (leaf 140204713140347) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 68726792429613)) (leaf 653)) (.fork (leaf 4456905) (leaf 57252663))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4424117)) (.fork (leaf 5014110) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4522495)) (leaf 4407731)) (.fork (leaf 51407077454) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4506097) (leaf 4465183)) (leaf 599)) (.fork (leaf 105015642808479) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 53332287348821)) (leaf 4325661)) (.fork (leaf 1079557465668652625655670014100) (leaf 121506840682651))) (.fork (.fork (leaf 4571561) (leaf 812149115899509319876720771140)) (.fork (leaf 1059748007188411278803332268172) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 46574649350)) (leaf 105015105675311)) (.fork (leaf 53795217) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 56367819) (leaf 931005867666333557036501762104)) (leaf 136903762026697)) (.fork (leaf 55073325) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 5021876)) (leaf 4407799)) (.fork (leaf 128106594902153) (leaf 51272843340))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 1247920940039705221737177612408)) (.fork (leaf 822053845287203943693542785036) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 53286355050)) (leaf 95111849811981)) (.fork (leaf 70927023349823) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 70927023824991)) (leaf 473980461859)) (.fork (leaf 4211023) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 34636696870927)) (leaf 454248047345)) (.fork (leaf 1143928535577249675705230868558) (leaf 470624609051))) (.fork (.fork (leaf 112706183635021) (leaf 85221614641283)) (.fork (leaf 56531679) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 822053844696854088489839919116)) (leaf 69827243532351)) (.fork (leaf 48051224604) (leaf 4407751))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4243805)) (leaf 4268551)) (.fork (leaf 593) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 140204310323383)) (leaf 52231030431771)) (.fork (leaf 130303739076653) (leaf 4456911))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 88521357615255)) (.fork (leaf 141304358985975) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 85222151577731)) (leaf 457066963705)) (.fork (leaf 54663675) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4538837) (leaf 4260167)) (leaf 42336097181701)) (.fork (leaf 95117218521101) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 53332287299657)) (leaf 35737953542169)) (.fork (leaf 58384725) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4440523) (leaf 56924943)) (leaf 110510650499207)) (.fork (leaf 4432411) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 438945358537)) (leaf 134702322458677)) (.fork (leaf 100617059377319) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 42145980485) (leaf 1228113899115955198962762645616)) (leaf 455590388467)) (.fork (leaf 4522457) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 55040553)) (leaf 469282267927)) (.fork (leaf 96214716899371) (leaf 4342033))) (.fork (.fork (leaf 136901614280873) (leaf 38655893521)) (.fork (leaf 940910596906454227163330347068) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 13 4 (by decide))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 35738356146207)) (leaf 1015176725534081272640691126410)) (.fork (leaf 53205321) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4243787) (leaf 29139004465157)) (leaf 70926889394241)) (.fork (leaf 140204578824383) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 44535522664463)) (leaf 4260161)) (.fork (leaf 4374789) (leaf 451160662759))) (.fork (.fork (leaf 4391269) (leaf 1242968575382764907674482425974)) (.fork (leaf 635) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4440571)) (leaf 69823350956063)) (.fork (leaf 99509896388629) (leaf 133))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 85218258296859)) (leaf 463241732871)) (.fork (leaf 4555177) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4473303)) (leaf 55958169)) (.fork (leaf 4432411) (leaf 4334095))) (.fork (.fork (leaf 31339772813353) (leaf 125907840344261)) (.fork (leaf 812149115899509316028228730888) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 131403384938543)) (leaf 123705863938193)) (.fork (leaf 4276503) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 53598585) (leaf 53332555702301)) (leaf 4571537)) (.fork (leaf 76425118900227) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 58219437)) (leaf 136904298930377)) (.fork (leaf 50601672770) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 58384741) (leaf 4555257)) (leaf 119311441764553)) (.fork (leaf 141302345244833) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 87421577420827)) (leaf 57088803)) (.fork (leaf 647) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4325659) (leaf 54499815)) (leaf 67626341195803)) (.fork (leaf 46734143692805) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 117110136348821)) (leaf 114912858317001)) (.fork (leaf 641) (leaf 4260119))) (.fork (.fork (leaf 4587973) (leaf 55024167)) (.fork (leaf 4571527) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4522453)) (leaf 98)) (.fork (leaf 673482905652448238364382035976) (leaf 4473289))) (.fork (.fork (.fork (leaf 58384681) (leaf 58384705)) (leaf 140204444672231)) (.fork (leaf 112711552868493) (leaf 114909770817673)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 141303956119769)) (leaf 51944013910)) (.fork (leaf 113809185431687) (leaf 4391245))) (.fork (.fork (leaf 138003407790235) (leaf 4555191)) (.fork (leaf 132507057627309) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1178586625400023222798062420060)) (leaf 61026049810447)) (.fork (leaf 141300197695649) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 1030033818471898054197563752480)) (leaf 4407803)) (.fork (leaf 4506001) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 443777786579)) (leaf 99513654485013)) (.fork (leaf 123709085556881) (leaf 5014111))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53002939)) (.fork (leaf 99517413531813) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 109411541508227)) (leaf 53778831)) (.fork (leaf 130303739125805) (leaf 66528440295513))) (.fork (.fork (.fork (leaf 455724622579) (leaf 53762445)) (leaf 250)) (.fork (leaf 68727597867061) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 445120127705)) (leaf 4530727)) (.fork (leaf 95115071037453) (leaf 4260175))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4407779)) (leaf 57269049)) (.fork (leaf 458812007165) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4374835)) (leaf 965653078595662189055595044870)) (.fork (leaf 4391295) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 132507057823917)) (leaf 53582199)) (.fork (leaf 88521223397517) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 72018481422339)) (leaf 673482905652376172523805573128)) (.fork (leaf 66527500738601) (leaf 58384657))) (.fork (.fork (leaf 44535523156041) (leaf 114912858317003)) (.fork (leaf 24740152582149) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4489633)) (leaf 132505178546321)) (.fork (leaf 4210971) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 54696447) (leaf 54843921)) (leaf 871577492225609516479488393296)) (.fork (leaf 458543538941) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 30239724216359)) (leaf 4522491)) (.fork (leaf 4407767) (leaf 58384765))) (.fork (.fork (leaf 4538769) (leaf 4325657)) (.fork (leaf 1228113899115955198964373258352) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 454113813233)) (leaf 136905775440087)) (.fork (leaf 140203907735727) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 657)) (leaf 732911280207620468745741565960)) (.fork (leaf 4555201) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 106115557138605)) (leaf 53942691)) (.fork (leaf 464449839883) (leaf 26941055115281))) (.fork (.fork (leaf 67626206978075) (leaf 5021748)) (.fork (leaf 54303183) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 57730333745221)) (leaf 99509627953173)) (.fork (leaf 453979579121) (leaf 4506087))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4506057)) (leaf 18144022437905)) (.fork (leaf 931005867408065628105368862776) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 70927023808609)) (leaf 4292939)) (.fork (leaf 4456839) (leaf 4243813))) (.fork (.fork (leaf 95111044505613) (leaf 673482905652448238364382052360)) (.fork (leaf 4424149) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 123709085556937)) (leaf 57730333810761)) (.fork (leaf 4587981) (leaf 4276553))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 7129)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4497955) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 35736342732825)) (leaf 4399639)) (.fork (leaf 4588017) (leaf 55417431))) (.fork (.fork (leaf 118208171532423) (leaf 172)) (.fork (leaf 66526426767385) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 55630449)) (leaf 70926889607285)) (.fork (leaf 113811198697607) (leaf 4358465))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 633)) (leaf 4440493)) (.fork (leaf 473577759523) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4522395)) (leaf 4210999)) (.fork (leaf 136905775308983) (leaf 136904298930389))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 827006209390692394298373619726)) (.fork (leaf 792339658304644129070137081888) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304224686305)) (leaf 127008023060679)) (.fork (leaf 137997233119323) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 138003542139035)) (leaf 4522389)) (.fork (leaf 138003407855771) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 4268551)) (leaf 4571547)) (.fork (leaf 1158785629363652716749034520660) (leaf 476665144109))) (.fork (.fork (leaf 120407060602907) (leaf 141304358969537)) (.fork (leaf 127008023044231) (leaf 688339999733990172990103502854))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bba5c5c1c715dd2e260148aee970f1a0c5774b8586622bba5c1c4e915dd2e060bb8aee96ff0a6c5774af195de1d4c5784b7d95de111c5784b7b95de06c45784b7995de0de45784b7795de00545784b7595de1a4c5784b7395de0d045784b7195de1bf42ef4b6f95de0fdc2ef4b6d8cce01aa5b5c8d715dd2da6333884496cf199c2a64b658cce12641b24b638d6a2bc25b0c3ad15e12d7e01e8af096bb250c5784b5b8ca62bc25acc30f15e12d5e578802f051127fe4ff8af096ab2bc4344828896a7242c5784b518c4e2bc25a7c2d915e12d363c78af09697121c5784b49822a2bc25a3c84315e12d162a58af09687079c5784b4187522bc259fcaef0d2a2bc259ecaef068a2bc259dc7e515e12ce657884f715dd2cde57885c915dd2cd6578826715dd2cce578872915dd2cc6577841f15e12cbe57880bb15dd2cb6578891915dd2cae578863315dd2ca657882e515dd2c9e578849515dd2c96578894915dd2c8e578825d05112c8657887170511278e4f18af0963f2bc413a8aee963b10ac5784b1b81922bc258cc92715e12c5e31d8af0962b0bc45784b138f422bc2588c667037d2c363c3829695cf2b9c29d82d0961f20ec31c8501160e155420c8b0f15ce2aac580830508520b441a8853b08ae098c08f8b0c961f0b041cc82d0961b131c0ec4b0790262aac5834b0b84ae1c4454c8a9d10392c1e43e81d896032b8c4af8a1f143a09240b4867315d12c2657d89c9138e270458489c713822c0413d8a6514d22c1c2ea4b099252299c536827b0baa1a340584b0795da1a341138b05921e2c0e2a7894096032bec19c80b10e2a1a342a785d5128229bc1138aec95e7163c2aa841907320b42576c99b133a216c252807508a1271657e8afb138a13bc487854f0fbe02c45768941044e01d457984a5137629a413d4af38c5613bc487854f01621f7c57949c595f62bf43ef84ef016226fc4e28aff84f629942ea4afd8c562bee0f48af9933e267457c82a10dc61efc1858227125201d451e84a495f311444cd885b146e28e425289290bee0c2c3714af785820e6420c4af58baa26ec13d4af38baa2bb45378941094a089c03a4aef91b62bba578c5ef15df1bdc1f54aed95da26ec4e1827b14ce24a2576c5d514ca29b413d89bd12512bae2008a1b0e112ba62008acb0e112b9e47e8ae5912e2b8e4af832495c30c9c2874adf89c6143a56ec16b0a1d2b6e125850e95b31c042874ad787f6143a56ac0370a1d2b4e322850e95a308442874acf8a1e0a340cc4acd8a1e1fec0cc4acb8a1e0dac0cc4ac98ac6177a563c1fd0bbd2b161db85de9587012c2ef4ac1929e177a55fc5450e852af60ee874295770e843a14ab9927a1d0a55bc64b0e852ad63dc8742956712e43a14ab185321d0a557c74d0e852ab6351874295571d0c13e843695531d0c4968436954f1d0c3d28436954b143c0db80d49547143c1bf80d49543143c00d80d4953f143c4bf80d4953b1d0c3a4836495371d0c220836495331d0c06d8364952f1d0c4008364952b23bc2ef4a938736177a548c5df006a0a22547c5df05f60a22546c5df0f5e0a22545c5df041e0a22544c5df0da20a22543c14f01a92a161ee80d4950701e406a4a8191c2035253fc5fb01a929f634d80d494f70d3c06a4a798fda035253bc42701a929d606a89230ff129ce06a82ed0ff129c606a84a10ff129be06a88570ff129b606a85650ff129ae06a81ff0ff129a606a83b90ff1299e06a804d0ff1299606a89510ff1298e06a874f06c9298606a844306c9297e06a80dd06c9297606a880706c9296e34585de94b30cdc2ef4a578fba177a52ac36509da0352529c36502fe0352528c365115a0352527c3650b760352526c0e506c9292e4078364949306e41b24a4793020d92522c69706c9290e1a4836494830d944288000947f0d940fa8000947b0d941d9800094770d94023800094730d9432e8000946f0d9418b8000946b11ec0cc4a3392760662518c301033128be0328198945b23440cc4a2b85260662514c7470331289e21f8198944b06644c9850e94470664354850e94430d740cc4a1f833209fc2874a1d833224cc2874a1b83321eb42874a1987ca0a2250bc0850511285647582889427062c21b4a11918610da507c5d3086d283613c843694171ccc21b4a09886e15a43a14a07833204843fc4a05833221343fc4a038332155c3fc4a01833207bc3fc49ff92e20a224fec595051127ee377828893f30f8414449f78c020a224fac2ad051127ce3b2828893e30a2403185de93df178c14449ed85120a3c2ef49eb851210ec2ef49e9851214442ef49e78512067c2ef49e58512033c2ef49e388220a224f0c4fb0ff1277e45d87f893bb17343fc49db84d61fe24ecc72d0ff1275e06087f893ab24743fc49d392961fe24e8c7f90de603524e7c7f9010603524e6c7f911d203524e5c6050ff127263fc80f101a9271e3fc852901a927163fc838b01a9270e3fc802301a927063fc896701a926fe3fc832b01a926f63fc87d501a926ee3fc84e501a926e63fc84a3000126de3fc8129000126d63fc8859000126ce14483070bbd26c60a28288935f21c414449ad8b060a224d5c221051126a63708288934f0f3c14449a5870200024d1c01d00012686000853d06c9267e00083c506c92676000806106c9266e00088cf06c9) (ReplayFast.packedGroup 6 0x1c543468afe99130b446448b0696032c045ef82d09a0707842c04b03947630840c64b0594e629c45358339160a09ec4cf8715160624a2680c05b16661f2a575cacf159a2b8e1248ae317ae2baa67fcba102221d6c3e44c3f81be30fa67ecc39100533ee247837699f310cc5bd88c899e32eb45aa8cf099ef1e042f2810899eb2f34562826f00fe251a679cbcd158a09bc4728946983302d43a589f5104e3062678c811169615aa677cba10c9e12ac52c860d1766339c5f8819099db21bc3a54ceb84921842674c1730f9e232a673ca97153207e2672c2e7131e2ab2671c16111ed33865d68a951316212c282875f128d337e5d68a95072e141262bc35f0fe92c361828ae70402056c15880270b6a20fc586870d161e315a57bcacb08022bdc1684cdd877a1b9c1794c2d985a1fd266dcc2b001533662348bd50ba9335e01285e7129933562b9828a994305cc6504c4190761554620841898c710b4631835499a71c340874cd1870e02a2620cacf1882286c38482d117ae333e1cc8249058133365b08994999313746644c2f985e2442665c47107f233262d587d115d5331641d8aab198a06f2663cbb503f53316168897903b22454661c6bb0459330637a80f4997f09bc2c84cbd858600245104cbb90261402657c5d1063a32ba64ac059192932e664c84190aaa20ea655c4d7153e32aa65bcbbd06d132d65de8994996713e40d24cb189761d2a657ca9715322a6c64b8ca308d532565b785d10a5632540204cad960e140262ecc5d052d32ae5528aa10ba203f41f882e70c5a07b464b8885008132a62ce8767043531ae635883a994f200c3a88508994b027c2008ae30c21328e5fe862c989b1674230868104aa01a4052896b0db61f644118889189a05042a18295084202cc64b4ca1859a012264fc54306be02ca64ec4710e12326e3e883f89933137412482c107320b42643cbdb0b1e115c1a88639085214041828813190e1baa64bc48d1522046261cc519187130de0c98c3695fb090457e4ae795ce09ca61dcc3b098d325660782849907320c4184c93922a25e41684c91852e323e2a386de991b0d7c2a14c8b891e000a519cbc70d0a28cc0e44c89873231aa643cacd08020b4441d85ab0d7611c44bc891498bb0eec62e4c858fb2101a641c7090fa21bfa640c0c318ff04b41b34a639776298a63ec44b0b42079263dc35f0c6d2ba623883f90b561f445744c79976a1b0a63bc35f11cd2f6e5ed82d098eb0ae43464c73828201a4266825508c21a02620cc4105a131c6266846098a31a046284c6f84d2247a636c6bb0dd531ae20c85549827304c4634c69971e20d2633c387055d319615c812f00ae168a631c12f00ae223a630c92512a52b9e4c382a502a230ee61d8ae704c5313605287d9189a208a62fcbc90b6131762ce810f08c2316e340870c98b3103c19c82b9188f311c2d14c578d020eec62ac59d08c1314e616863698a309540344ae587322b9404f4c4f91721e4a626c59d111211840a086811896095414a8068989724e4578864698931ce43d34c4780ae200c09787510a1210b2622c42d025e015a621c38702a53106566840115ef20ec5718af70aa9298e5318a9d1546068261fc8c7187b1be4066856d12ad30ee08f883a9873175c61bc92f040e19a41f78afc986b2f5423486f912ae15b406688c701be1b7c0f085470b021d44284842d025e015c2d182b90d1a243c2a7899f125225041138c07052d30ce41187d8986313e40cd4c2f8ef60baa5fcca59154a2a7c5fc4c2d86be212a615c48f023530a60208a910321302652c8c0897f319042a88bf90321309e5b78194984b08e4611c80303521d443f94c219336216c22889c508d21be44ab856d019a231c06f8802983f288c1e34aa996e22aa41a9869d05ce246c3cc853f16ca293c5298a92983b1434522828493ab05744ea823697c72f8c4944c1b8df2200c4ab80df0ada231c0664c1996aa2e942b58b4b0e69305e51b84a4982b153c38a827a9827037c4014c118ede08942d48a5916e20cb43208c0503292fbe5f78998980b0d9c6028190981f300c4254c0d91721c62605c5a90fed30263208190980f28ec51f8aec980b22e40d74c0386be2662600c77b12212ffe3528bfd870e0fc25fdc8b906dd2fe6488877b13212fde27c851697eb19043c84bf38ef607525f8c63717df0d7c0094bed93322fae1af898a97d329044cf8928960b26ec4de85d512521a345824be7921e153a5f2cafb09de11a40c64be39282089a57ec18d1052060457e4be188020b445718bdf85820e625eecbd70e112f6e12482c1073210642aa883a97b311c42d5840097af257c3394ae395c605a2572cae501312f563ef8afc95f702c457d4af9908e2be25e9c09111e52f4630582b4979f1dac2324bcd81f220925e5c53103952f261c9802c978f25bc3434bc586661f6a5e1c4eb02f52f0645585b8977f095c3884bbd881602b25ddc9090c492ee616b878c976f12140894bb5874e00ea5d9c93f0c992ec618487ba975f12f40a34bad90e616125d5c3d300dd2ea6071880a974f146c0d94ba586f6005a5d1c3430fc52e8645a85c6973f09943934aef89e62bba5cec18315dd2e6e2e08aee973309845774b978e3e2bba5cac66704312e4e33386d89723199c1e54b8f95de0fa42ef4b8d95de02342ef4a95952a)) (q (ReplayFast.packedGroup 6 0x2e843e44dc5974a13d26e1cbab108137065d585489b7f2f4426c4dbd977a12ca6ddcbd10e7d36e65de87b49b6f2ef409d4db5977a0bfa6d9cbbf103936c65df83889b5f2efc0774dad977e07026d5cbb3076936a65d981f89b4f2ecc0244da59766157a4d0c9a1089d368e5e8895a9b432f442ed4d9f97a203426cecba512ed366e5d287e09b332e9419e4d97978e25b26cacbc70391364e5e3852e9b232f1c1c84d8f977a06726c6cbd1063d362e5e8866c9b132ecc0434d8797660f9a6c2cbb311d9360e5d982329b032edc20a4d7f978e1a126becbc7005535ee5d082369af32ecc2cd4d7794121fc26bacba1111535ce4e787e69ae32e842674d6f9742167a6b6cba102b935ae512877e9ad32edc2df4d67976e1c726b2cbb30d81358e5e680409ac32e840c84d5f944a258a6a8cb551aa1357654f8bc310ed356e5508bc50e252f565d68bd49a4b27fc6924d079752341a673cbb319cd312e5de8c4a99f32f4467c4b6d94ba2db2588cb211621307e5ab8c1e9a032f446804d59979a0c426abc9e3169e25626aac1411112208a6a9c48f0b4935465d68055047615aa57fcd350a9e2bfc15c818c98cb2eac3c54b059756120a571cc3f0dbe200c0f085470b022b8c3a882270a122c142168c650319302e5b78ba9044a302a6a7c20d162a35026a6cac510912fae5f587f49a970d7c3874d49871e09526a3c82713ea33c26a2c757192d350e25b88230d8a1bd26a0c0e701d6042260ccb65070e1e62688cbb701f9305e2fb82a1133a305c6884ce38e721e9c1e08ce29a77009c689c2b115d7056c579c20115cf2b9c063835115e60b0457584571a26163a61ccc39100534f61a88428987f200c61f8be49a7f19845efc08b17d314b4586c4e719fb188c647cc8f079a33f2583c143186b30d45838d2f1619344e6978304986b31045834c8f80721b7c1d28c8e9843308436f854714820a5a4e2c18d14722712610c18d14723082647cb03052d2b8e603829698b331646478ae298b328fc14b4c89831a28dc4e2cd1108d22712571c18d146e3082664c9f31752278c4578b430add33165e882829a6b301c1138a411282267c4944d399a721c8469c8b030dbe00e431184e70a5a022c3308a6b1a6a0c1417788c1198a11c4664893710762b8c1608c890a0224944a986f510461f6405281e10b02299460382271482200c0c68c59186a045c2ea8d1317d225042458b0310de2f7c3a54bd7947634444e28469031928ce5ae82ab09b12f7e20b87350c7a27f45ef4d3994fa34e2664ccc907f134de15189fd104e0efa69ccd3916061b7c01c862309ce14b4045866114d634d418282ef10762b8c1608c890a0224944a986f510461f6405281e110de1604197823511823314308847115a215dc173839f0c5a301c1138a411a6e28cc58181e110de1604662847107f22994603822714822f5c3e885ab041a233420086310a4e2594401874b013e34fc5d280b5031a316461a81170baa344c5f4863d1282224c245873501d62c5c0e489dd0c2d28ce3848a1b113e0ca4200809f0e9616ac69f84dd092223345d280b5031a316408b8d1317d218f44a08893091628cc07587349a732c0c36f80390c46139c296808b0cc229ac69a830505de20ec57182c11912140449289530dea208c3ec80a5065e08d44608cc508e22b442bb82e7073e18b469b8d391a7a2c0c0f0886f0b0233142388a65180e089c5208a1b0802200c2d584dd126e23340c68c59186a045c2ea8d130bda2fa469d89410c7a122c60c4d3d8e122f5c69e85ab143210025faca9b152e2fd269fca9d152e05045b58b9b096534f61fc8a9d152e2f5c3e885ab0d5e10045ab8c1f167e2d840a08b6b096534ee3ad8893005534e658186df0072188c273852d011619845358d35060a0bbc41d8ae305823224280892512a61bd441187d9014a08d44608cc508e22b442bb82e7073e299454e8a97148218c43e08491080205042d58c4b09ba2f5c5e088cd0e12200c0c68c350baa17b45d2896c9a6f2a6c54b86db14b62b140f54d3594ca28742008b030dbe00e431184e70a5a022c3308a1f10061c2469a8bd7118216ac2388cc49a6b29ac533879f05de254c18286f5138e063441185d50fb2029461a4d33976e14ca579c45715e620ea698c5e906b534be50f8a1d17b534b65d5887495f72bec13d4d2b94a2294c2c84d2194122c845998d2097ab2d5407d89f504092bd60c6846909de243c57c873497cb06345388a6b08d22f945ea8af4986f037c61b4d2994b22b1432081910622349e62781ae9a4b27340fb4d2392821622690c7f11662069c58884df054d347e47f86d313dd34762b984a89a3712a42b987a29a331e7c4a94d178dea208a683c9e304112b9657282d09867029437a8c32961318e41dd859d08c21a043868acf13420a5c087818d0b02308436f8547014a1f6441186f512a624941828b091a0e200a68ac47d1662185a5facac517e9344e0a4899f075624a2606ca930f2230342394b078b1e115c1a880c70402056c15880270b6a20fc3c3870d052e1a0458384610a02167431c83ba9a2311444cd885a97b72f6c687caf717b9343637383bc9a17151c10f4d0994122ea45908959026223fc40a869f16222ce43f84d078ea20ae42848c45988a168a682cbb3129a291c2af4bdf904e33c257fc339121e) (ReplayFast.packedGroup 6 0x3cde76f8a6518293cd650f8a1d09ba2ba2799c9c71392348c63a8be69a6f2eb469b4cf18b162e844fe8cf119ba1f2264acbcd192930465d08ba918213cc65aa8bad072a15aa650c4c1176632825fccba1158a2fe26bbcb230dce00346bb4f2f964a15cc35e865898d3288c096890118d13cb659280cb109e1962795cb2311e20dc46bb4f29964a23c42ac86589e4f144c45880b69e4b0e1c20d80b69e472c9430a80450cb13c86591857b0d3e35da78fcb250af60ec432c4f1d94461dec23a8c689e371dec39180b69e332c8c0cb8d769e2f2c940f986589e2b288c1628c689e27288c04d8c689e23288c3098c689e1f170c05b4a3396a628ca679c7ab19e530165d48b8b14b22dbc5d0864f09562084602828499d32dbc5d484c119d13c3652f8ba305a93c2e52f8ba30c413c265e785a69e0f2f3c0b24f0597622a640b84f0393c62ea43654f0193c62ea44ac4c79940e31e2663ca07198d3bfe5008bc311653bf65e789749df72ec40ed49b5974626d43ff4ef9974626d406c4ef796aa2eb43644ef596aa2eb402a4ef396aa2eb41df4ef193c62ea44ac4eef93c62ea42b74eed96aa2eb41024eeb96aa2eb42b54ee9975a2a542824ee796de2ea43fb4c279752309a60ecba916de3072772cba916de0a12771cba916de1432604cba118112ed654d8bb5154a1cba4dcca9b176a2a941364bbb977626e449a4b6d963e1dec36e8b6c9dc32c7c2bf8b6c97272ebc54b8b9297232ebc54b8b90972b2ebc54b8b94960f200c0d48b070bd21a9a61bc803186e06a2698c803160e34c2624c35518920f0426a4afd86aa2bf4066856c98eb063463a85d499b333640c64ce399c6063276fc18d05720ce276ec18d08d213ba61cc27b0e6a16f42454af984f61cd438a8af899a709ec2de8116999f333c1684cc185a20cfc1704bdf860a12dc5ef8925009d34f618284571a79318663083049a7f34fc177830497d32fa411a814098e305045798c7095d72bac303821a961b086c6608b0c9a270a5c36d8d13071e334a69dc29700d234ec452810e9a170a5c3a58d0b1871316e14b8c5b021d3b6e01885d49db3100404f85ab0eed320e64184009937027c3848c9b0eed33ae675809e95cf2b9c2b384b69daf1b1425b4d498db601a46898d48991f1b6c0348c8f12d6101a76ac6db12d6029267eccfd065e1b6a642c069190a323a661c83b19860762636cc6d10753b4e41d804300f532c643e81d8987730ec0ec4c35986a32c24f7c6e70af227ba588c6e708b22c42768c6e7007d3b3e37387a8967715cc1be8b3a9d9b15cc0748b109d9715cc1054ec98ae61762763c5730cbd3b162b982509d8715cc10b4d5f825a03b46af4ad1825a1ec45684aad825a14545564ec1825a265a75fc12d0b6d3af6247861f02193aee24781ad15592d96247872b16c93ae624787e89d6f123c1894eb5891e1032759c48f08253ac61af82d302193abe1af8375155926861af85f513413ab61af80bf16c93aae1af83209d530d7c0574ea78196203459d49cb81961f1c4e54d2581960ba46924ea581960a9c5884ea3819624aa750c0cb0405288647887fd14413a7e478886913dd307e47884b5183d3a7647881349d3723c431f4e9991e20bd25bfc51304462dfa549c5130ef22a4a53bc51309fe29da74bc51307ae268274ac513030a2d92749c5130ee93a4628981749d1f144c12c4e8d8a2622a2745c387003e357a744c3870aee2b42743c38709020432742c3870e6229da741c3870eb22682740c38709b539fe1c3817c9cfb0e1c45e4e7b870e19ea73cc387080935ae30a82c91ad535ce30a834b1ae539de30a822f139539d630a80329ce7185419d4e718c2a2152737c6150c3939b630a83c89cd7185439e4e698c2a12fa733c57b06da2882732c57b00322cea731c57b0b32272a730c57b042a307a72fc57b10a6349272ec57b102a2c4272dc57b12f539662bd87449caf15ec1404e558af61952729c57b024d394639a825b05b9393e39a840f0915393639a890f15f1305e494863d07560522691c9290c7a348c60b4e4b8ef6219c5684e498ef600445564e478ef623645bf4e458ef614fc5494e438ef609c453b4e418ef618d45b24e3f8ef61ef271ec77b087938ee3bd81869c731dec3244e37849e35aa71ac7b7183d38ce4358c1e9c6304f460f4e2f8daa307a716c6af183d38ae06b8a209c53068c5104e27836a2cea712c97d1675388e17c8b3a9c43084c4f74e1f895a27ba70ec9831ae5386e4328d729c33048c6924e178936349270ac79b1a49384e2ae8d249c2315d46924e0f9106272a706c1571395382e26589ca9c1314845884e0780be2c42702c81b1abd380e09c8ad09c030bf45684dff895e2b426fec0a1021937ee4028aac9bf317ac5bf4df787a22dfa6fac833152537ce0c48a769be322fc53b4def80e626826f6c29f134137ae2e58b649bd306f44604de78fb202926f2c44506b5378e207811695fb255c57e4d099a42342264acba9192933865e68ce09aaf2ea46ab4c298ae22e845e685d1012a30a266bcbb319ad28ce5e88a3293ab2e844ea4caf976e32ba666cbbd199937865df85409bbf2ef40024ddd978202f26edcbcd128d37665e686b89baf2f3432b4dd5979a0eba6e9cbd303e137465db82ba9b9f2edc2354dcd976e1dc26e5cbb7105537265d286909b8f))) (q (q (ReplayFast.packedGroup 6 0x27dc7fd4ce798de3692801ca6b1a5e329c2c081e11bce345c6308bdb1fd624dc6988ce314ca34d477a8b4b1c9e3fbc76d50019a6a3b7c57f8e4f1e722c3c1dd8c5517822c0c07588e300fa40047ff8c5103c227d467650019fa22aac5818bd7153a2a5c8008b0318d6326449b900318d6326449b8137161e0eec62a8bd715322a7454b8de718a23554625883718de339c244864f1b4a2f246ab8c631a8e2712673c42f19cd400e0f08d4719d940066568c611ece3e946498d171896379c41b81e118de16046768ca716963ff46d58bc91aae14ac6314fff961e0eec5818a9d152e3ffc6568c6b15ca0e346d582eb17e6312c6aa8de703c227d46764fff9e722c0c6308d171bce07844fa8cec9b572a6454b8dab091236927fec1371a3a2ba43d18ef49ff704446b74ff793fa31147f586cf1af53fe66228d31161e0eec62a8b0315362a5c7758ef3167a2d345a08b490a4e0ca46248f4b1ff2345c6308f55160e3fdc76a4ff99bce07842c08ca69fef2b140e281eb1f8e31fc38c4feb9fa22aac79a8fea9fe33f445558c9313fa273457f8ff10222209c5748ef305e634346b74ae989ba149c1948ae89feb2b1464a4ff398d6326449b86cf1a5e27f469a8be71fe231d46228ca70b0207846f38d1718c22f6c779889d1add3fc636789fd022235ba5edcbdb19593fbe7f5893713ea29ac4138ca71de616040f08de71a2e31846568bdb8a4e0ca45ed4fed92e634c46714feb94d632646358ca7195a16047f4cc61186730cc0f04fe7988a3b7a7f2ca651a6a2f9c63a8ca7188930be6178da49fc729046038fd3933e305a7f0c00f1ed93f6676f8ca718893f5653c8a7d016a3f547ec8c6b19321b3c5358b0f139a2f045208a9d152e301c4b0807d15ca3f846258b9b1fa63b5c68b8de703c216046538c451dbe2bfc6f189c3151e305a7f0cc6b01d632643678a6b161e0eec4e68a41180e35546f381e10b02329c6228edf15fe378c4e18a8f182d3f7e5c4882d0bfe33145f58fba9fbb2e2423c8fd319662e5c69c8fdb8bfe3eea5bfcb7f18953f6669a8e4f1a62338c5328edb12e639446038a411386305c7ebcc6b19321b3c7eb89e7022235ba75acc6f1d6a2a6454b8a3b19ce2da66d282db16d13f5e6358c990d9e3c527eaca6b161e0eec62a8a651a6a32b47ea8fd11556324c5358b0f077631545328bc116062a7454b8c4b1fae3d547a18de712c201f468b8f4d16fe3b5a7ebcbc1152e2a7462589cd14d634d46308d171bce07842c08ca7188a3b7c57f8de31c9e258403e8bdf16fe301c4e18a41182e3f445558c9319d613743678a8e9fab3d9c0758f431c9e318476f8d17188a379c681cd03194d3d9e58783bb16062fa46aa8f6718c12dfe5cd8fd2951f27dc0888d6e9e2b27dc0888d749fa70e7c63381071d82323423c8b8d14822e247e982bf105a34e42c98f15151e2dfa7e9cb891f8a331456d85931a713f465818d191a7e345c7b34fcf953a2a5c5ce8dbc9f9b141c7034b7f96fe3c965928f24955737a45558cc29f97240c7e4cec50f453f1e1238ee29f8b2a7454c8dae9f8729bc5368e409f8318c42938e2c9f7f2e2c7714fbd9a7a163c7de8631135e34f40c7858f18d6326421a89f1158a0fcc1ed4fbd98d62b0c5f04fbb89a23ba27dcca6914ce2d927dbc8951dc53ed64e089c718ea2bea7d9c3951dd9271661a8ca699132f5c64489c51c813ec66cf8c2d1ab13ebe76e8cd91c9a299446f8afa9f5b17446b14fab97a63ea62e88dda9f4f08947278d229f4b321468b863918c20eec5718c5518a13e8e63a8afa98e73b7466c8a6515f52bce57981ab0d4231ca7d0cc911a163e846098c3c9f433b744d38fa11eae269c5908b5507b22c647d186c712aa3a6c72f8ef301f6041474f8a2f14413e8e58c83d9134e2c845aa8dc7113a1df477982f31622284c4f74fa195f6299466c8453104e044477982f31a1a371a7accedf1eb13e7e5a48eee9f3b324c6364f9b9a2e2c340858c849f3334347cbceef0e06371a7cacd0d1b8d33365b08ccc9f2717b46c84f91972235927c7cb4b02113e3674183609f17371c3818f8996923bba7c3c9a71b8d3e1676f8c149f0731546f38ed51f023db46aa4f8198aa379c76a800f1aa93dfe76d8c149eeb3b7c7ba4f7d971630727bdccd91dba26ec57d4f7595f23dd47264f799716302a7bbcde312e63b6c4dd8cd29eeb26ec63a4d3f9a3234fc68b8de715c53dce49b8a190c62130c7168b331de93dc62e28c1e9edf2d8c78c4f6d935e3dae58e8e06999713746654ccd9bbe33342188bba9ed3304c61e4f679bce3d527b2c93709ba3a8c5ec8ceb00422d6471a4f638f0636ca7b0cc5b1a6a3d144b989c1187229947a14f359e6a324a7afcedf138e27047ac4f5d940e280479e8ed49eb728045018d950d62364a7acce4d15f2299463a4f57938e33644e08a651dba2bea7aac1e1192216047a9cc471e713d4669a8e489e933d245f04f4f93822bec7a289c71db6305469a8c5b18ea16046234f439e8a271c76d8e4d1c9e31d469a8c4518b63d0a7a6ca1f143a3d2e6758ca51e932b2c5ee4a3d986a329c62289c713822f9c79bcf3718e9348e6918a3d0c7a19440a44a3d947228f45764f479db62be27a2cd3119c53d0e2c08ca69e83311c76f4f3f970e3b9a79ec14d13da21ea79dc8171b9d3ce64e389c115fd) (ReplayFast.packedGroup 6 0x24c475a4fd59faa37948008f451376378c76d8a71161e2a1453f8973206a2eb45e08dc51ca220bc4b08c77204940de4e08fd11556324c7f189fd1352409c36786630d8e255474d8ae91dea3bcc5988e5f017203ec65e4a219d3627045898b4b1cbe3bd46a88a2b144140766258bc30a3a407476a4f459faa40d46f290011fa22aac6498d351f0a311481686cf12e6334c7eb8fe2a06334bc6208c609faf27f44d38d7aa00334c46715035a06a40046228d7183c2160465350359fa22aac7ea8c932002311481688cd178234d46f38d17206a400462289c51bca3f445558c93188a40b46f38d711fc61b3c7eb89f7204d3f5e6f28fd51bce35c47f18cad1a62338c4b98c4118d634d460a90311fad40d631c9015206a0eec61a8a03138228047a28c5512e63d3c5418a7f150a30e44b0807d1afa3b5c7a68bd316162e243788cb31dd140d66f38d171fa22aac7ea8de519264004622902d0d9e34d46308a711a62338c4b990351a62338c7e88aab1bca324c622902d0d9e26ec76d8de31fc627dc8135035982a334c76d8fe3134e3c52819c1551bb540c67ef8c39171201f45724fd79a62338c7eb8eda9fbf34c46718973161e0eec68b8bc11a6a2a7454b8a8314fe2a1461c80eb12c201f46aa8ed715ca2c2c5cd86f10c0632cc5f98c4b1fbe2b547744fdf9fbe392a817c5d11b9d35c67ea8cad1a62338c4b98c41161e0eec6358d1717822a7454b8de319a626ec76d8a8314fe2a1472880eb12c201f46aa8ed715ca2c2c5c48b9b1fbe1bc43018cb317e6392c7748ad5189535be6b789e71ae140b67e88aab19323cd46358ca7195a16040f08de71a2e31845668acf199540067e88aab1faa324c5e08b031a6a3ce476f8f5314e22a0c53f8a8520023f546f28edf1bc63f8c69a8f850d9e27dc813500189ba32646358cad18c2345c6f381e119da393c4b0807d17be33ac5858b890de232cc18a8ee8a04f26a46bd4de59bca31ac6208fd5199e409c57b8be117ba40046228e911bca34bc6208c6b1faa409c5f08ccf15ee2f748008c45194e16040f08de71a2e318464c893717b640ae4fa902981f63bca800cc6b193224dc6208b0f077634d47c28f53204204748008b4b13ea3542800cb1318aa2f045818a9d153633b40f08de701d6238c8048d5518a23b542f99000a04f37946358c411faa3fc458783bb18aa32645e08b031a6a2a6c54b8e91188a3e147a990211e1629fc542811d19da07846f38ed51a2e29643208ac5109218b44b08c67204b2c2c76b4e919a62338c58783bb18aa2f0469a8a41147e329c4e28581023a07846f8900d18de238c03e8c511d222b927f8c9f518d634c46718973193224dc69a85271dea2ccc5988b4b1fe230e2785c5c52039408e5c581c51f6133ce6798ed49e83325c76a50219a6a3b7c7274de5995a18e41dd8c551faa379454f90211bca2a7c7ea8b031a6a29fc542811d1e8232b431c83bb18aa3f445558c9317822c0c80a8c610b023d547b088e312c201f46288ed71e9a2c2c80280809e83345c6f381e10b0233b47a08de716063d547e88aab192632b45e08b4b11c6258403e8fa517be2c2c0408c6f2046379c0f085811fa22aac6498bd7126e3c2c812864f1f8a149c1948f4aa04b2a6454b842f1b51408e26e8f0b19d540867a78f5318c2311468b8de703c21604653501f883a2d865b08e2ca03b2c4c4d88e10a0372c544d783731c0d40665988e109e170e346d54fc59dea27e46538c62a00b31bc748c38d1b5537966568639077631545e08a9d152e37940f08de71a2e3a445388a7f150a31847b080eb12c23d9c8028ed69d2337940f08de71a2e32b47ea8639077631547a78c611a62338c5678aa11fa22aac6498bc11a6a2a7454b8a3b1d2237940f08de71faa286c6524e9197ba4034075896100fa355476b8e9119d5329668b8cad0c720eec62a8f4f18c234c46718acd15423f445558c93178234d454e8a9714764034075896100fa355476b8ca51d23312c23c839f1d22319c7e28b0b057e3c2a800c4ab18993fde49b8acf159a339c7fb5017a01e333a6f2ccad1faa160480a8d171bce16046f28ce3195a3f545e08d3514822a7451f8a9715c6405c08e900d01d63d9c6258a7708f1405e2c08cad1a6a405c53f8a8520023d0280bcae3178e3f545208a3f1d0a07446e4500fa01e2f827a9cd3520262f9a80ad01514e23d4c63050159a6a2f9c6538c45202731d44dd8f84a0233294675900f94362f72806c9731872393c4dd8edaa01727cc6ab50099362245c7084ff79fee27d47794ff799ce24dc4fa80fb1dea2f745998b3117b23fc605c8e1113da38b27f9c9f5104e3bca673c5270652401e5ee8bd89e833d04727500196063d545718bc1153a2a5c07589611ece2f7c802cc4b1616319c1cf4fd59fa22aac53589cd14ca29f47ea9005200231144e29007188a27d48015007995a324c8038b0f077631545e08a99153a2a5c6f38d1718c23d0c07588e300fa3d9c6288f4d189610bc1c68ce7106d401e0f08581194d40167ea8a6b14f629f44e68b031a6a40146988ce314ca3b7c62289c51db6271c7f750059bc63f8c802900714ca29ac7f95007995a401c4d58ff71fe1401e7e88aab192627f45358ff1188a3fac36789371ff222746b7500599da271451e81e1188a379c57f8d1718c232b46358c990d9e)) (q (ReplayFast.packedGroup 6 0x29fc6f38d17195a310458783bb18aa37945dc8bc1200225cc54c8a9d15362a5c80e8a811bce32b46208b0f077631548028de5177227f44d48893057a381476a8ca911222b142e88f87195d40767f18e510ec20e146aa8ed7161602043018d5317e637346258ca90a3a073c76a4a1b98a23ad441b808116163b5c5b48a1b1fc639443e9901d1aa936ae0f08581194e311476f8fec9437379c6568c41161e0eec62a8c6b193240146f28bb91352224c76a8f411fd32f0c28e8e11163635525b4ca99152e28ec5b44f87989e08f46ed4fed98d6326449b8ccf137a34d45208c071bc6393c60b8b13169627f44d48e111dea35445158d0e9c0b31ac64c86cf18822c3c1dd8bb915322a6c15e8dc719522e7c8175005a00225cc69a900519a638147f68f87195a18e41dd8c551fd23ffc51e4fe99bca4014800897319a6381469a8f85188a3fb47f488871f0e32b47d2863907763f445558d3519262f048008973153a2a5c80a8c61186a29c454f8acf15c6379c61c8ca501d601f450d8d5517ba312c675810717120c545cd8ec1071a367a7f4cd171bce07842c08ca69fff04747a74f879a6a3e146228c411d2231aa7f6d00112e6401469a8f85188a37947e88aab192640b449b8c39169605e44fa8ef4a00b29ac5818d35200a32b47f69005195a3f445558c9314fa29945358de51f0e221c0bc8fff161e0eec62a8fd115563cd47a18937169627d477a4fff98c23e9468b8de703c216047ff8ca718893fb67f68e05016a33b451e8fe898df2d2c7274fff82f22f0469a8a9d152e3b7c7ff8e4f126e03ac03e84dd1ece33ac625883718de0e346d5500594d62c3c1dd8c5514fa37945e08b031a6a2a7454b8c6b200a29946b88de4a00b3fb470280b519da27140f08c451bce3b7c727888701d601f46288d5515ca312c80288369ae305e46358c99126e400469a8d71193224dc5a589f51de935c67278ff31db53ffe5d68bc11a6a3b7c7278b4b01d601f47ff8ef49fdb378c76f8c45178229ac5328a7d14f23fb469889c519c63b6c72889c7194e16040f08de71a2e31846568c6b01d6258403e8b7f15c9381669a8de51f0e3f8c7028f85188a35c47ef8cad0c720eec62a900112e638145dc8bc11a6a379c68b87cd112623e46288ca9185e31847a78a7f150a30e475a896101024092617ca9915362a7c5508f410c5a17445fe8dd09fbf40044b98d351c0a3e146228bb91782290451f8c4118d6329c58789c50b020eec0f08c551bce1f346288c391d6a01f46f88ae517123f7a702ce0514f229f45818d35185e31ac5358b0f0776315453e8bb917822a6454e8a971bce224c7a080b318f632346258d550f9a20646288d5f15c930be0f0858119da329c6228edf1c9e224c6358bb917822a6454b87cd01d6258403e8ae516fe321481c838d185d381653e8a6b17722f045818a99152e28ec6568e05195a34c46718a6b161e0eec53e8a6517722f0469a8a9d1536379c68b8c61138e3b6c72787cd11263f52702cf5518c2345c3e688931f4a40e45b4c25f16d202ca7eac0eb18992dfe5358b0f07762a7454b8d171aaa2dfc76b4d5f871a36927c3d00112e63e1c6f18cd31dbe29946228edb138e3fba7c3cd351f0e3e146af8fd51fa22aac6498d351f0e3e14622902d182a38147ea8cad0c720eec62a8de51fc6379c68b8a7118c23e1c80a85811fa22aac6498d351f0a3114816893713fa05e477a8b4b1ec138166f38d17195a18e41dd8c55126e40047e88aab19263b6c7a78c61159a2b3c6738ff29abf07842c08ca718893f567e88aab192634d47c38f85188a40b460a8fe31bca2ee4653858103c23f546208d351f0a3114653858103c2379c58783bb18d6333c7e88aab192640b449b89fd1bca2ee454c8a9b15062a1454088f902f232a47798ef51b9a174407d8395169a22445ee8b0715ca1d8c0808d5e99e72a145418c41161e0eec62a8d351f0a3114653858103c231ac6678fd11556324c8168937200225cc61c8b4b1aa23bd47988bdd17a62c1c57b802119e609bc5728c2b020238125b4ce8f18f62da46d44fd598822c3c1dd8c551fc640045d68a41147e37c46f98e851db63acc61581d11faa366476a8f41089a33cc5684f879f0e379c68b8a6b161e0eec62a8a7d1a623f8c4fe8fd11556324c6f28bb917822a6454e8a972046379c5358b0f0776315453e8fe313fa2d546f28bb917822a7454d8a97195a31ac64c89370f9a224c47c817918a23b546268ca91dea34dc64b8819195e2cf45a48aff04be40d4572502398c23ce479a8c45041a24dc65385811ec22d2c77a8bd32046314475a88370102312c7b382ab162e1f4c7a689031dae2e8c6d682bf1e622c1a7c3c1e10b02329c6228fe313fa34d476f8aff0222393c6a382f31a1a3e1a81cca9b152e325c67e4fd58d9e27f44d581111b8d3d165988e069e832a6c54b8f40a0473f445558de71a2e318479a81371e722c3c1dd8c5517722f0422f82450ec20f7c6ab8ed51ece3d346248ac51736408a81ac523189230c41c68ee29bcb379481a8f45206e3d144dd90011bc63b7c76d8c4514e2329c58785810776078462a8de71a2e3f54800897311c639427eacc511faa37948008f451376378c76d8a711fa22aac6498edf188a40b41068b0f150a29fc4b99035178239445898b4b1206234c76b8b0b0102) (ReplayFast.packedGroup 6 0x7846f38d1718d632641068c41161e34543f78ed7162a26bc0848e0716a6003c572865b16fd3a3e7a0825f0c5a30c47478bfd1fae32b47f18de31dbe3114653858103c2379c80089731ca231ac64c820d18822c3c1dd8d3115322a6c51d8bb316d22ee42368ca90a463cea5b4cb671e7e2c546248b4f02113f5e6288fd716d13f5653d8a7914fa2a74802900112e63f546f18edf1db631144e28e51195a31146358c99041a3eac6568c45194e16040f08de718822c3c1dd8c5518d632646d58c51203232b46358c99119a083468a89dd0fde36542488b1516fe2bda7d5cfab1a293f566568c6b193237147f14ca59d0a07446ce4de59bb62b547255031994e27142c081e118aa379c76a8f4119522b1438c85d1189e376c67a81551a713f5e6568fe31bc63b7c6228ca70b0207846f38d1718d632641068c41161e34543f78ed7162a196c57b4c81990235927d5ccad18822c3c1dd8c55194e16040f08ed518d632644668a9b152e27742818d951b2e2c1c5e98a2b170208e45f08e059dd22b240058eb303d540a659c82ca95ef2bdc08450199a2e32b46358c99119a333c6208b0f203136ae58a8eb5935e3f326e2c9f70d9e269c6bd4a8f951e2bfa57bcb5315c9406680c85ed08922f7476b8af70cb618c457289651afd40666568c6b193223346208b0f0776333c6ca8d970c62124457b8d5517ba156c44f8ae493b335bc4ec8d149fdb127418a8d5899e707147e34a9d995a310458783bb18d632644668937199e401454c8a9b175a2a745328a85150233cc5ed8fed205635fc6c89019177213c47f18fe70b0207846f38ca91b9a058c7498dc49fdb2f6c54e8a65195a31ac64c8937200225cc69a8cd31fc627f477a8b4b187140ae05c8af720562f72679ccad18822c3c1dd8c5518d6326449b8ccf200a40044b98cf31fda3b7c6228ca70b0207846f38eb51ca240dc7f18bb913fa26a46d58ae511263b5481489fd177232b46358c99126e1b3c6208b0f07760af47028dc71952224444e8ac5189e3eac779502998a23fa424b902899e72a745328cad18d63264367900112e6334c7f189fd19e6224c7eb4eb5995a31ac64c820d16263e3a54eccad20022a744dd8edb1fd92a765d68cad1882290451f8bc7153a2f6c6568c6b193224dc8008eb520622ee45ed8cad18d6326449b8d31199e27f46d58ef51de62b9459e8b4116923fcc07d8aff17ba3114624876304de2c1c0e28de4a0633f8c6f18ff31db52a7674281d11b3137966eb8c0f1f8d3ad66568d2f20023ad47f18de31dbe3b6c7f78c449d232f743188af69d6b2f6c6568c6b193224dc36789fd1de622746b74dab969a354477a8bdd00422bda814cb691e8140165819005138240a46d58eb518663f445558c93200a27347a98c45205a3a4475a8639077640144e689c11bca2ee45e090011a6a2a7454d8de71a2e31848188a9f194a221c8068f0b1fa93a460f08581194d30ce538811d18653ad66d59029200a27346568c4118d63ad47488c449d6b37948028cad015631ac64c9021162626b47084daba00a27046f28dab1d6a311450d8c45137626f44e090011482301c76d8de3182e30bc0f08581194d3ad66d59005139a27046f28bb9178234d476f8f5314e229fc5428e4f110e25847d28bdf1d6a02045854a1b94e236e66308ff1994e345c7f88580985f18e41dd8c551772379c68b8c61112623e46178ca8986731846198cec9fe3379c0f04daba00a27344de8de517722f04800897314822a7454b8c07195a31046358b0f19320eec62a8887015636ac6228ca70b0207846f38c511a2e3fc453f8a851d6a20dc0408b0b1dae19dc44d896115ca35547288b9b182e36e44d48b1f1c213fc66208bb9148228fc75a8df09b5737940558c6b193240144de8a41180e3b7c6f18c1713522c647085029a05207842c08dab194e31126d5cdab13ea40144e08ff120522b8c6308d1719fa07842c08de5110e3e940bc8a1b1fa22aac64989cd137a27fc5e08bd71ea640846778b131696329c6318ef51ffa278c6ab8cc90256129c7918a0d1cc936ae81481e10b0240144e08ff115c631846f289cd177214d45868dab194e31126d5cbc115322a6c7a9902114fe2a1454089611b9a2f7c1218c77161540a680289c11fe2379444381790c720eec7e88aab192627345dc8bc1200234d454e8a9b1bce345c6308a71153e2b345678ccb126e40a459889f51de940a68048c4d01d640327f8d005139a37946568c6b1fe232646678af7126e2f740bc80ab20522cc45ea50299c22279c8144a1b9fa22aac6499005139a26f44e08de517722f0454c8a4115362a5c6038a1b1b560784571858118c23f9c60b8f871f4a05e405588f920322c3426e902d188a17447a98a7f150a37441218c7b18ee3694585838d17be19dc6754f87910e37927f3cde3194e3f9a80ecc4f1bb536ae7e88aab192626ec4de89c1200229046038de71a2e31845388acd159e3b6c6658de3182e05e40559018943740146f28cad188231ac5878c99077631544438179015640647f18de31dbe31146538581143640146f28dab175a27345dc8bc11b8a3ad40814a1b98a2078280cc93713fa26a480c8ef49b5732b48028dab195a310458783bb18aa31ac64c9005137637945dc8bc1200225cc54e8a971bce345c7f68edb14fe2a1450d8a81150a)))) (q (q (q (ReplayFast.packedGroup 6 0x28843825037994a30bc4e08a9d14e2318468b8de703c216046538c451dbe2da47f38fe313ee26a467e8a83200a3f445558d35206e409c51e86cf12aa014464984dd1d8a393c58981091cbe0b8c05c8b3d16a62f0c7b38bd91e2633aa4ecc69d1dd130be8008ca513763b6c6f18fe313ee34d45f38c75188a3f445558c93205a1b3c8138a9d138230bc0f08581194d337e66f8d9c994b2da454e8639077631548028fd115562c0c69a8a99153632947f189d914ca2a145408f85188a324c81688cd1b8a2ee447c8e05140628047aa8d911bce3b545e98ac5195237342e8901c9c0b30bc0f08581194d37167e88aab1926371481649d9953a32947f189f720023f445558d3513b23e1460a8c451db604446498e052059407680e889093b32da44ec8bad153a32947f18639077629f45478bb92072311447c9030951f276453d8a7d153a32947f18b69200a2a3c6228dc51fd540e65dc90151a2e33f481c8719189e23e45868ac519ea17448198d389c0b1b3c4d38dc6951f3f445558bd7187a34d454d8a971dbe2bfc80a8a8f1c9e345c36780511d42379c67e84dd1d8a023c68a81e113ba140c2c08d951b2e308c6128c9314562f4c5c08e0517b1276654e8ca51fc627dc80089731fa22aac69a8a3d13b229947c28c45192640b4367893718722d2c775889d134e371a4ecc9d9153a32947f18639077631545208a3f1fe22a7451e8ca51fc627dc8008d351ade31147f58db90d9e24dc76d8e4f16963bac44e89a71b8d3fc67a78bc71b3230bc29c8ae31c8535be69a8edf15fe393c0888827134e33c27d4cac51f51276654e8ca51fc63f445558d3513b229947c28c451926371481649d9953a32947f189f720023f445558d3513b22a7451e8a6b153a40146b78feb119a3d6c6308ff093b33e1460a8c451db6324c81686cf1ff535be6528fe313ee3f445558c4515fe35bc6498ae91fe60bcc6868ffa9adf3f8c08886cf1add2da654e8b69138227645388c611a2e379c0f085811fce3f8c4498b6913822a744ec8a7118c2345c6f381e10b023f9c7f18d35194e311476f8fdd1c9e2c4c54189b1200a3f445558bd7187a324c7f484dd122e38647628f3b0212318c59e8b53168a33ac6f28c229fd31b3c4fb90269fbb27645b489c1153a29c46308d171bce07842c08fe71fc628f4449903696372c6c3928e1093b32da44dd90011db6378c7f18893137634d45f38c75188a3f445558c93205a1b3c4fb902696d32a748028fd1155634d46528fe316d229c45328f85188a324c81688cd11263f5c6308d171bce07842c08ca69d1f124465a4b69953a32947f1889316d136e65358db896d32da46f381e10b02329c7e88aab153a32947f18e8f16d2379c6498ae316063d544d590051a6a311476f8f8515fe29f453c8e4f13b2137478a866312aa01447508ec5011e34544ee87ef1b2a365c5ef863109222c5472e8bd9197a3d9c283889f1f9e3e9467585971fb92da654e8ca51fc626ac80290011fa22aac69a8d17202a3114649902d0d9e23347eb8c6114d6305478a8eda9faf280c5008d9493b31b3c10689d89d1f2a746528fe313563f445558a3d13fa324c7478c45205a1b3c6bd4e8f9fa22aac64989ab15fe3a3c5748f1519ba3fca747c9ab0d9e3c5280acd351e723e145358c60947b2c0c69a8c3519da28f40f08de71a2e31845359014994b40044b98de319a63b7c5358a65188a3b6c6dcc9c71b712a768028bd7187a34d46568c4118d632641068a9d194a3a3c5dc8fd716d23f8c7f48a83150a2a0450d88f9137a2c3c1dd8c5515322a6c6f38ed51952373451d8caf0df6224458d8c4f1aaa33d42f98e4a937b07842c08ca7188a3b7c7278b131e7604246318b3d16a62d145728de51845286e5408a85177232b46208b0f077631546358c99160634d467689c503c231146f38ed51dbe23e46548a3b1626393a7f4cfd7153a32947478b691fc626a45dc89cd137632b46208b0f077631546358c991a6a2f9c5208a3f18ea37c47428c451d660744653858103c2379c76a8f411fd236725b4c9bb195a31ac64c820d1a62401480089731bc63f9c76f8edb186a31145418e5116263cec6248b13193208345c3810916a62d145b48ae4a03332a47d5c46d18a13cee5a7810896d337945834a3b958a2a6454d8a97195e37345e186fb1c2230044d988489faf3a3c6528fd711263f8a7ebccad18d6326480089731ca22dfe58990089d1f32946568c6b19321b3c74789a913ee35ea747cca513762a746568c6b19320834802900112e63f8c6f18fe71dbe3b6c61a8a831ca22c4c0848c6b188a34c459e8b4f16a62d146248ae51bca2c1a789cb9b1592164c7898cb31dd1379618a81c51fab3ba45f68fc6994b2a746568c41161e0eec62a900112e634d454c8a9b194a29945428a811f0a334c6228fe3194e27142c081e11bce3f545dc889311f23b546548caf0ba2373456286fb1122313c67a8de49fab32b46358dc5193132965e38cad1882290451f8ca5153a32b46208b0f077631ac53e8fd517723a3c44988f92062311457f89f719321b3c4d38cfe9d1f2ee453c8a7d153a32b46208b0f07763154802900112e63f8c6f18edf1db6311465389c50b0207847288e8f195a3f8c6f18edf188a329c2c081e118822c3c1dd8c5507e631446568fe31bc63b7c6228ca70b02) (ReplayFast.packedGroup 6 0x3d4c08e9005195a31ac64c820d1e722c4c79d8bd718c640246208b0f077631545818bd317b633b40f08ed50c822b146a68719189e35640e28af6a05732946768c3503c23b546a6825f1862042459e8b53168a2b946798c229e7332b46208b0f077631546358c99119a24dc6678fd7139a2a748029021188a329c2c081e11bce3ce44e28bdb205635fc6c88bb909e232a477b8ed51532328c6a64ef7926e402459c8b311dea3bdc4f48a351f82343a79cd0011a6a04748064b6996b236fa7ebd0051a6a3f5c7c28c451fa22aac649902d041a40045b48f39147a25cc61c8b1502122d4c7ad8fd716d218e41dd8c55153a3ce451e811d1e9e34d47c28c45194e16040f08de71a2e318454f8a9515362a5c5bb90011a6a3f5c4b98c391f0a31147e88aab1926406c8164b779daa29643208ac51a9a097c38c8cb3189e376c3af86751dd22ddc6064f5b80fe055418a90109e7334d47eb900112e62a7460a8f391db630e45a58d3114e22da47c28c451fa22aac649902d119a24dc09b86390776315480289f51aa23bd45e9845d0a4e329c7a5858103c2379c68b8c611eb62ee47f58c451fa22aac649901b20593fae76a8ac51a9a1c646278d59179207147788c489e7334d47eb8f85188a3f445558c93205a24dc80089731a8e30e27ebcb690c720eec62a8a9d200a40047e88aab1a6a29ac5328a7d14f602d451e8fd713ea324c79c8c451fd636e449b88cd1db63f947fc8e4f0b0203ec5a581e11dea379c76a8bd308ba149c68b8f4b18c23d6c5dc8d4d158a18b438c8bfd189e2a646ac8ca9071a3eaa79ccfd115562da454e80b5147a3f5c64989f51a6a3ce476f8aff202a393c6dc8b4b1a8e3ff449b87a31d362ba476286091a2e33f454e90051a9a190431680b317fa31ec54c900b161a3e9414e846d1b2d3f5e5b48fd713c22ee41f9853516d22a7405a8a3d14f634d479c8edf15fe40547d28e4f1b722c3454e8d470f463b145788bfe9faf34d48008a65188a36e476d8e4f20363faa4f0cb6914d640144f08c451fd623347eb8c611a2e379c0f08581194d27867e88aab19262da454e80b5147a401457f90151a2e379c0f0858113c240bc57449e19a6a3b7c7278b4b15fe3ce469789e11dea3bdc6cb89e908ce276c07b86090ed232f476286312052307a697c12b1d3618246cb8d7f0bda18c465e502f953a329c69a8c451dbe393c49b80b51a8e28f25b4ca9d200225cc69a8cad188231ac5878c99077624dc62a8b69205e32b46358c99126e34bc54e90011a6a299405a8bf5138a2f6c4fa8fef1dea3b6c6374bf5953a2fd405a8a7d16d232b46208b0f077631ac64c8937026e08345818d35188a3b7c57f8e4f1a8e33b40f08bb918aa3d040598c7b1daa379c54e900b18a211b46548095195d40be7c28c39188a329c2c081e1205e32b46228ca70b0207846f38bb918822c3c1dd8c6b193224dc54e85351952354c08e89c517b62d2c4fa8ef49aa7290451f8df11aa62a62817ced5205e04747e789c4a05f2a746208a41147e37c47598d4c95332a6454d8095205d402e5eb8a99152e2bc46b28bc90a56402c6314bf5953a02d453d8a6516d22ee46568c41161e0eec62a8c6b1932233449b8d31200a400469a85350f820fcc5fa8ca7138a16045ed81e11b22379c6288ca913c2400c76d8e4f16963bd44fc8c490c9e2ffa5faccad16d22a741f987c10a6a02d45dc8c41161e0eec62a8c6b1932233449b820d200a2c0c69a8c451dbe2bfc7278bf5153a02d453d8b031a8e33b40f08c5115e22ffa5facca91bce07846768bdb16962fd2801cd2f1fdd278669a8edf15fe393c4f08b4b1ded2fd66c889e11ded2ffe54c8a9b012a17446b08bff1b9d2bc654e900517ae193c6318b151e752da66568c41161e0eec62a8c6b193224dc54e900112e634d45b48af1195a2a7405a8bf5188a27144fa900297eb2a7405a8b69195a310458783bb18aa31ac64c8937160634d476f8aff1c9e351c67681e11bce3b5454e8a7b14fa2e346568c41161e0eec635900515322a6c5fa8641158a097c316871917fa31a45e2829d1d2232a2634cc4f193223346ca8d9714562f4c5f08c691bb62df433a8a9295e33e1461c8c45194e16040f08ed515e204747e789c495e32a746568c41148228fc6f88eb31a993f3e5ed8ca593ea2d2c77a4d4d94b22a6c54b86411a993a4604a8dcc96d332b46358c99119a24dc6678a9d200a40044b98d3516d2299408e8f85187231144e28b4b17b6365c6bf8ef70c6228d46874b69995a31ac64c88cd041a333c6208a9d200a40044b98d35148228fc5b480b51f0a305461c8df3188a3b6c7488ca70b0207846f38ca517a632b46358bc30c623f3c5f08af1158631a2652cd9513ba34525b4ccad18d6326449b900112e634d45b48cad194a27144fa9002994b29e453e8cad18d63264466820d199e40145818d35188a3b7c57f8e4f1d222f6c67681e11bce3f3c6ca89dd1a292da67c28c151872311476d8d4713893f3e5e98cad18822c3c1dd8c6b0c6212445f08d55173a3f3c0838ac318d13a466cb8d7f0bda3a4254ed0051a6a2a6454d8a9d16d232944e08c2f14e22a145408c611a2e379c67e81e10b023f9c6538fe3188a26a44fb8edf206e2ee47278a21147a23e45868dcd158a174437d8891189e33d46ed81551c9528865898f8f1142)) (q (ReplayFast.packedGroup 6 0x1df45098d1e9ae32d3c4fb85f9135a266c58989bb17be371c3818eef10ba3a6473688a119dd2f7e58989bb0cc601447368ec519dd3e1e6488f869c7b38f479f4be99dce38f616d8ee29fd3303c7714f0d960a31940518f0c9f0f3e1c5328afb1dba307c61e4f87951e308462c8f691e263d045768f871fd231646108f131e822bb458a90291ed2296c71e8c5918423c4c7a08aed1ed22fd45f485871f4a2f7c4fa8b4b1a8e0bcc767861b1de12f7e66c8c1318792fa68148a5b17ea2b8c5d29031186e0c8c5f489f516961dbc58a8d47104e3f241798fcb11a63b3c5d18bdf1de2268430d8fa497d333646098c3c9c7b33d45d28a7d1c7a08942d489f50ede2b8c5fa8c6118b240a44138fc91fe23f2c4698c3717462f7c5c189a118163e9435683610ec238ec6008e8317d224141ff8bb519ca2b1c03381ea9c7b33646098c3c9fd3342c05a8f689f0f3fbc7c38fe91a16269c4fb8b152052296c5fa851f1a6a1b1c4aa80511d3239747628a7d14f238f46b88a471fd2342c58a851f134e34d40288ec51bca30dc5c0823912aa39745d786c71d32198c7398e6f022227dc4cd8ae317ea31848148bb3098233d45a78eef1de233dc481824d17922f0446989dd1df640cc6d282eb0f3a2fcc6008e3b137935c63508fa49c7b2c546f28c3717020c8c11c8e5d17ea38f45a78a0f1de138f667a8f3f0d5a0d8471d8c011c7a2fcc6b88cd106462ebc5718c59205228ec68a8ba30fde37047028bdf07ea2ed46728ac703d535c63508fa49f0f33646098c3c961716a452c84ab0b0e358400981af18062c2c6134d57941a3bc2677c1091206234c4da4b0b82e600945564adb9d3222840844f8d9f4a3e6c2608f8d1e7d286e3598a1b03d53e564fb8cc91dde26d43818f950af936c65f98b811b6e2dd45ce8c651c963344746809706a61bc46d88adb1dd1301e5a78ef1103e33da819cbb909ae40ca51dcbaf18c22f040d58be91b6e312c5ba8a63107a31924deccd106462ebc58a8ae318c231648148cf712062f044698ba317be30bc6e08b7507ea36dc6728be9158e0d5c35981eb1f4a286e26b8bb49bcb2d1428189029fd3269c6788cd9182630f2678c111104e33c27eecb4f1992140c74c88a1120535be4d08bde9fe320442818fca934312ac3c18d611342004a7e4cb4b1a8e3f2467b50339b022c327e5cb4b1f963baa69ccfc91f1d40c65a489f31992346c798503997b200846754a8f99223d9e7b38e4ca03b26a44fb87cd1af5409e4dd8c91204d3c6e5928f1a96ef2b145bb4e05821608fc7414f699ed2400a6e2cc1b20053c4e5f38f679ed23b72813cc1b19b133d66098afc94430d5c72e5037958a0c746ac4f9f93ee3e2c44e809d1b8e3e7c68e80509fc705bc64e4fe796823cc2617c32318c93e2e4d38b4913ee3bac1798ecf1a1a3e2a748c2cd1d0531a65628d58a0073b7457d4fcf9dd6354e3588eec995f2cf45a48c0b18c53d064cf8be298df32447f78be7182630f476e4fef933e348a5facc1b1ead40a631c83bb18aa33f476a8d1715c631847ab8c3d1922304a60fcc911825276e5d28fd69edb003c7b6502f99522ffe3c48d6c95e31e144f0ca171e31402e50c841d07b540564f181371c3e074c7774f6f942e3dba57fc63116b225947304fab91ea35ca684c61b1a113fe65a78eee9fcb2d443838ef09b7301f40844feb91c6042280dcb111c2d2dde099852b1ab13f062fe889f1b2d343e66d8d58946b2804503822a99472cbc5968e1e96c332645b08be0945f2cbc07d81051a3e28bc65e4cf3987a2cf45a68b41169233ac6118cf318c52a664d889f51dea3bcc5998b3101f634947098cbd1c6b286471a4bdb8d8e255474d8bdb1cbd3bde5e08c4a95ef3a6c70a4bdb96623bd27b8c5c513622ccc5988f711c2940ae5a58eea94ef2fbc7734f6594323d927a4cccf0652149c7a44bd7999e055403f900e9e73333c2ff8593201d2c3e3aa8bdc995b1d546cb501998aa40646f34a3f8ab63692606cac31a9b2e5c78e4d0397763b26764849e952f2d6c78c4a9b8f1235d251ec6311432259451e4c33853a360251ecb591c59400607d8bdc96072c0c6114b1b93622c6a79dcf89013a3baa816cb5302113d4e7759021913a371a520c9ab048a35ea581ccc918c534d64fb8fd18222371a802cbb9192d2a762558d609faf3f5c4dd89c1153a40147e88aab1a6a2f9c5818a411a6240845898f53192640b41068f3b200228f47a98fd11556324c816820d1fae408458990051696042251eca3d186631d46248b6f170e2a6c7ad8b5302112a6e54a86390776315454d8a971a06345c6308a9f15c63b5452c8641158a3534606871917f613847744d039bce340a800cfd720422c4c7a98fd11556324c804902c9ea73f5c8108b1314822a744e689c1200a3f445558b03188a3d4c61990011fae270452089cd188a3d4c8108b03153a30cc5899005041a3e3a800cc9315d232943d18ec51f1d40867eb89c1148227348108c45200234d4653858103c2379c68b8c6114e24032520cfd7139a2a748028a41147e32b46208c6b161e32641dd820d18aa3ce4589900917ae329c2c081e11daa353412f8a77023a3e3c4e24bd7995a31ac64c8fd71e722c4c8049005041a3cec6208b0f0776315449b8a9d139a2f5c61e8b03188a318c7a9811d20562a747eb89cd188a) (ReplayFast.packedGroup 6 0x29b46d7502394d2299c6d7cf4115d936ce2d48e3c9c3b01b470e4c678ede2f9461e8aa31542308c6128323170220f475f8c670c0636cc5238bf898cf2a8c54f8bf31c92019c6254ebf907a0ffc1fa8db31b823afc1f14c4d97821dbc52c8de71a2e0eec62a8c510b0e12ac6b08c4d0d4a264400987d318ce300463d8ed70aa21e0c5638daf1b4e2ad47a849ef8c720eec62a8c5b0b022c544cd8feb1bce345c568902913de27044dd89ad194e31846228a7114e629d454f8aa115462a9463a8be71fde3d042fc89f715da408c31c83bb18aa316c2c089ef194e3fac6f38d17138231845f289bb188a29c463a8be71fde35c46318a7514e63d0457685a90bf230f45678aa515462a8454f89ad139a2c544cd9029170e3aac5c385a9162a38f43568361180630046338cdf184a2d1480285af0212240c5e08ba311a63d8c76b4eab9f4a238c60381091a2a2d145d18c23184a337c6018d4b191a3aac60e8c2f1b822dd45b98ab51d5e2abc4b48dbd1e0e35545df8a211f31408e6768b4b1476408c6e38109120622743c48bc11746234c8158ca91dae0bcc4828db3200a3acc0404f998dae26d2603c5af1a1a4072802c9f71a1a2c446bd8baf200927be31c83bb18aa316c2c08b151642266c7f58de71a2e2b444f786390776315462d85811fd6379c8148c071f32271c6538c451e6e3fbc5d289a713ee0eec62a8c5b0b02329c6228de71e6631546f38a6914ce3d045768efd0b522c542608e3d0d5a30c46018e3b1802262c52d8a01140627445b78a951fea13442708f951c013fd65c38ee914fa2f4c7fa8a5b14d2269c5888baf158a286a7fac2b31afa23e47fa4efd98a227dc4d38a011406238c77e4f339f6a29bc5368f4115da31dc62889a71402280c4718efc980f18e41dd8c5518b616047f58de71a2e301c63083bb18aa316c2c08ca7188a3d5c6318ba51e6527be6768b55169627d44f78a6b14e22bec6538c451f0a31d47f789a719e127be63089c7194e311479b8fef0b16269c81181091206234c81a8dc7113a1df481582f31622284c4f7503593ea198c3638e6d1d363cc44da4d3793ea3d4e36789371ea5408e4fa88a10b5e3a6c6868f5299af130466b8ca11ea131de2d483ed13ee345c68c8de9098238f41b08a7f1c0a3a4465487891b8e1b3c79a8cc29dfb1f346bd8d951ceb3a840474f95959237d27facff519513e665c38b151a2e18e41dd8c6114d629c45398a75153e2a8c5f28afb187a329c6228f8518ea3fbc7a08f87134e147c576895500a239742d48ec5175e37946118c2519be300c6a58c8d1e7e38f45218fa5185e28845ba8b731b7a355279bcf3717cd3cce5a789f3143e271c7998a651f0a3fbc4d38f99134e2d3c4f98b151642266c481810911a63e5442e81311d3239a47368e751cba1b1c4da8dc7115e22743be8efc9e672d3c4f98a1f138e0eec62a8f4f14ce3ccc4d38f99134e2d3c4f98b151642266c481810911a63e5442e81311d3239a47368e751cba1b1c4da8dc7115e22743be8efc964f2d3c4f98b151642267c4cd820d026e240c0848ef11992234c4da886d0dae3ca46ab8a0f1cca27ac7034f99914216bc74c8f989dfb01f45098efd1a3e2c9c6964c07962a379c68b83bb18aa29ac5388a7314ea2a845518be515f630f46538c4518c631d47c289f3169e3d047f78aed1f0e269c28f86c712aa01447ee8e991cba3b146118c25180e33dc4818b8118a22f044698ba319be3b5c63b8f6295a32fd46308c1b17c93d867628f8e9abf08943b78a591816300c009882f1ac20bdc6e44cdf905e262c66f502582e639227c3c9f7134e044428f8dc69fa327dc4d38fd09fd72a3c7f58f869adf237c58988e31f1d29de52c84ab0c9e29dc6b04f3b93ea2d2c7e58903013a228474c8eee9ce32d9c79f4e3d970e38f27f5d0291922304c61e8edd17ce30847a08feb1fde409c62c8aed07da26b458989c115c639c408e8d0b11be3cec4fa82250b5229642558d610026300c6058b83186e0e547e58ba3131235ba79dcfa511c63e3c2d786a1162139c66488c13187a3b745f38c211e823fac7f7902718b22bb41f68b13138240a457e89f3169e39c46488c13187a3b745f38c211e823fac7f7811d204d39c668588df206230dc1d183231ce23e944718f8f11423a6474d8f3a9fbf27cc09884a71e7540ce78f8e649ce3296425585871ac21a944c88e7d1d2238146008bb5137e2b1c72449bf935a21242a88baf1786406a748c95d1d2126f638281089fd732448138c5915da304c5718d7115fa3fac5a58b451a1630dc1d185a913ee17e41f689ad138231844de83a307da27046308b13135a255472e85f91cbe26fc3318e71198e16a44e080b920661e243508f8ca067198c3508e730b523e3447c9032937b371c6bd87890f9a3e327f5cc91182631646b88afd13ee17e44d68b2113362bb48138ae31382318458989ff1fd60fb453f89bc9fd7342c51d8dc7113a1df481582f313de284c5885033997a1d548194a3b8d8e2f7c74d8fe6937b16a44fb85f9135a27044de87891f1a28ec5898feb00a128ee3e68d7a937b16a44fb85f9135a2c4c4df89c11b8e198c4aa80511ce239cc72f8ec5198e042405c80ab11c6078c65e90331f193fae7628feaa06704946b34d7193ee17e44d68b21162627fc6b88cc902623a6472e86c71b8e))) (q (q (ReplayFast.packedGroup 6 0x26bc05a8d0b1fbe0bcc1b98b109fbf351c60d8cd8a0672c54590899f05e6129c7678d5720653d9e7b38fdf20d6379a7efd0271ecd28ee5e98d7ea0b32c644d889c112aa41642e28e5ea0d7345c31c83bb18aa316c2c08b0b1fde27dc6538c45163240a44d889cd13823dd42fc906b205226ec68b86390776315462d858116163fbc6538c45139a3dd44fb85f91382318453a8a731e822bb466c904918c616a45528aa315422a7c5688c3d1632266c4d884c1147616a431c83bb18aa316c2c08ca7188a3dd48148b8717be36cc6748c2508b61d7c1b08837168a2ff47ef895500a2415c72e8ec51aaa2ebc77b81089fbf2ffc82f8ca8947733b45a58a3b1af6371c5dc889d1fbe2e8c7e5506b9f4a29062838a411d9a014282fc10b1a652f7e5c38e3d1806337a80dcb191362406c6bd89551cba1d7472f504993ee2c6459089b113fe17e45a79049169e266c3638bdf1d323322824cdc70e061df4777904920d33974098501b963226c40dd898520353d9e7b38de71a2e18e41dd8c5518b616045858fef20d2271c31c83bb18aa316c2c08ca7188a31d482f8e4ca0d33d9c31c83bb18aa316c8148de71a2e31845358afb0b02329c6228c751eea379c68b858116163fbc58a89af1f0e25541b98e5ca0cf141c5038a01135e395463e887aa0cb26bc7668945142e1ba282fd02920be2e9481489af13ee224c6bd50639fce33ba830ccc919dd417e58a89af12aa0dcc72e505d8652149c65e4ca18846369c650905b804a37ea674cc8b19d230740128ebaa0b3198c3638e9b1aa232f2684c507135e285c6845057935e003c58e8e5c97ff27dc07f8bfea09b1ab47e4904ca0ab114c7e8505393ee209c828c4531dd53d9e6488f67208a3fbc8288c3d1922304a828d029208e3362827c507162141366018e0294c736dc6de859714c5412e6488c12a09327dc6bd8dc7069a1c0c7108d1d1ddd411e4d78b151f0e25541b98e5ca08b324478950439d9a388281ec6cf136240f2820cf071b8140fe3678b19136217e44fb8e07207b38443f58d7a93ab26ac12289d4a077286470f4dad989e358a4efcdc713be3baa7cac4531e293bf65c38c1c9feb3fd46ed4b4396863bf27faccdb1dd13e2e5108f8a9dfb22bc6834f3384520a8c7d14a2188a60f647d14f998d9e269c4fb8fd11af631d45dc8afb192e2c645d78e06977f1d6c3728e62955f174468849a1958a3cee2128d62a05f27dc5dc84d7205d319e4aa8f0d16621a8472e4fdf954a2a845cf87891952042c74b81631b993c363638e9912aa2c847778ef103a6282c5078e9f166a3972626c75b1fd71b947d150298c720eec62a90291fd6316c5358a71189939e66118c251cf233447864d5f81ce01dc7bf4ff19db6237c60a4d0f9a1e3ba27e4cac91c893ffe05a8ffe937f04244698902989b16046238f749f2f27dc09889551f2d3fae7f58de71a2e18e48148c610776315462d8581194e31147af4d53872a354c7984d1ba0621ac44f983951992346c7764c9b99363302802c5a91dcd387670e89ef98b61602814cba50c7240a47f58de71a2e27bc80289c118c2313453a8a7313760eec62a8c5b0b02329c6228a7118ea2f9c7a08aed0ede2f945528a9f137e3e947e48b4f18c608945fc4fc9935a2c5408485af0d422c42585cbe7185e27044dd8ca718c231145388c749cf733446e082bf1cf53c164f98ef09fcb27cc7f24e7b9cf633447418dc1157a3c124dfc76f135a296458a84ab0b0e35843528991180226fc64b8ac7175e3d4472e8e910e0a2e8c68a4c4d94ea29cc4dd83bb18aa316c2c08ca7188a29c463a8be71e822bb45528aa315422a7c4718c4ca00b18e41dd8c5518b616047f58de71a2e30bc5d2902913de18e41dd8c5518b6160458a8feb1bce345c568900519da2d2c4fa8b0b1f9227d45a58b55162a2c844cf8a6b14e229cc53a8be515f63d0461e8ca715da311463a8d47104e0bcc25387a31fe23b3c7978c231cca355c6af4fc998c23d5c6538c3d188a36bc3b788e31f1e3aac4508c631d3608947988c231706302c601801318112c2e31c83bb18aa316c7f58de71a2e2b448028ced13ea2d2c5aa89ef0b022c54590899f205231445858a6b14e229cc53a8a9f15422a8c5528afb1e82329c5768c45189a3f2463a4b0b98c23d5c6538c3d188a36bc5858c6320623f7c63385870ede29648188f3b18462e8c469832313423b5a633cf1f1f1e399463388a09db3161c52c883d1341326e26e8a1f143a326c5658ed89d5f2b1c7244c2f9c3a31844e38ca7188a3cda70eca6b188e3e126afcc631706357a633ce991aad2c2e3b78b0aa00b27bc31c83bb18aa401408e80b51e9d401681489ef0c720eec62a8c5b0b022c547f58de71a2e31845358a7114e629d454f8aa1154a2f9457d8f41194e2bb4622876f18ea401453a8a731e822bb43b783bb18aa316c2c08ca717ca2a945518aa1153e2c546f38d17178231341c287611dae35546338fdd18c608945fc5005a00a1dbc6538c3d14b2345c1dd858709563584352899100262ff46008c030aa22b1c7a8895d059a3a4479f8dcd1746318c6548d1513e62d3c7ee80a711423b146118e99107a3bbc76b809d1c3940167d29005162a27cc5a78cf711423a6430d8ef0a00b318c1128bf89d572c544f98b4f0212228474c861b1de136be8118fb514de) (ReplayFast.packedGroup 6 0x30f282ccc1b1db93e0e58a8e069f4b32447b38a6d14de3e947b38c6f1f0641247b38c9114ca400c6098c3c9f4b2bb47a08be718363b72824cc91182630f476e8a65198239346488c132052412457e8bf513ee2c645208fa5098216a41f68ad1135e29bc53f8a8520b229fc5fa85a916320fb456889af1f1a2ffc4aa83731cb941666858b4b20b22ffc6bd8b0d1f362ee474bce970d32058c4dc8dcc948326bc5204f8398fa40a2660cedd200617e4726501b94ca406c8018c1f187941b610e8d809da726bc769504194964102798ca171c3d3f9e4fa8fe6a10712ac841502b92d2228c724502193e62d244138eeaa0d72bec6238c74a0af2ae46b149bd984630f27b3cf6715a218e41dd8c5518b6160458589bd20ae41ac8108c611406281c7ab8f4f1e8618e41dd8c55192240a46d58c5118b616046538cc31bce295c61e8581194e1d0449b8137174a02d46768b4b13ea40ac798809d113a05b4611906f18c63bdc8368bb90786359c6545021974a18e41dd8c5518b61604653905720523d9c5688a6b188a3dd458a8937204218e482b9029135e0eec62a8c5b0b023d9c5688c91161626f454f8aa317ca30f45358ca7188a3dd46d58c5120d6161c63e876f1982318c2d48ba5170e36cc1b086ad17e63e0a810cced1a8e31d48048afa9943108c2c3842f0a56328409f8d64a0831dbc2c38e91141239226f6c55b173636d27c1ce8119a22c5410683bb1c0e3e0c5d78c4b1bda2f042cb855b168a34546118c2517463a448204cc18ede161c58a8137041a0eec4f98b4f1ff2381c7c18ba7175e2e946f6c903021226fc5d18bc11dae312c3c18bf31bd941ae5688c911bce18e41dd8c5518b6160458586cf1fde41ac6608ad11922379c31c83bb18aa316c2c08b0b137a40a44d786cf14d631844e38f571e8636ac6288bff195227dc2c089370d9e40840858ca713ee37a463184c10b5236cc1b08c311c0a2e8c260820d0d9e2e946bd8d1517722f04650502199da162c810902a99832bec6538c451eea3e1c63a4de9974a2c9a7b3cd171bce3d9c5474ed3848a35ea54dc9f701fe2a6a7efcba305953d9e68b8de7208a415c7b38fef204e3f7a7b3cd171bce32443678f8719b2304c61e50578c720eec62a8c5b0b02415c7b390271bce345c58589bc9f8b2ea45a48fc49ecf415c31c83bb18aa316c2c089cd137633647b38ed3204e329c6228f75174a37a2769d0571a2e379c8134de98ede18e41dd8c552052270469f8c6118b616046538cc31bd23b4c6608acd1bce2b4458c89bb135e2c844cf89171c32385c72f904f094e118c6288c83085e33b47618c63170e36cc1b08c3118062ff483b8013155e35846548a910a6a28ec6704ec39a3a3b14761899b169e4182641c9f5169627fc6a88ca51fce320c2e28a271c323cbc59d4aaf954a2a845575069a0d23322661c2250b0e318c8338c509e0f318c2d48f06a0cf27cc68450759eba3a9435b5057a0ae379c68b86390776315462d8581161641d44dec639077631548118f4f18c229cc53a8c9b9e822bb283acf670ede2e9482b8de71a2e2b4468c8de90c720eec62a8c5b0b0240a483a8a1d143e3d5c7a78fff1e86329c7698a5714fa33b458a8cc11696320c64d8c63044a16a47838c5111c60fcc83389bca0eb3d9c83a876f174a415c6f38d1715a234646f486390776315462d8581205231845358acd17ca2bec6658ca7188a31d47ba8b151986379c68b8c610c720eec62a8c5b0b02329c5f28c3d15462a843b78ba520523d8c6f38d1718c2329c5f28c3d174a26bc31c8bb90e6e41e463185a9170e3cfc601898b20e22d146128ee917a610bc7d2850711c641f2838cba520e13d8e7b18c63044a16a479f8c03002635845448a912101330e6768b55169627d46a382f32066318c11285a9209e31446618c27180620bc6e483591a8e1e8c762812b104e2d2c68b8d191bd218e48398cc3184e0d84618907b1ae63282715ce2b0c6238d2783c42f2107358482dc01317ee300c613817320b5326e4fa8b4b16aa2c546f38d171eae30f43b783bb18aa3aac83f90332062042448189bf18a23294611807d17463b5c2c38bd30646326c3c18c0d1bd9413e58a89af209d330e6498173198535ce68b83bb02161e0c6548ed7014e35ca819c2f31d9e332481950818b523cfc6018b871bce345c6308be5187a2a8c54f9029135e42042d48f3f1806262c1b08e8119a2310c3568bf318622e1c58a8de71a2e18e41dd8c5518b6160481489af20ee420c5a28c23184a3ba42c88f0716ea2dcc83d8d150b5e2c445d78dbd1f01420e58a89af021216bc1b98b10a1033e9428388e307e641f45e98ce0a0f72e8c3f7907aa0ef2f044b08ca10f063b5a7b1cb150ede379c68b83bb18aa2d3c7558fdd18a2308c2c3832320fe240c4df810917463b5c7b1878320ed41fe58a89af0b5e0dcc5884f639782258476b883d1ec541f658a8b110b5e0acc68a89dd1b2d41c658a89af085e41c283dced70f063a0a83cc3bb18aa3aac2178c50a0ef3a5c378507598fa40a2839cbc109920b2c3f78ed6a0e33e9428388e3162216bc0844eab91c63aaa837cb4b13f23bba705ce9b1c1535ce0368d729e0f31945828a4b107a2ae465088631e0d41b660180131f971dbc6b05057a0ae2a3a77bc16717062fa282bcf671fbf32447b48b152052)) (q (ReplayFast.packedGroup 6 0x332458a8903021226fc5d189dd17822b444f58db7162a267c4cd8b4f1766278c7378a0d1c4a3c7c483868f1df536de6db80eb1aa92b465e08bc913362b447378db701d63552568cb15141e3822709cc75194e311281acced1e25272662d85811fb2393c5d28e4d1fde40d44e44ff99ff231547098be718aa411462d8c510b022b444e44ff99c9a2a3c6288c5b0b023f647278fef1ff227cc4d38c6719fd3fe663a8ca718892b4658a8b4f15a23a6445088e319ed2b465a789f30c363bc2709c99d1fde267c6b88e13169e27cc58a89a715a233647fc8ef1187a1c0c5208d6d1c1e304c7668c9103863142709cb4f134e29047c3503593e604444d38dc70d8e255474c8a41165a2cc472e8d6993e6278c5078a131e06074c68f4a4193e63c32501cc1318b633b24f7c9ef139331d46538c449b632e041fa8db108123702739c99f07fa16bc3828a0d141e3c8c58889eb1cc936de14a8d0508460bac7468bf318ca2dd46db4e6f976639bc7398efb9df62ee426b8d81195138364ce8fef1ae238347cb8fee95a3217474c86c71f0e39da706c99f1d323b3c70686c71fde2e947e84f9793e62d3c7788ba5134e2c547cb8a0f1cb941ae5a789f31dba33645f38fef0a3e269c7e88b151f2e1b1c72e8e99141e3bc2584cc9116113d7668b8de7151e345c6f38c911611418e7898cd90a3e3fba584cb09182630f2584cba5169e27cc7898cd91fde269c7e88b151f2e1b1c72e8e99141e3bc265fc053197d3f364d88b191f993dfe8148ff71fe63dfa814c2a304523dfa80fca19203d3f8e26e903919d62b2c7f14c619dd21d7c6eb4b0f8a6a23345e98b0f1eb52a062558a5915023582587ca3d1b2e2c3c5ec4f0b969624dc4fa8d471db6305446f8f0b1aa2401a825c5ed19793ece5a08fb29ecf1d8c6654fab8bda3eaa81ec9fd135e2c641ec903c93bf27f422989dea07b40f47034c2f974a30bc7b38acf2096318431c83bb18aa316c2c08ca7188a3d7c5a58b1513ea40a44d789c71612418c1b99028a0c7397425387050dae418a617d04b1ece18e41dd8c55159e31844e08c5b0b0230bc7ae8fef20d62b4408e8cec9ebb41ac7b38acf2096318431c83bb18aa270462d8581185e329c6228daf15a232448148b091eba31147af8ba513ee379c4d78f57140e27244e38a0318aa2c545208c511ad240d45d28c45135e3d5c7098c7718c540d6676903520622ffc6bd8c6319522ee42d484c115093d7663e90289c2727dc4e38e131ebd3a861378d630fae1c2c7244d539682354a835d04b0c720eec62a8f67159e318462d8581138e27048358ea11eba3d0a818cb4b13ea2d5458a8b2120fe40c448189bf136a21b47368e991e52355c7124f5d8c720eec62a90291ece412c5688acf18c2324458a89af18fa3d747b38acf209631845688639077631544e08c5b0b0230bc6538c451b5e271c7ab876f205232446618a571ffe33b48198f069ebb31442838ecd128a0fcc7ae5033969627d45aa907f2066346a750d04b1ece18e41dd8c55159e31847a18639077631547b38acf2096318458a89c118b616046178fef138e2b4481489af161227dc7508f67159e412c6308f570c720eec62a8c5b0b02329c814901b18c627dc31c83bb18aa3d9c567904b18c22c545688c91205226bc63e84d120ea2e1c31c83bb18aa3d9c567904b18c2316c2c08ca7188a27046178daf205226bc5008a0319d22e940058ee911262f4c74b8d7a9d4333b42c590351d41406e4fb89c71c25412e68b8de7209632445fa902914ca416480d8d0b13ea2d2c6098c3d1c2a400a80dcd171bce411480d8fef023a412a80dd01b1a2e379c62c8c21208a3d04576904b14ca41248018c1f18793e965c38c1aa037412c80d90289837304c57e5059a0b2393280dc9f71a2e379c532901b1982307c61e504b9a2e379c822904b1fde40a44d78a8f162a306c17983731621306e64890271ed202d46858d4718363362812cb6f0d5a30c47228423158e40946b25047883a3332825cd171bce2a3c814904b187a411c66c4e979cea35f26b4cbb1021635a46544a8587da29bc53f8a851d2d3d9e7b386390776315462d85811f4a379c68b8a7118c2329c62289c1139e3d6431c83bb18aa316c7b38fa51bce345c5688581161641947f78a7118c240a408e8ced16962c5463e89af02963a941b990289d4b3a947668b110d6e1e8c2d78f5d194a05e40844d1b969e2c544cd814b1a3626fc4818eeb136a02747c6886c9f3726bc4aa83731cb941964fb8f671f4a379c68b86390776315462d858116164192750c893098635ea832c6390776315462d8a711bce345c6308ad1205241948148c7d0c720eec62a8c5b0b0229c46f38d1718c2329c6228f57138226bc4e78ea1194e31144e089cf1eb2273c7094ea198c63d6458a907514de29b47a08aed174a31da832cced18fa26bc62a9065134a3a826b4c0ff0f122ffc6b48e730cc540d65a580511d8a26fc81a89029d43224c2618f5d1af63a8435b5065940231f4503837320c941d662882450a0e41d2709cb15135e21e44498ec300a235ea57bcaf71dd53e3674c906e9f4b3d9c7d28f8d13ea04746854f8d9f4a40a47b38c911f1a304c61e8edd023a342c7268bf51696385658c89af0452245c70a8e131d36417477a4b0d80ee245c70c4f8d9ece324453290031826) (ReplayFast.packedGroup 6 0x29d453987850bfa27246898ed50b0231546538c4513ca267c5f18aed12ba1a8478c8a1517b22f7444f8dbf1a022cf45a3862f1846309475f8ae69393063c4f04f5d9a32324c7ae8d13209a34ec65c8acf159a29c453589c919ce27146228dab1ee9272668c904d192627247fb4f5d997224dc61f8acf159a29c4535858119da329c6738eaf188a3dd2737cc5b1a7611b45754c879a32324c7ad8cb9159e2b3469d8d130bfa2c3a70bcd3114e229ac6248e171ee938867d6809503da2ff45574f479dd20e0c7714e1799722f946318ca71c2e16027fbcce3197224dc5388a6b1eea31144e28db11fee3fcc7a34db199c629c453582291b61272665c8937187e3abc6768e179a7636ac6894eaf829632926d8c2a31e8d3b5e11285a9184d3f6e5528a9f14b21e42826cbc7085e34c46718c2f197632e41068acf159a2a8c54f8a7514e629c4535904d0b0e30bc6208cbb0ede32c4166870b1b4e108c0618bf7189e35845488f3aa09b39045768b651bd61ab42a9850b09263d0441b8c4b175e23545568f9d0e1627946228ca71ba616048088c5b173637b462a8b79163e3edc6dd900d189211bc6af8b4f137e2b9a6e9cd3119722b3c5668bd116b610946eb8d631ba627c478c82cf18922e1c7db49e597ce29c45359012997334645678acd1996324a738c9f3059e2d0a766cac31bb5337e5f38a03187a3b725facd3d18d6163a691ccd91dba2f9c4cf811d1a45270e4dd89c31dba400c5f380b51a4531b658a8de49ed3296452b8ed5204f409c6488f68955731646108aed1e8232447894d199a322aac6178c6d197534fe5388ce314d63dda68bc97319c734c46714d199a32345c6f38d3f1eab3d545fa4bdf958e296c5348e3b18021acc0f585cf17692b7656e8d5a9def3bdc5ef8ff918aa336461e8a0318aa3fbc66f899d133e336461e89cd18aa269c58a8e0f18263b3464886a118a1337e66b8c5518b6160466c8c3d134e2c546178cbb1826329c6118c251922318c5c0824719be31447388c031a963cfc7e38a431b822ad43508e07197232c266bcb4518b6160466c8c3d162a304c6538c91188a314463a8afb0bf2301c4718108a05f2c545a285f9180e238c0844a1b9cee198a77bcbdf1fde3fe462a8b15134e3e1c4aa8e5d1dee3fbc58a851f1f0e014476289a712aa397462a86cf197213744dd89f714362c546f28e5d0b1e31546178a6b204634f48178cd7170e2dbc52d8a6b152a2c8465d8b2d16a6284c6588d1f13ca31b46498ceb11463df4601904d13163f6a66bccd7047216a45358baf162a30bc65d890319ee26fc5d18bc10d42321468b8ed7035632c46aa83ff16d623746d84cd7986e32443508c50a05f2c5472e8c55183632443508c5094373da464886a118a13bde68586a118a139c65c38c23184a091c66f8ea9180639c25efccf51ff2315466c8c3d1406315462d858119b23fbc4d38b1513ee30bc5ef8c5518b6160466c8ef7168a286c6f3899d204627344d38b15133e383c73b8ca71d8a198c631902f1b661ab4618842320462e940848bc119ad286e61e8c9118253bde4ce902319b230f458a899f1dee379c52d89cd14d2315462d8581187a269c7078e77194e308c766866318c6091c5d7902f1b6632043568a7d1c7630047578a1a9def32446094bdf97be2d1477b90270bf2329c6f38c631c2e2e1c2118c7b1862272270bce170bf227fc4d38b2113ee38843678dc70efa284c70f4e218bf227fc5a289a7162a2c844fb8cbb1972388465c84dd175e345c4ff8b45162a2c844cd866312aa014472f8ec5137e04245e080b903c6321c5098ed71962347c23f81730efa0b1c7378da49c4340bc6e387890efa32a45d78a13196238840b988391d8a36945e081089c2f397458889550e0a385c6bd80ab02113bde62d858115f631d46538c449393337c1c18e3c97bf336461e8ca717be318a67acfef0a3e26ec7fc8c55162a269c7c38c5b12aa014472e8ec5175e379467a8fef162a147c7c380511d8a37944d389551cba2ebc62a8c5b0b02329c4dd8c2f1392379c77b8f870d9e32e42c78a6b204634f47ae4ef7a00630f45ef8c6299eb33b467a8f69186e408c77b8c03105e2e3452d86ad180238ec2608a6914fa366c50d885f1a8a2a2c5da810b20492f7e6118c25048e2f7a7aeca6b14f229f468b8b150a3e3e1c0288ec51bca269c4aa8e5d175e1b3c65c84dd197632c44ae82cd03563e746aa813319022bf46118c2517023d745a98ceb0b661dcc5cd855b1b4a38346dd4f5d920633dc4df8ba3178236c476b4e0d9d82030a640c2cd098238f40b98c8093932a5462c8c2115c632447a08cf51ed230dc5768b6f0b522e1c71e8a5b04721ab46188c0314fa38ec600898b14363ba45458ac7209a392456c88fb02e60b346fe4ff998aa3fe462a89c91c1a31547ae8b091bce316c81a8c5518b616045f3906b187a3e5c09b8e991972384c5a78ba5162a22840848bc112062e8c4df858f0d8e315462d8581133e30bc65d89bb1f0e3f746538c25184638746228d3d1dbe3e1476b8de314d2299c53c8a7d182e2bb46a083230f06355414a8db11961384e63a8ca718893e5e5f38f971c26278c5a78b15199227cc7788e73133e2e944dd8ca7184a308c6228edf1f0a378c5348a6714f229f460b8aed17022d3c4f98eef049a1c0c5d38ef11792))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f046498cb9119a2b3c5668a7114d62ee421785711a762bac54b8d1919c6329c2c08c5b0ae22bac2178d3b185e2ee46898a7314ea2fe45768f411c82142c62a8dd31782324c65d8cb9119a17745678acd14e229ac6da8b9111022e6c8068ae71abe3c2c404821d1b2e27146ca8bd31712245c6d08c15179e3b6c3f78de0952f40448268a3d17b22f743aa8d931f82245c6af8c3897232e446384bf99a32329c2c08c5b1ba6324c5fc8bb9085e15c43208d3b15d6344c4d78cb91b56141c62a8bc1050e10d45678acd142e40e41ed8c71122e18c45ec8bdd024a1d5454b8ce319721d045388a6b11022be45738edb014e41b254bd0110f0a2a5a5fccc2f1882329c2c08cbb154a2a7c5fc8c7d1a3234c44d78c2f18822c84653858118b631546e98bc1192632ec65c8363050e2b3c5668a7114d640ec68c8ca70b02324c65c893717a238845e98f5b138a3abc7fb4e21985e32ec6208db50ede38845488cb1084a375c16f8bf717e2161c6b04e21985e32ec62d8db51ba638846ac8aeb05be14d46188f79204940ee808903b1d1e413451e89c518e22f645ee8b5b06e627846588785059e257469d813f0b2e32045738c490c5e3dd45a98d8a97f3344c3b78a59158a2fe42a885870c5a1c6469d8c4f20ae2a9c6585057958a30bc65d8ce50d42109482b8db51ac540e61b98b1d09222d8c65a5025935e32e421a8a1706e60f6c2488c710ab640926dacc411b6940ee5678acd20222d3481d816f17ba40e281dc9f516aa32e449b8acf159a2f547768bdd020a40ec5ec4db5880632c27e2c581194e311465c8937187e2f945388a6b17a63d6c6768f331f89374e6e98db5185e32ec6208ae3154a2a7c53a8a73196210945b28a590c822b142a8825f0e323a546278ddb1ac602243858bf296cb374c6208c2f197632c42128db515c629d45398d131daa16046388ca7188a27944cf8be315da32dc6a4870b085e2d941668d631522369a65bcd1914ea31144f2899f14e62f8c58e81ab15da26745b18c9319720a1c3a08be513a22b3c5668a7114d614946a28cb5196e318c171879704a63b5c1128afb17b230c46018c7517ba0b7c00985ed18522bac23680a7024a359c8368d03198d374e6da8cb914e229ac6e98bb9085e19044e48b9118e2316c2c08ca7188a36ac7ba4b91831e285c65c8435092226bc1ed49c9942e32e421a8ae318a231c4248898d135e0f6a6e9cd191b6a31046178c93197632e45718acf159a32c450b8dd317921c2c20189c92021374e6178c41197632c42128bc7188230bc65d8cb11b6a374c68c8ce3185e31045048cbb196236d46498cb9126e2b3c5668a7514e629c45358b651bae358c5e98a91158a2e44166883915da3d044f28c45194e16048068c5b1abe3abc6388aeb138a03ac5874b919b6a29d45398da71c8230641758303172236926e9cdd317262a44562876f204a089455a8ed6972728246da8d6305be154c6188e3918022e4c7ed8ed72049374e68c8ce3192632e44668a7514e629c45358e4115da1ab42a984931e82375c4f28bd3188a329c2c08c5b1a7631c446283f30a4a12446e98d7f1eb640a44e249c996b63c644e4898d193d2fce5799056956b2fbc6b04bf198623b5c8124da78b0e1dbc6d38bf11ac12d9653a8a7305be212c74a8c7b16c9327e6388c509d1f2c740078e8ea09b32e45678acd113e28f48034e0d9b563142747cb5d10323a3a5b2c587059a369a6dacdb516ca383452c904d154a2a8c54f8641158a415c5d78c4b193e1e4282bcd191a622b3c5668c41185e324c8088b5b197632c465c813714e229ac82b8bc904a63c644f489ed1c0e2cc458a8ef118923dd282bcd19158a19045678acd188230bc6499011197632c482b8ac50c822d6c52c8c41185e32ec6588cb917ca2a9454f82df0aa630c46008551172a278469d82cf0b02329c63187cf044a309a82bc4251ac536d668c8e0d188230bc65d8cb119262a8c54f8a7114d62f445cd84030c822b146da8ac50c82100c5388a6b106e11e40838c2b1d263b046ac905704ee1f146e44db59b6a2de47d88f5b0f8a2ad46158f3a956b040c6e44db1829636c2662ccc5156a367a7aecdab1ee92d9668c8e0d188230bc65d8cb1209a324c5678acd15462a7c53a8a731c822bb45b28ead0aa6142c7a08837016627946258c45175e329c2c08d3b172a40445cd8db516f2415e2018641158a415c6dd4b9594b232e45528a9f16b61e144f08641158a1542706d04d19722b8c5388a6b1c1a34645398a75172a20dc5b28f5d209a28245f986ad192632e45678acd1d7e40447bc8d451c2d383669d8d490b0226bc1b98ca7188a3dd458a8e06a04b32e45718a7114d6385c6a28d3b1a9216044d78373194e381c6228b151ee93516350813713e6186c7788b331662366e78c89ed1c0d2e5668c8f5d209a28245f986ad192632e409b8acf159a2a8c54f8a7514e6312c5d78b9503ae3a546cd8ebf20222e6c7bc8db5163e385c4f9861b1de2381c59989ed1e31366e68c8a7514e628248268a9f1546312c5ca81d71d2a2ebc5f986ad192632e45718acf159a34ec6a48581135e329c6cd9011173636d458f8e069b3732e45f28b5b13c22f241678ed718c52fce5518a9f1c722fcc5ca8c4a9d7f34645ad8c41185e32ec6588c9319720d8c5f28c3d15c62b3c5668aa31542) (ReplayFast.packedGroup 6 0x34c46718acf159a324c5fc90111ba632e41068a7114d6357c7b68d191a622b3c5668c9317f2404465c8c451892329c2c08c5b141e186c69d855b18e2269c7b54d5f9fde27946228c49194e160462d8c550c3634ec2ad865b18e240345738b1d1abe26fa7b6cd19159e2b346498bf9202232e45f28a7114d63db44d38cb913f6283c5058e07166a40527b6cc63194e160462d8be31eda31c42ad8f5d1a752fe66988a7114d62fe45a88b5318923dd25fccd3117822fe46538581209a34645e08ae3192541366248be316b634646e989e51fde269c5e08c9319720d8c5388a6b209a36fc5078f831ee931365678acd113e25948034bb796a232e409b82cf1de12f8e6898a75133e29cc4f28be315da374c7f78c5b14e229ac7f58d3b176e3134655c9f7134e32e43678d7a976f19bc47c8aeb047e2edc5628caa9fd727dc4d38cb90d9e29c453587cd19fe3fac6bd49d19fc231c25fccd1919262f945718c629ba734646498be5159e2b346e98bc117f227448088e39188230bc53a8bf9188a27944cf8a7317c62bb465d8225196e37742178c3f0d5a30c460182df00263cec6208aa719613cee79d8e48987f31046178cb714ea2fe462289e5133e29cc5f18ed715d938e66318ae396a232e41b18acf159a2d6c1678dbf1b1a28c45ee8bd9145227a64f98fda9bbb31046178cb71bb92bce1b180d30f0a1a846bc8d0117622bca65bccbb04a632c26eecd1914ea2fe462289e5133e29cc5f18a6b188229c47ba8b15159e2b346178c9313a240445a98aed044a374c5e08cbb197208343b78ed70b5232c41b08c8b1862300c1a382df00262a445d2873b059637745d183ff1d052bce5e78e8693a330bc5fc8dd317ca27445798cb71a3230bc6e98bf91882274457989e713d232ec6588403141229d462289e5133e29cc5f18aed19262b8c1128b8b0f9e38e46138c8b1862300c00586ab05be004c61f8cb90d423c6459c8e06987f34ec61f83731e7619046a44c3f8b0227a42018cb90c862f9461e8c3f1e322cac5998b3f13ea1ecc2588ced062a3ba46d08c25179e34b265bc9f318c527466208c2f197632c453a8bf9188a27944cf8a7317c62bb45f289d1196e186c8128c62996f27445078c41185e32ec658840317f231145528a9f196e29645628a970aa210946d64cb793a2283c6208c2f197632c45fc8c45197229c45358cb7135e317a65bcd1917ca2fe453a8c4513ca267c5398be315da4094631895d084a100c5e88c93197204dc61e8ae31a92344c16685811992308c7e28773196e375a6d6cdad0e312a5e4d78cb914e229ac62fc9c91ee932de74381ec93932c5470350258ede100c1128f791862300c16f8013152127465058a0f188230bc65d8cb117a22f345fc8c45133e26746e98cb9086a2b8c4e88a7114d62ee421785710c8240945078c45178232e40698ae314e229ac4e48cb9050e2b8c81c8cb6939327244408f751b563b546c18c5515d6087457349c999722b8c5388a6b18e23b546d58f74a04b31446a48c5515d640944d789c917520f6c4408c5f122e18c454b8f7515ce19f44048e77197a23d43f780a71c352bce68c8c41197632c42018a0914ea31144f2899f14e62f8c5768c9319722b8c5f28af3197204dc7788fdb166227b45098e0695e7318c1128b8b0f9e3b9c1b08c8b1862300c08182df002638e45798d1914ea27944cf8a7317c62bb46208cbb19622ff4550840317a22c845e08c931972034c5718a7114d61afc4408f751e822c5479d8bb9166e1a846c24b3798a2352462a89af142e0dcc4f08ae716662cdc70f8d8110122baa6c0ca7513ca267c5398be3135e2bb45e08cb90e8210d4106876f0efa0b1c6148aeb0a6a36041ed8bb1152e3f7c7414af395e6344479d8b630c8227846a48cb7996e3b52688ca7513ca267c5398be315da2f0465c80d315c62bcc6388c511e762ee46c24f3b8ede2a466b08a911e752a865528aa10ae20adc0628d109c7308943e78b8b1dce30c416f84231916040c3568e3908062f4421784970ab60b347c88f4194e229ac3208ac51ab23d6c6e44fdb964204dc7788f0316662cb40e98f191346387a54bca7114d6245c57d8c7501ce3dd25fccd1914e629d45fc8ead01662a5c3208ac51fb629645528a9f0aa22bb47a08e410aa637ac653858118b6374c5e08c93159e2b345ca8d1919c62b14653858118b62f046178c93197629c45358bd11b6a35646b18bd31eb62714814901f18e2019c2128aac972b40448268b9518e22e9480f4b95975e374c09f8b951a75407e6718cb9119a2b3c5668a7114d6124480f8b1b17b230545ee8f931db52a5e68c8ce314e629d45fc8aed1e82390437d8ca70b02316c62a8dd31782324c65c88cd159e2b345388a6b1a262a5c5c88aeb1e1614d46f090110ab6196c638900d15ce12446af88091b293c2e68c8ce3194e160469d8c5b14ea29cc5fc8e410df62a5c5c88aeb1a262bb47a085530d3a374c6178c93197632e45678acd14e229ac7858cb9159e2b348268a3d17b22f7468b8ce307e62f0465c88cd14e229ac3aa8d931f82245c6af8c389e1740446da900d1abe3c2c4e28c87171231826f0cce30a6a2f0465c88cd159e2b345388a6b209a28f45ec8bdd0eaa365c6af900c972302545574a979a32345c6718ca70b02344c5398a7517f22bb47a08c5b1ba6)) (q (ReplayFast.packedGroup 6 0x3ea27cfc9a71f3d2bc65ad818f15e1354e4fa8d52961b26c45898b0c9e4f2c947934f0f964a3c3a4dbc9b71e5d26e64db8f229e37298478d4a5594aa26e25daca5517692eee5028bba996332ec6358cb0988331ac2c74e7b970a39ea679cca719e53d4e4fa8f52a02b27cc80a4bf58dda2fd2761cb151d8533fe4fb8cfe9a6f162c69b4bff93562ffa54dc9ab15353dc650c8f709f6727d47d94f83934e3e0a606c6ed18193e264fc8f88997314dc67c4fa38ec6248429b8dd9185a33e2632c6e51c21404e8098be694bf297c5308c6493cb34f42c78be118d5374e6179003194e318a617c9bb194e318c66c4cbb997630bc7ebcba51fad2f565a6816f17a931265328c389f8f2e0c7e34e51969a36fa68ccb4d1dd93cc65918f3098d304cc63450179dda0274683500f999e1d8c376900e97eb2e5c5618fb094d729ac80b8bf499c729ac5fa4f7799c63dda7deca6b1f793cd679a8d189a2f345c7284df194d637c2742ca6b1d093b6e6718eda9a6334c46244dff94d637fa701ca6b1c0538065358e009d1329ac7444e4b94d6392a6f9ca6b1be5334e68b8cd29c8729ac7214d3d94d634f261ccd171871324e6498d1894e329ac2694be5969227e477849db82aa332a7adcd191eb6324a535c9db14d53dbe4c68f6e9a6f269c5a58d3694d729ac5f28581194e31145388f751ba62f942c08ca7188a27947f78fa3134e32e47c18b210d9e29c453589f71f0e371c63a877d15f627fc5098e1e97cb338c6e98be5197231044d78fef14e229ac8068373188140367038b152019310668c8ce318823dcc69d8a751a7e29cc6e98be5133e305c5768bb71fde27946228c2f192632e449b820d159e2b345388a6b196e3fc468c8c3105be31046898ac5185e2edc65b8f731a7629d469f8a731ba62f944cf8c1715da16a46498acf159a404468c8c3105be31046898ac5185e2edc65b8dd317ca3fbc6498cbb17a23dfc2128cb09eff338c4f28c45197224dc5388a6b1efe3752808d011189a17f45798bb91f5a39ba579ccbb18822bcc2128cb095e70d8465d8cb918822bcc6584ff1983a3df459e8b87201a40444e28b1507be351c7f881089867029c6194f7f97a63d6c7bf89c49ee729d469f8a731ba62f944cf8c1715da2edc2d48c411a2630bc65d84c1196e309c61882df1ee52f965f28c45176e2f1c4fb8a9f17a62cbc655882f1ba629c45358d9c9ee72b1462081331ac610946584b2f997224dc59e8b87138a130c77a4ce796962be254fcd19197224dc6178c4117ca311454f89c5098627dc5668c93159e339c77a8b3d1956212c5978ef316aa2edc65b86cf01f62f745ec8f731a263fac44e8b77206e27b47378d74953f31046178bb7196e27dc62d8cb90d9e2e1c655898b0486212c7748ba5153e26ac4498aa5153635d469d8aeb173e01645574a9f9a261d7c5628dd4954b091465c86cf135635ea655cc41185e2edc65b8a7514e6300c60e8eac9fd732e408289a71c3d2f965d28be518b63fac6558bb913ee269c65c86cf154a2a7c5388a6b1f32371c3168b9f114e2ff45578aea9fd7224c4d38cb90d9e27dc6bd4be59a262e944498caa9f4729c4535851f0bf23e8a6dccb5310f236e25dbcd31176e31244f28dd31fde2f946318ca70b023fac6988bb7189227946e98fef17ca318c65385811b6204cc6988bb7189227945f28c63194e160462d8dd31fde2fe45518a9f1eda02cc6468fc5175e06ac6254f6d9a622edc62489e51ba63fbc4d38cb914e229ac7b68f831ee936c66898893174a32aa7f5cfeb1a753f164d38cb914e229ac7c18f749edb2a9454f8baf06e6325a5dbcd1919262b3c5668bb717f232e44f48f6c976f40444f98bb69ed708e47744c4b989631c24f4ca0f142627a27b6cf6d1a32338c5e98bd11ba6324c65c893714e229ac7b5861b062a3f1469d8db11a2e374c53589e7134e26b44d98c391fdd36c64e4900d1eea3fbc62289fb138a2d246d88ef49ed7338c65c813714e229ac7b5900d169e27244f38ef0968727cc5a14f6b99723fbc7b589a71e893db67b68dad1ba63fbc4d38cb9169e3e0c5078f6a9b5b36b46e98fef134e32e45518a9f14e229ac7ba8c45194e160462d8d3b155a269c65c8b1f1662283c7034b1f99c62f245358a711eea31144d38cb9126e1b3c5518a9f141e381c58f8b19163a2be46388edb173637b44ef8107138a3b045c48d9e955b3dac59e8b311c0e2ebc0d58c711736312c0838ec11b3e331433f8aac9b5b374c7f789a71972186c7b58b310d42381a7b6c9e5188a329c2c08f6d19c627946228a7114d64034653858113e626ca7b6cf6d1a7526ce5a78c41185e32ec65c8137154a2a7c7788cb11792283c4e489b3135e344c2128ac5026636b42a84d5f8ee616cc67c4bf99a32324c5678acd17f240446af89d119c62cc45388a6b169e3f846228ca70b02403462d8dd319723fbc4d38e07035631c42ad86a11a753f865388a6b1ee9274668c8d31159e2b346498bf920222f946318c49194e160462d8cb914e229ac7ba89d119723f845f149d198e2156c69d8dab17c53db66a28cb89abf357c7b68cb9026e27cc7784f6d9a3234c46af8acf159a324c5fc90111782374c65c80d317ca318c6248ca713ca16047f78c5b17c6224c7b68d3b0ab627427b5ccb9026e3fbc4fd8ef09edb141c6c24d5f9a32) (ReplayFast.packedGroup 6 0xeec62a8c591daa326462d8581194e324c79a84dd15962b245538cb1154a30bc30d82cf13b631446758ecd20961094788813317120cd43558dd50be63ec47fa8ee11b42154c0f6865b02be116c5468abd1c7630045fe8d5b1ff234a46e58aae9b632b146558cda9f332f2464984dd158a32ac66d8b89059e33aa557c159173f2ed44244aa5979239bc1dd8c5518b23b547f4cb87159232ac4d48fe91dd1337664984dd172e0b3c67549a9a096002a7f4c75f07063fa46ea4ffb992617fc2c98ccaa03b32644518cb0a09732ac5628c99185637542128cb099b709bc7dd8cdb1ba92aa634e8aa914c329745308e469d673edc6078dd49bfb30c46fe4eb99d723acc0f586b30b9e2ed27d4c133134130667eb8e6f0776315462d8581194e30646178aab2046337c5328c591daa3cd405a8ff898333f5c73783bb18aa2aac8118cdf14d2299c60c862906c23ea464c889519613ea671e8f3f016a2d9a555cfd71cde0eec62a8c591daa316c2c08ca7155630bc7d48c312096314409982df1e6639bc1dd8c551daa32644d08cb09f1706bc62784ab193226846584c899fae39bc1dd8c5518b616046538c451dbe3dd4727905c95573f5c5a48c591cde0eec62a904b18a227d47fe8ed51932316c2c08ca7188a324c26e8be519923bbc6588bc9174e02741678ceb15562b14099842513420b7c2a9884b1fd638ec6008c8920263e2c61e8fef184629645c287731d6220e45da884901e62fd47d18cca9f533ea473783bb18aa316476a901d05be412c6288f33026626827d4cc99196140767eb8c591cde0eec62a904b18a23ccc7e389f516aa3b5462d8581194e31146498bf71fd6407464d8fa91ff63edc59e8b8b16463f8c77a82f3094e1e8c6868ec5195a30f461190371eea31b45db89a91626371c588877d1426347a7fdcc99196140de7eb9036995b3b747bd8be720453ea67eb8e6f0776315462d8581194e311422983d9176d4076255864f14b235842918c2699373f5c7f58e6f0776315462d8581194e31147f78f7f1fe229a474a4f33993205cc658504b9fae39bc1dd8c5518b616046538c4520963ccc7b08c9b176e40741798d0d20a928be1298cb0a03b114c5b48ff29937412c7998f6107b2326c1ec89a9192640745748a2e97b732c429b8cca945f255433189f516aa3cd477a8ef3145e2f6a64dc2f31a1a40725b4cae919253d867eb8e6f0776315462d8581194e311476f8de31fde3dfc7f88fd394de3f4c5764dc985463fca799d04b175a3ccc16f8e931fd62f1c6e44f339fae39bc1dd8c5518b23b543208ac520962ecc4fa8de718b616046538c4519262ba47998fd719262ba473783bb18aa316c2c08ca7188a3b7c26e8be71f0a404c76e82291f861ab46798ef51c9e1e8c4718b131ec13cce82e8f3316d23dcc64d80fb17862b542f98ef31f52355475190190a4a023c6bf4c9b9fae39bc1dd8c5518b616046538c451e663dec6498ae913ea13747b980fb1de61e8c7518ecb011e326c5a68cf319d630343564c9b9fae3dcc73783bb18aa3b545628bb318b616046538c451936238c7ba4c9b9bce39bc1dd8c9b1f5a32a480c8cac96d3324c57484dd199609bc6b18acd19d62d3477a8b691d961e8a5b4cc9309ba332c5ec826f1ac62f245668ceb0bfa2da264dcc9309ba2f245668ceb18432d6c6df4c599fae316461090451935412e7eb89f51cde0eec62a8c5b0b02329c6228c9309ba29a453389cd204639045db8be70d5a209c76e8cf315562f245668ceb1fc63bb409587a31d463b2c047904b110e2d6c6df504b9e6a0a8c2fe8d7f1b2e36fc516904a95573f5c73783bb18aa2aac76a902317ce3b745348a671c821ab462d8581194e31144e68bb71d5a2bb44fa8edf1bc6324c26e8cf31aea2ee43208fd30eb6414c66e8ffa9aeb212c64c89a1196140de5348a671d293fae7eb8a6f14da3a527b3c6ed1ecd32ae649807f13b52cbe372875b18e52a7e3be8a131c3d402658c8229201139be64c8f3519c530be6318edd17ce30bc811900295e72be462ece4f20453ed67eb8d311f6a374c6718c5d0b0131367eb8a029eff404c7f7501198762c0469e4ff194da299c623cc47202532de34c816314aa373a559ca251996324a766cfd70f562b1443f844d1e2230ac75d8d5915663b32617cc63185e3b745378a6d17ce326a5dbcf3720462bec63a905d94de29b464d4ffd826e3cd47fe905d10b93ff67fe8d1d0f4603ec4fa8ba51de53ff609b8f351a3a1e8c42e8cbd1ffa28ac05c8bb7174a3fca7fecba5026e34743d18f3510ba3ff45db905d1fe53ff64fa81371e6a217465e8c931a3a3b3c1148ae91ffa2ccc5988e3113da3862566cc99080632c2567ce4f1fdd26f64de8edc976f04dc79a899d10ba267c73b4a73971634fe7268c631db929d62018fa2954f32645538cb09ee72b2c64e8c92a01b33fc7f74c6b981e309a50eca1d147a32646714f9d9402281c2624a1f94d6401e50e8a1f200d3c96212895d1d6127ee4fd82cf16a23bc27e5c5871f95376656181551ab13b865cb86ab15862e3c3858da115721dcc7708dd91bee07b45308f2494c720dc1488a62997732ec7ce8ae51e9a338a51fc295147d3cbe2128e4b158605546ea4bcd9992308a75ec95d059a3af2697c9c71a5d411e50e9046999b28746664d2997422f346944fa9863a))) (q (q (ReplayFast.packedGroup 6 0x30c416f8c99144a2acc6588ac31d020fb41668e91084a077c7438dd50dda3c225b4cc9d00a62da466b826f1daa16447d08a8918de10bc7e54da39a16280c6768cdf1b4630dc8178fef15560e8c4e78c3d18e62c644d68e6f077631541f6899b1926137482c8cc11ae22bf45b88c51180e1a8472e86d719de2d4c65f4b7197062aac1918c9909822fa41b08e91196140be55583a31cde0eec62a8ed507da326482c902f1556273c64c8c3d18e62c644d683ed19621a8472e813116e22fbc5554b7195fa186c5b8502f98a2161c54086a51d2232c26d1ce6f0776315476a8da318a22aac4e78c99187a31cc58c89ad07da416465886a120d22bf48178fef17df08941298c0917de3b5a817c9cf205e31ca65fccbf19d5368e82c89cf193230f46398aab1962368c4ae8133158a10946b182df18622fdc5408fef1ae22bf46b7c4c1184d2a062c38a809b4732643858cb0937b26f47264cd782662b141378d6296d32ba4649504389ba324c8218ceb169a3f8c5b4901713ea2d544e7899f133a3cd45d28ef50256129c3d18e771d9626b458c8e5f19ae2c645908f7316b6368a66bc0b917b1368e7328da3122626e2821d017183232fe555901d171630741b08c430b520fb46498c5315162b0c65f8cca98a73d9c555901d1716307461882df193237542128cb096d33f5c80b8c19155639bc1dd8c551932324c26e8bc916d230f46098c911daa3144562878519d63df461882df1ece37542128cb096d3405c4e78e6f0776315476e8c7316d2314458c8c9315d208a469c8e4c96d3405c4e78c7316323b745e48c1919262da457482291a7239325b4cfd71dba2f9c4fa8e6f077631546478b6915560fb476b82251806004c6044b699fde2da47d04f679ece324a69cc8e31a723aba60ccfd7139e306462989db18e6410c4e789db18e62c644d68edd1cde0eec62a8c511c9a3ebc5a58cd705e61e8c5888ec5103e3e3a821cc912086306a629cfd7183227d473783bb18aa316c2c08ca718a632446288be518c63b746b78b4b1c9935be4e78c731dba39347d78cd70f463b146b74c5393ea3ff460d8b491de1276e7eb8e6f0776315462d8581194e30f46318c130c3631446484cd793ea324c5748ef497cb3ff45a48ef0983330647eb8ffd139e39bc1dd8c5518b616046538be518c62bf476e8c731826324476a822919262ba458c89ad0266335c17987a316223b145d789db155632645668e4d1f1e32c45e089a118a634124edce4d09ba324c675807d1f1d335e6528e4c98333f5c4e78e6f0776315462d8581194e30647eb89cf1cde0eec62a8cd71fae32645e48ffd139e2aac64984dd026633244ed8fd7193204cc5a48bc913ea3ff45558e6f0776315462d8581192613747778cc919620b3c16689a119d6154c4258c7b1e4a027451f85370ee635546658c23163a303461e8bc318e608a44d68af693b732c46f382cf059a26846488ceb109630dc3b98f2499af3b546488c13187a410c6394c1998c63b7463989cf1c9a2c644d6899b1696237c5078e5d094e1c1436b8fe719dd410e58c89ad169227d47fe8b5516423bbc0e98a0b141e410a80bcfd7155628e451b8c991cde0eec62a8c5b0b02409c7bd8df11daa30f46158a0313ea405c60c8fd7202e2aac51b8a391be2322c7bd8c3d1cde0eec62a8c5b0b02329c62285a91dae3f1c6138f7f184613047ba89a719e2335a60ccdd31832186c6288133134232c280bcfd713ea2aac51b8a391cde0eec62a902718b616046538c45133e324c4ce8f3509ba2f2480b87a31d8a30646e9901d1e6633ac6288f75169a0f7c58a8f8f19ee237c53850179fae27d47fe8e6f077631545b48c5b0b02405c7eb8aab1cde0eec62a8c5b0b023dec61e8a37147237c45b48fb31846322c6538c451706302c7ba8f7f0b16329280bcdd31692405a60ccffd16923bc2555cfd71cde0eec62a8aab1832276c7eb8f6109ba324c7cc8bd9154e30646448e6f0776315462d8581194e3b3c7b08c99145d3b3e6178b4f16e23b3c4308acd19d62d6461049db9406337c61e8db1a0ba3dea7b0cfd719263e6473783bb18aa316476a8ccb18b616046538f61185e2e1c6d84f6189ba324c7cc8bd919962a9c60c8c891cde0eec62a8c591daa2d3c5b88ecf10c22d7c6d88b8919d630864b2807d1b7d26a632089a09f333f5c5538c19191239bc1dd8c5518b616046538f731f3230bc5a78b711d9e21844d48fd71cde0eec62a8c5b0b02329c60c8c89154e3e646178b711d9e21845a78f73192613745c48ceb00fa227c61049a9954a39bc1dd8c5518b23b544d48fd71cde0eec62a8c591daa316c2c08ca71f3230bc7b08a5913e62b245658aa7183232246f38c45192604746568c3d13b63ba45d28c25168619046ec8ecf1d9a2a545be8ad31dd2138454982df1bb13b362a985af1e3a31b42f98bb71aaa2c4c0758ada954b324c26e8cdd159a33aa66ec07d113e2d6c6df4b71969e27cc7784adb969e2b6c7784aa996e22aa27b0cfd7183232245558e6f0776315462c8ed518b616046538c451e6a3d847fc89cf1ae22eda7cccc59193232c47f4ce6f0776315476a82531fd12a9e7eb8e6f0776315462c8ed518b616046538c93154e3f5c5e48e6f0776315462d8581194e3e646178b871b612a9e6658aa719ba2a946174aa79fae2f2460c8aab1cde) (ReplayFast.packedGroup 6 0x39bc64c8def12ba32c26f7cde70776315408489bf1206238c6a18ba318a21e0c6f74d0d93ee2c644d689ff164222842d78d0d1622371c509877d1d3d323e7c589c302be32ac7744d239fae3e2c4e1815f139e39bc1dd8c551daa32446099059183630f46398d23191e322c0058cab1dd1323e5558e6f0776315403b8b151f16324c26e8c1d1b6640746478ceb11c6301c816504b9f16324c26e889f19d62b3482549c39fae39bc1dd8c5518b6160465389c31922420c7eb8e6f077631544e18c911daa3e2c5558c9309ba2e1c2d48fe919163b8c6058ee71b662f2480e8c5119d63f5c7c58bad1cde0eec62a8c5b0b02329c6228f350bfa35b458a8ef716a62f9c80989ef139a33dc1fe88a10e0a3b1474e8e5b0ed228cc4b2889f197928ce0738b53146636fc5ac8efe9adb3f5c2fe8aab133e39bc1dd8c5518b616046538c451dbe39347d389ef13ee1f346b680511d8e1a846c24fe99fae326400589c319223e2c5c38c931fd232ac7c54fe99f76332c7f48cb0a107374c6318edd17ce2bd47eb8e6f0776315476a8f8b175a3cd405a8ef693873e2c6098c1b187a2e1c7bd8cd9016a270c8418c8b00162bd48318f8700a23b146368c37047232ac77450839fae304c61e8f8b183633644e18f7b21062aac2d48b87192613747718fa1151e407458a8f8719d601445a983df1ed13e867eb8c1b1f162aac6098c3d1ef602d48418f13175a39bc1dd8c551e6a36cc5478ef7191d3da67628cf69f173f5c6498f8b1a1627d47b48ae91f413da67eb8f8b1ed22c545474f699fae3e2c8228fef1922304c61e8edd1ed2306c7268fd71f16342c6498ae9202e29946488c13187a33646e484a705e604ac7fe8b4f13e63bc46648b15133e278c5078b1113d63c8c6ab8e649ed33f5c7c5901714ca2aac54782251cde0eec62a8f690ede34e464984dd156a01f40758ceb1ef2300c0098d61190a35547eb901714ca3e2c6488c13187a33646858aab151e351c3d18ec510222d2c5b78b8d192613745de8b6b19fa3f5c80b8a651f1632446098c3d19b2342c5558a8f1a8e129c0958b4b044a39bc1dd8c551ed21dbc5aa8b21192613745d58b831372302c7328c8b18062cfc35580131ac22ee4516807d19d640746dd4a2d9fae3e2c6858c9315d2405c5328c91182630f466c8d471d46023c2538e5b025620444e68eff145a35fa67ecc370a060b2c03e8ceb17163de45cd8e470d59321664284ab19f92ad67eb8f8b1a16324c574901714ca32446098c3d19b22aac5478d471d46023c3d18ec510222d2c1128e6f077631547b4876f0596140c4ee8c371b2e2e0c5dc8ab51815391e78d8e469b772f044b08dbb057e350a69ccfd7202e29947c58c91182630f466c8d0b19262ba41518d39151d3e2e7eb90171cde0eec62a8c5b210633b47eb8c9919262ba473783bb18aa29947c589ef05463fcc3d18ecb1dba35a476a8de71556316c2c084dd02662b1475c8e6f0776324c26e83d511ba2f646aa8b1d035639aa75cceb91cde0eec62a8ed5158a04cc52d8de71932324c5118ccb1aea2c740d58e6a9aeb355414a86b30e32313c66b870b19613ae65ec8eb91aaa32c4166870b16c626846ba8f250aa6300c5e78c0d19e6286c6754e0b99321c2c6584a1b9032362a75cca5b16d60a545ce8eb914c53e2e6b48e6f0776315476a8a5b15562f9c7c589cd1c9a286c6498ae9133e267479a8f871c163aba7c5cfef09563f2c7268c9315d22d2c75787a31d963f5c0d78c4f132239bc1dd8c551daa12ac6498ac51f163a845e48aa5193935a67eb89cd19262ba473783bb18aa3b54532899f133a3cd46288d6919262ba44fa82a31fe62f9464984dd19e233342fe8e9a999b324c57484dd199a314c6754be597ca3b7469c8e4c9ad327bc73184a71d5e393269ccb151a7135b64d381110f9a35b2678cc9309ba1e1474dcceb18a72b146294eff9e6a3bfc7c98cbc999b1e8c7658b4d16b636fa5f2cfd71cde0eec62a8c5b0b02329c63189db17c939ae2538e59025639ac3cb8ccc9437324c574899f133a3cd43638a1b1d363722841ca651cde0eec62a8ed521063f5c7898fef134e304c61e8cd91cde0eec79a905919e23bda841caab1cde0eec62a8ed50ede420c6288c9914ca304c61e8cd920b2039c7558c1b17de32c2841cc9914ca39bc1dd8c551daa296c5558cb112ba420c5558c9919620b345328c13187a33647898e6f0776315476a8a5b1bce324c26e89f31ad227cc5328c13187a33644d38b2d16623c345d28d34965b29946098c3d19b2269c5968ba51a6935a67f7876f0b0e12ac6b0801318f635a482c8b4f19ea0a546b28da9174a2f245e08ada99eb35540d58b6319ea27b46d38b2111423a647958cc91ce5369e67b8bc10556369c2d98cea99eb2aac5a7876f193232c44ae8e6f0776315476a8de7035641a472e8c370e0a3b6467b87d31a85420e60d908320b23f5c7898fef134e304c61e8cd91cde0eec79a8cf119e9420e7eb8aab09821dbc8414d69962a4162596c9a713e61b1c4aa8f0d1d3239745968d68a02f3f5c73783bb18aa316c80b8da3202e30648218c431e662aac2d484c1184e0d841f68c9907463a446584c439fae405c60c90431e662aac2d484c1184e300c0098c3105be0d8462189f507da39bc1dd8c5519262da45558c191e6616a42608c2706c2)) (q (ReplayFast.packedGroup 6 0x35ea697ce6f0776383c21780591fde32a45978a9a99bb2d4c66e4d7199322b0c54c8c9118b2342c6558c1b19621f3c1298d7095332a646978f71133e383c4ce8f351cc63a8c6978c9315d23dc47078f351cce0a8c41389cf011e34bc7f18f67159a324c5748ab31f2617b45618bc11afa2ee471b899d1ee2394c707853518f22ee47f18ab3144a34bc7b38acd178e395464c8e6f07762f2c6eb8cb10aa6212c0f68a17181a31ec62b8bfd1cfe33e42378abd135e0dcc6ad86e908aa0f541868dd1204e369480c4e379c6e2f3c67c86ab18563562733ce6716be38d2731ce63136208a458c8e5e9533324c5748f71133e267479a8dc91532398a697cfe31ece2b346498ae91ee2267c707899d1e6a13745e186310f82245c5ec8e671cc62b0c60680fb0bda37241518d2f0aa6142c0958bc119f22f3c6b58bcb1ba93f8e6498ae91ee227d45aa899f1c1e267479a84dd19d63f8c5a6812b1cd239b48238e63104e0a8c4cd8b21135e3b147b286310f82399c69785ed0cee3c827b2cc9315d21374675899f1fc62d341518ec51c1e26bc590899b104e3a8c047812b1cda39a47b889f516aa3d947c985ed0cee3c8650b8b5b06e63c8468f8e5d0c1e2ca46b5839d08ee34b477c8faa9ecb324c7078f351ec93b16751808f0f463b147078b1500fa0b2c69789dd0f8236427b2cf731eca399a823cf711c1e26c448b82291632397a72bce571cb239bc1dd8c931c1e13745cd8b971aaa2f640078b1d208d3f8e26e8c9319d62d347b889f51c1e267479a8fe317aa3bd44138e671cc628645ac89d31cc1322673783bb18aa316c2c08ca7188a3b7c6444f71974a3dc44cf84a713ea324c707899d1e6a2ba46e48ef51de6272c59980fb1c553f8e64984dd19d63f8c68c4f719ee22ba46494f71894e2e947b84f2d9c6a3cb47534f7193ea324c70784dd1dea3bcc7b880fb1ee62f6254cce0f1e6a245c1148a989ff72e2c7db4e1997123eea761ce0f0a0e13746498d211ee62f645ac8a190f0a35da637cced20b1348655985fd1a4135c67718e8598620b7c7554d219ee61e146908e0f0f0a3a143664d219a422d6c5184d219c1e141c4d78785142e3482755c253084a3752742ca171d0932b673783bb18aa280c66f8cac946336fc5188d8c937b39bc1dd8c5518b616045c089bc9d0b2d6c0c78f2095572d6c1b98f209f17383c6bf8d97122e17b46394c5d933a3cd40738c5c938739bc1dd8c5517122e2c5018afc98bb01dc73b505b9fae416a77bcfd71ded409e7eb902699bf3f5c66f4a039fae280a7fccfd71ff140ae7eb902a99433f5c65050459fae4112674cfd719d13f0e7eb8fc29f733f5c7dc4e959fae3a52756cfd71d59344e7eb8d1298b73f5c62d4dfb9fae37ea672cfd719c939267eb8e489d773f5c75d4d3b9fae34ea720cfd71c813cf67eb8a0714023cf46894c919fae3242685cfd71a1532b661e905d1959322662e8c88991f2b2478e4a8f982630f46394e0f9c1e3f5c73783bb18aa2a3c64789c31f162aac62d8581194e3114742858718a22e9405a8eab1ee93a1673783bb18aa3b545478f8b191e2aac3b78a39146e302435280b51d09383e7eb8f8b151e323c05a9026991f2a3c08e8f8a951f3f5c4e189f31f162eb473783bb18aa3cd45478fd7138627cc5908e6f0776315462d8581194e311476f8a65191e3f5c4e78a651386267c73783bb18aa316c2c08ca7188a267479a8e0f1fae2c547c5815f139e270c73783bb18aa324c26e89ad1ae201dc6378ec31daa38645e180b917b22b247fd89c3162a27cc03e82cf15b53fee6758b891ff635344ec4e0f9f0a383c7f788791d85323e57c8e4d1c9e27fc4d68b191dba3fbc61e86e5191e04c468e8e5d00a2371c3be89fa951f3fe476a8c91208a2a3c6098fef169e30f44d38f0d201a33624fdca131a3d323e7eb8f8b02be270c5558e6f0776315462d8581192613746648c230746323c4fd8cea991f2aac1918f8b170232647fd8ee91316352c6e087731961270e7eb8f8b1cde0eec62a8c5b0b02329c64984dd138629944e78c8f167a2e1c5c48c6319d63b746398be71c9a2c6480e8fef198201f46868108a03b3e2c08e89c2991f3f5c4e18a651f1639bc1dd8c5518b616046538c45191e407403b88791f0a348a80ecfd7191e270c5328f8b1cde0eec62a8c5b0b02329c6228edf15f2393c3728d23823a3fba647cfd7191e002c64589c314ca3e2c555899f1cde0eec62a8c5b0b02329c6228edf19261374691811d183a36cc802901d19d637bc7eb89cf133e39bc1dd8c55133a3cd458a807d16a604241fe85af1cee26b46868b1118de1a846284defa0b22be47d38c91135a2c644fb8c510f9a35ec4aa86a11cb9348e7eb8c8f1316315c6a5800b17f61a746918f8b1386057c4e78e6f0776315462d8581194e318c57e8edd18e62f9c7268def193a3f5c5558a45148632646098c911bce2c647c58e6f0776324c26e8d0d20963f5c73783bb18aa316c2c08c99192613745a98b4519d6308c6e087731961412e0848bc100fa03ac6758d551ff62e6c6628cb0993b04747f74def9fae304c6488de715562c644d68f8b02be0fb473783bb18aa316c2c08c9309ba047453f8fef1a1a37bc5a98b4519d6308c7fd83231b820afc0808d43199632744b08ac9209603846a68bc31a4a023c6c84def9556) (ReplayFast.packedGroup 6 0x1aac67c8da117822cfc5cd8d55196210744c68cb512423aac2f08dd7158a3b445dc900aa0d32a647b98b151c1e26bc73783bb18aa316c6768d21170a270c61b837320d141fe54c8f73162a383c4d78e6f0776315462d8ced1a4241fc5c289c3186e0dcc834507f9096315c16f8c3115323dcc6568b151cde0eec62a8a03187a316c6768d21159a383c60e8bdb18362f045a7907f19ee042403b8c729ee72aac6908f6719262e247b98d21171232647b38acd0016262c6158c5719aa2b0c5cb8dd51b422ae46584cd59a422e244c58c5717b62f040058c2b06a632645558de71ece2b344cf8e6f0776324c70784dd19962f6462c8da1167e2e6c6aa8cb1083a2c5c490898d1bae32d45dc843919aa1da42688e8b18ba2f146ca4f739dd23e9470c8cca9f4b34845c48c991ece2b345658b9719623e9464c8cb11a422b0c7b98acb174a2a0c5c48de71ece2b3473783bb18aa316c2c08e0f157211bc3b98abd157e37546a182df0aa607b46158c311c7638fc6068bfd1cfe2b7c7718bc3012629f46ad8bc118fa116c7bd8d5d1ba6295469980e1187a156c80c8d951846276c3048e9916853e966d086ab0a1630ac7974c599932348429b8cb097b732646908f67159a2f6c6494aab993234847b38acd1532324c7078c911a16411460989af162a2e2461e8aab1a422a646858b8918b232447b38acd19262d3c5a28fa5183630dc6658c1d111a2862555caab17823e6c806898b18ae2f6a806cd2117123d9c7748a831ef6336405a900c95572c54707907f174a04225edcd9f19f22e5c5ed4adf9a422e247b38acd1926002c3558ee91b3e33e45cb8adf19952866645800b1dd1348654c8c931c1e13746758d2119962f6450c8b5915562bfc2318f1719562bfc38286cd164213746498ceb1a422f645ac8e0f14322d5c4cf8c6f16a62c54318896500fa38cc7178d8b1e5a2cec62e85f1059532ae6488d0b1956306c72c8b87183a416461882df0c6225946bf8e31177235da6bfcb591c1e28644cf863112ca01f47178c5d1afd31be70789af09ba324c6758d2117b22d6450c8e6f0776315431889651c623b446378bb91d863144099837307b531be78b8aab192613746758d2119962a6473783bb18aa316c2c08ca71c9a3b7461e8c63140639646378cab183a322c618800b05be3ba45708dd69aef383c64c8373196235dc4908bc91bad3c5e57f813109ba324c78b8cea98df39bc1dd8c5518b62e1c6374e59993228ba57fce0f09ba324c6758d2117b2286457f4cdd97720f6a555c4dd192633ac6908bd91c1e286454c8e6f0776315462d8581194e32b45558c93199632ac64c8cb104a62fb2555cc2f059e3c5c55581309e2f0b3c5a889f31de1389e78b8e2697db2e1c7dd8bed1f6d34867b98d211cde0eec62a8cdd059e3e946288c99196233741678fa51bce39644aa8bc915862a6473783bb18aa39dc7048c99196239644aa8cdd059e2f2454c8e6f077631545df8c9919622b2c3568c3105be3cbc64c8cb1153239bc1dd8c55195a280c66f82cd15fa32845978fee977f2efc5ce8c99196239643668cdd059e2f245618cab084a37542a98f1d00e23ed45c38c9919562b0c7598cb09f6b32647b9889f19562b0c65884251baa0b7c659884b16b639bc1dd8c5518b616046538c2f18c63ed41668edd02be3c947748e4d179e2cf45bd4bbf995a280c57e84c1177d382673783bb19ba0b3c7d28de71aaa32645078cb11cb2315462d8581194e38246558e590e0a33745e48ac315962e1c6448b87183a1ab461882df1e5d32266448b5305563a147718ee51576193c6ea82df162e326c73783bb18aa316c2c08ca7188a042467b8e5c9c13318c76e8be71c123fbc79a8e4c9cef32b45018cdf187a2bf426087cf184e30c416f8d2f084a358a79acb1d16a60aac79a4e099932047405a8fb49e6b383c4d7870512aa267c4ce8f351f0e382408485f91ced39762fc8bb69d0b2b0c7424fa5953232446858fa51ae12efe3e78c2696f701f46c54e5999ba0b3c5e48c991ee6348454c8e6f077631547078e59113e2dec6b88de718a22efc64c8cb119562dec66e82cf17922b0c73783bb18aa316c2c08ca7084a375416f8c311f6e318c57a8cdd1c1e26bc58a8a0f1cb92efe6568a0319be30f457e8e8f1dba30746aa8c3119620b346508fef177e01f47264eb3884a3aca5bdcc991ee6227c72c8cdd059e2f245618e6f0776315462d8581194e383c5bd8b3d1fae32ac5c38b8115fa318c6118c131dba244c6488e8f1c9a379c6aa807d196210945ad8dd51b16154c7658f1d161a01c48014fd79ee6227c72c8cdd059e2f246908a991cde0eec62a8e0f195a280c66f8d0b187a2bf46f38c511d1e3b746aa8e4d00fa2efc7eb8fee977f2a6473783bb18aa280c61e899f1c1e267479a8bbf11262cbc73a8f8a9faf13042d48c270d5a0d846188ca11fae410266ece0f142e3372705cc2b1e21337666e8aab1c1d33767b98a991cde0eec62a8c5b02621b3466e8e0b137a33b482c4e0b9ee61b3466e81311a42382c4f98b511de126f673783bb18aa316c2c08ca7137a2e1c5a18d3e9c172a6473783bb18aa316c6b88c511c1632ac67690589c1732647058ac31cde0eec62a8c5b0b02329c7268c891dba318c60e8e8519612cbe7078a99135e39bc1dd8c55140630f44fb8893165e)))) (q (q (q (ReplayFast.packedGroup 6 0x4144fa8b2116aa2a3c4d68e1f163203ec5148e29136e28447115045969641627e7cd2f1f9d342e6859045023a02d48135045a08a3fbc5d289ff155641147f78ba5134e32446098c3d1a6a31ca547c827151d39466978eeb1de62d3419485271e95305e5178d5893ff2aac64c89f7134e2c844ff8b191c0e371c509877d1c3d2a7e5558c99163226b47038b2113fe1b944fb8a9f1b8d2f465728c4099bb27044e38f36a01b3b446718253201a33745e8900d14e23fbc768900d04a6338c60b8d2f1e6e3114806825319c639445e882530f9e338c5d489af143a0dcc73789e517c2309c7428bd717b23b6a728cd131ca20b7c6188efd1f8e3b6c5838f491f65394666a8ac5084a2d6c4d08dd502662f4c5eb8d3b1db617f43c28e50982f32ec8078f7d0d5a322c6188c1699bb32ec8078f7d0d5a322c6188c1785be3a3c4d78a1706e63a146ff89e5124218c460b8cdd1bad3a3e56f8d1294e3389c65d8c5b04a61f3c1128c2718620b7c5388e8f159a31c469d82cd194129c64d48d12a01b16046538c451e6e3fbc6718c73187a304c806899f133a28e451b80b5023a29c2806cced1a5e329c6228ba51e9232947ac4a4d984e29346b24db9a0ce2c546dc4c659932269c48b8b1918c9365e69784c31b2d3a663f78ae69c1b32647068ed493b73f3464c4d33999e3e965f08bdc9d17304c2c08b87170633b47458c22982f2b1460b8dd49517002c545815f1f4a37fa6e2c9ff1b892b7e2128ac515be37526aeca6914ce39027ceced11f392b7e37687631bfd2c163b98b049c7f26bc1b986e894bb29745b68a691c812afe5cb8da098bb326478990591f063fba66ac3631931402e4668c989c4f0a1c64c4b118e823262768c43519312d5e0698c989a5f24dc64c4f9b826e3262833c20d19312aae3678c98a0ff12ac6fc506995063ba26fcca591f9535be2d48d6e9fa332643678fd11f063d62793cb8716de3c9c6fc8b8716de1ab4645800b151641a47254df99efa25a44518ce49e4f0d847be896911460d4c5458a67171a37ec6588ebb1e7237fc7b58b9714f23c9c6fc5069971a29e48344a8b8bfe3eea834cc8b00161ab45cb8fa50472391a617cb5300fa039c1654de5962a039c6f24d71991638f2828c9fd20a1395e7078fee996f174465b4bc59846280c745c3d91fcd37c65328b0319832c8464c86cf20063b744ff89ad17ce3fbc66089f71c3e1df46e34ce9947228dc5c38ce90f2a37c25edcbdb07b52f6664c8937199e2b945ea8bdc97b715843744a4998b616025f0cacb17c1324e56286411ab1401e8038c92943f287c6494b0f992601fc0aa8b0e9e973d2c6494ceb99d6324a7a6cf4d19252dfe03b8b7e9e232e5c564844d1e2137c63908df09f4b164c7744c4997023daa6cbcb4d13fa3bd27c9c5ed1f261f046cb4e0b9c16375276dc9c5188a3cda737c99f1cde381c58a8f591a623e9c1128edb18923fba57acc990d9e3b7466c8be715ea39326facb6f1be9275e77a89d71dd9305e37687631c952bb660b8aec9bb32a0c7744af59f0e3fba647c3d5191d34262ad8d9e9c1f269c3ad8d349b633b745f390231b613f5611c8fd49387326449b8d46995b326409b89f31ddd2c0e61e8c99026e2c0a7b9cc5b1dba160461e8b03994e2c0a515cc99126e27d45a588df1c2228ac77a4a99962a02e403b89ad1c21332e5c281011b41294e5298a4f1c8931661c18ee89d5728dc51c8df09ecf40446584acd9cde2bc465d4d218b6640446584b43994e326409b8c3d18c62d0c6114fe7993224dc7f35051968207348284c999932324c6908acd1ece3aac6158c5919962b0c6ea84251961316664c8c59153224846584a9995323dcc6568d0b1d56270c4f98c991a422b3473783bb18aa383c6588ebd1a1231427b9cf7315ea34845c48f67192637640038cb31dd23e9470c8cca9bb337645dc8c931492332c64c8d2117122f6c7b38acd1926383c26e8acb18b22f646d086311962248470c84d106a63a2c5e28de71a422f045d28d951cae118a57acc9120b129265248eaa9bb33aac6158d211ece2b346498dd71bb209bc6654eab9ee634847b38c9300163aac5c48ee915ea30f46098c911f4a38646654eab9ee62a6473783bb18aa316c67690589387348454c89c319323d9c73783bb18aa3aac6b88c2f1a423d9c524800b20d130be5018c2f15fa3a146584eab9ee62a6473783bb18aa316c7558c931516332a755cced20b141a67d28ee8949332646908ac31ece2b346158dd5084a32c2617cd211532270c5668e6f077631546568a03183a2bf2545cc991a422a644e18f67159a39bc1dd8c5518b61604653826f1c32336c268800b13162a2c75b8cb118b22fb46178f2512ba29242c84f73993234847b38acd153239bc1dd8c5518b63dcc6568ced20d23aac83f8d211ece2b348348ac31ab22a647b98b151cde0eec62a8a03187a337c5558de71c1e419c6288f9b1a5d3aae4e18c1b183a3a14658506989ba32646498bd919962a647b98cad162a383c4d78e6f0776315462d8ced1556379c6908f67159a41fc62c90691d56324c665906909ba2f645ab8a991ee632b458a8e0f135e2c845558de71a42267c73783bb18aa2d3c8338c511da22cfc5cd8e571aaa04c44c68cc91622389a768cc59193234847b38acd1b421aac65889211d793aae60d8c1d1916) (ReplayFast.packedGroup 6 0x47405a8c0b18fe37ca803c5ff0b26401a554cb991551292e58a8b5307be33da6c2cd8514ca02d457a4d85a00626b458c86a11c0d383e4f68f189f3f160465bcca718893e8e3d58ac50f8a365c7d18cf9143e142c2268c0c9b2f100c7b34ba19742365c65b8f9f1c1e2e145c48c35153e3612707cd97158a2e847b3842508062aac6ea884b05be3a345d08f67080610944ae8a9f1b2e32dc7cf8ac51c1e2dd45cb8a1f19b614dc61a8eb11496370c6c24e0f9096315c615855317423d9c2018a9f1b2e32dc7cf8a39146e368429b8773143e323c8018e43151630d45814aab8dda1d8c50f4d859b0a2aac7074d85960631ca65bcfa7171630746458c3105be2b7c7b34f9f938e130c7cf8d371a622a7c7ac49c7938e338c7a48dc89b2f2e846bd8d970f9a35246908ed511f22bac11f8bb9021632dc6188f7d0632344c2c08ca7188a269c69a8a9f18e6318c5938f589b2f35ec6898581194e31144d389f71e2a2a7c6cb8f589af727dc44989a7174a35ea580c403158a35646ea858d124230347254d97934e21e46bd4ba1997633245d08d9717721f3444988f91602269c6c289a719fe26dc5628cc91b723f4462d8aeb1f5a0b7c6188d6f153e3c4a6c2cd3b19fe3f42580cd131a923b542c08fd1136e2bac65389cf021608fc65b8c311ade318c57a4d97997633246dc89a71e2a2a7c6cb8bd30f86227c4b28fd11882316c69e8a0514022c046c28d3b1b1e31c460b8d1306e63cf26cbc9a71e2a2a7c65d8d97164227146dc8c451eb1305e4db8ac502660a547898c17149a212a789cd311eb1363e58e8b5d1b1d361635087851b092c866dc8d971642269c78a8a9f19923c4c6988db91eb126de3858f669c532f5c0aa807f200e338a514c37313c133265a882cf1e093c4e7b387cf04a63b8c3568c8b1862414c00582df1f763cba590ca9f134e3c545908b8717023c4c7ac8b07199234c2590c9c5188a3d627e8c581194e31146dc8a9f1eb13c4e6228a9f1eb13e9e1298f66a0a7055403f8e4a9e2b1d6c78a4e8b9c9a3b7461e9059167a2e1c7458ced20a63d624d1c1731ecd269658c8e070d4231424efc9df134a268c2608d3b0b02314462a83bb194e311476f8225133e3e9c7f78f1319ba33b469e89f51696270c79b8a2b11be354462049df898234ec2c08ca7188a3b7c112899f18ba277c2608c5118aa0eec1128d3b0b02329c6228edf133e3f4470389a7135a3e9c7f78f371f0a3c9c65d8b5300fa33da4efcced13be269c4d68fa7151f3fbc4e18f3693bf3b7c4cf8e0716622c5458c8fa713be3d627e8c4c11a7616046538c451dbe267c58a8b191f4e2e947e84f55971e2dbc5c58b971c8d37165aa8ced1b8941162608e909f531c2c7d44e27958a04cc6908d58946332ec5ec802117c13c467b38f110a6e287a771c2531dc5355676f8e4f1386329446f8f369f273d7c66e8f831fdd3b461678b511e0938365ad86a11b361e147af8f19142a2792685ce0d1a1530be8338c2e9bcb419c6f250519a5e414272bcaab1cad2f6e7688bdaa017402c7c94a99953232624ebcd2f13ad3e565558f949a3334bc68c4de79bce03ac6aa896115cd2dfe5bf8c989e0b3e6c7824cd599aa28c27d9cd2f1f652f367cd8bcc9b7736ec6f34d439a86379a5eacd2f17a937266978dc8a013402464c4f319e6232624e4c9c9193140e671390389a8b351464c49e193c232627b7cf6f19312bc65788c989f9b3f3464c4e719f3639c2757cd2f1d5d27a64f48c9893bf34bc55589de9a6f34dc64c4d539a5e354a837cf9b20dd33267cd8cc89fcb3e6c7f250539a5e414a82acaab20a93e1e5558f8693ab2aac4ea4bff95562ffa593cb2719313e0e7c18c98a07f40fc64c49bfa0ce26fa54dcaab1535408669790209ea73d4c64c4ed395563b4a764cf9b1991328e6518c98a02b405464c4eb59d6a326251aced1146936ae6d58c989a6b2aac69a4f1595563c5251eca3d1931406680c8d0a994b34bc6524f899f363e225ddcf9b1991381e7038c989e333c6464c4e119c22326263ccd551bcd35466978d509dab3b546854d499a92342a6a7cd4f19313a5670d8c98995332a46f34c5198a2342a7c7d0671f1d33de8338cf69e7b3b4479e4e239c463262716ce2d1931387e70f8c9899ff2aac67f4d079f36341a781cf9b1e053c067cd8f009deb34bc77a4ef39a5e3bca6e3caab1b8d3bc67cd8ef09ddf3e6c7774dbf99aa36fa776cd2f1dd93bae6978eea9a0333546804cb59c4e32d268ad0671a2934ae83381089b13419c1654d95a01636526c7ce271b1d363666a8d8c9b1733546c54b5796ae36226c3cb571b0d36165ab8d849b072d5c6c14d7b955635ea71fced107b535e65ab8d789bfb14dc6fe8fbe9b5f33746d74a079da2281c5008e3e9d6f1aac0038eb71d1a34ac52f8e949bbf32644e78e07162a2c647ac4ac1958239226fcc26f1c0530e658a8b19187129366018c7b14992fbe3b78bee9a4f04cc7d48d271bf1366e64c8b5b162a1a843c28d9a949b1304526499d9c4e3b4458e89af133a2d8c4c68a17092240e43748ddf17b6226c63c8ec9177532467138b33166232d281ed03d1931379e6f38d0b9a1632448228f549a672e0c6054f559a163d545d28fe6988334cc6204f559922342c7aa8a8f1a5e27d45908ba51de92a3e6978d0b13ea2e947754b219932)) (q (ReplayFast.packedGroup 6 0x310261ecc3d15e929265248ca695eb2bd476e8f7b023a3d5a76ecedd17ce32444e68c731dba3e1c7264c9199223fba805c0e72015324605a8f5695db2ee45e1858d1c7d3d5e7ab8aed18aa0eec69e8c91186a3b747268faf19c62f9c6d88ba11fde33043b78c1b19da34ec68988e3202219045628cf7168a2d4c5e88d97201e34a45238b4f1ab23d9c57e884b1e4a1dcc6114c1b98363b745f38db115da31541dd8ba11fde33043b78e4d1f5e3d5c69e8ce31d922d3c61d8c371e0a25746a282cf179235245e8900f084a26a43b98d2903da291c7434c1ba022306a67bcb151a5633dc03b8c72a02333046d885a91dba2f9c5768c5507762e847f782250ede393458a8faf1eae34f4671901118522bb462a83bb1eae338c8088db11dba2f9c5d08bef1fdd30a66a488e31b361a84129842517a2381c7be900f135a0d846188c0318e60b7c0098ba51bae30a468a8bb915d62e8c7418b1119320a740538bb1186605b461d8e1b07fe3a62660cedd1c9a26bc1b989c894272c647034faf95da31541dd8edd17ce36c47d78ba11fdd2bd676e8be71fde393457a8f8314ca284c6604faf9dba39347d7900316fe36c45768c5507763d5c69e8edd1ece39347d79003085e32447bd89cf00ee2a6459389e5158626dc2128d271ac6344c16f8ced1862268c60d4faf885e3d5c5768c55077634f47b389cd18e636c43b78edd1c9a2c542c38ce31f5e1a940d78e91189e2e8c6178f8f17a12d7e50b8b5f0c6238b2805ca1d00fa310444f900aa0732f042ad90389f1f16cc217900f084a375a4d1c9a31dad3ebe52b8fca99b32e847f74aed9dba2f9c6d88aed19b23ebc76a8f8f18a21304726903f1fde1dbc62e8e95004a3b5c6458edd17ce3fbc7ab8d3d07762e945bf8c732006295c53e8a791ac22ee41e18ca9053a2bbc63c80eb1b293a566d88aed19b23ebc76a8f8f18a23b745f38e4d207e3fbc62e876f162a13044d78f571a7a0eec62d8373142e2e945bf899d18e6400c63c89c314ae29f453c8ced1ac22ee41e18e3f195218c414e80a71d2a2f24118817313c22cfc75d8a629d2b3b5c1b08c8b0d5633947488ba3185e3a5447a87b30eda04147a58c3719462e2c5cd8dbb1b1136562488d9495df2bbc46a8a6298bb13042d4905a95072d6c5144f8f9dba36ac7264faf95da3d5c66c8d3d18b63b747268b151f5e2bb46d88f8f1506299457a4faf98a2238c7d78ced18ba31946d8876f044a36ac4718b150b520eec4e68c7301ce33dc68a8b3d17461fbc8028d430d5a0d8453e8e83176224141ff90191c92360c5d78bde98cb400c4d686a11c0d2a0e8018edd17ce36c45768f8f153e3fba62ec6a118b940fe7c3903f18e5336666c8ed5150633646d88edd17ce3b546328fef15da39ec26085a92006295c82d842f1f952a0e76e8b7f1c9931964d78c6511262a0a73dcedd1a163932541cf1518e537e66fc8dd499b3336453290031b622bb462d8edd17ce39346488ced15063e3c54f8fee9507299480180771b622c641f685a91dba2f9c62888e3153e34ac68a8fef167a2d145a98ba3044a29646058c3717a20d846018a83002639ec3358d6099b32bb46d88c5b1dba33647268c9115ea33b4112876f1bca30dc6998c03002630227c7c2250b52416c83f4c919dba393464889c319b13ebe76e8e4d16962c5467b8faf1f1d383604e8fce95db2bb45329003163226b47068c510d42381a706ce0d1b622bb45329003135a316c6e28edd1de212ac7268e7d15da38345329003163226b4703875d174a384273eca81035e313c73e8edd1c9a273c4fa8faf16963bd47a48fa9196139f66768c1b1cfa2722778caed14ca400c76e8be7153e3fba73eca590b0e2ebc0098c7b132230043528e7d13e62d3c7789015179227c46b2884902162ed2706ced515da29948018edd16fe3932648cedd1c9a29948018b19135a273c5a58faf13ea28ac6a88c4095db336476e8e4d15da2bf44e18a0295db316c57a8edd1c9a33644e18ced1d9230dc5768bc919222d3c6568ba7162a33dc7068db10ede2f04255907f1db2004c63d8d05052a379a706ced5135e0dcc4e44c919a8a3142576c9c319da306c5a78f0494db36147d38e291ece3ad675a8ffa998b36145c38fa71c523d9c7db8eb597da1ab47e8cc3105be3cba6c2cd851a8a318c653858118b63f445998b311d6a1a846628d851a8a318c7e88eb5167a2bb45364cc59a2633145628f67084a2cf47148d9719b6375450f85531a9a2f0c2f98c9118e1331665d87851e3227b47034eb597822cc459e8ca70b023ad46898ac50bfa331465d4fd19fa22e2465d85fd1a8a3f445c48cbb1a6238345ad87851b36288c5374fd19fa22b345368ac515da2f046624fd19ece1a846c28d4518c6329c2c08c5b1c52344c2128ac51fa21a845ad87851b363c6450a85fd14dd3f4665d8d9719b6375450f855310962e5c6a68c57178617cc6cf8c7117822d8c58e8cb4998b365c7b38e29084a336c6ea8a1f10962e5c62b8cc494db2b346cb8a17135e3d9c3508e29140e10947de8dd519b6154c50f8d4d17860fcc71f4aed959a36146a28c63194e160462d8ac51b2e3d9c714842519b6375450f85531a9a17cc81cd03918e129be6a28d3119aa31047af8d3c99ff33fc5378a6d15d933fe7bf8a6914ce2bb26e1d02b1df931fe51c8a37170e) (ReplayFast.packedGroup 6 0x26744d78373140e31c44f28b9d158637542a98e3b1e3a29545e18aed17b638fc5758893107237425aaccbb16aa27d45188e1f020a3462616ceb5199232ea7b5cf671d6a32ec6b18bc90e162a0c6a44eb59ece30f475a8d971556304c6b184251ed630b461e8f6b194e311475a8c131ac62dd46768a031a7640e47f54c2d9a923b546898ced1aa6308c5c287730ce230b45e0855b1c1631c2616cc2d1abe19943558ebd1d6d2dd650b9009140e32e46714f6b9ac6160462d8d3b1a2640e47f54eb59ac63ad42c08c5b1a76344c81c8fea9d6b2bd461e8aab1b2e3d9c75a8b89194e318c5dd8b03184a19c47b58a6d13162dd46a58b0494db2e243b98f6b17d72fac6d04cb9938e3d247578f589c172d8c6cb8aab178628043cb89e515862e5c7054feb9ac63fac69d4c2d95563d9c50f842515862e5c6ea8c2d1b3d3fae6908aab1ece10947f58f67084a32e46908aab15862e5c6ea884b18ae367c6af8b3d17122bd45818c3514da27d46318e0d1ddd3fae50f853719f21aac0038c2b1d7a32cc7498dd7206e3fac70c8931085e366265ccd2115563d9c5c58eb31f6e2b0c6458a1f0d5632e2536ca6d1389293e6098c3c99a7293c6694aab955632ec714900f138a2d345e989f5174a3bd26c7c8191b1d2e861678d06a01f2bd48078c4519ba36bc7148d6317423fbc50e8c6313be403c7d38daf0ede3b5c6188c0305be004c6048d631ece2a445dc842f1a9226bc50b8a34943b2d441678f04a01f30f457a8e2917a6358c6098ce3201e32ec50e8a7116c227146768d3b1a2626dc099829514d630f457a8d631c52304c5e98ce3201e28745388b6119da34ec6898295026626dc4e28cbb15b22b5c5f08cd716b2154c0f68e3b18023d9c50a8ed11c5a318c5e18895192e3a1c41c8bb494d729ac5698ad51ece268416f8c2b1862298c5bc8fb718c62d441678f0496c332ec5a689f5174a3bd2538cce3201e38a45e98a71188a329c4e2858117b2316c5658be118e21e5c50a8b6094e32bd45e98e2919c6403c50e8a71197634f46b1900d18b634ec63889b716ba32ec40c8f0117b12d764e28b5d16a237e46318fc718620b7c7d48f6696bb2bd440c8b5d026626dc6df8c3b059e268463182df112a30c46b78c271fd640dc579864f1efe21e458b8d2aa01b30f46098ced169a27d45d28ef494e330f465d8c131daa344c6388ced10322f64780cbe10f2e2d8a50ecc3d19c6403c65d8d3d1c52304c50e8c411e022f544e28ced188a32ec7b3900b1af53c06671900f1976287469e8c411c522bd45ea8f01138a318a6bdcedf15e6393c6bd8a711fdd402e69e900b16fe2edc6bd900c9e032d444f982cf1e0137460f68bfd05be37446e7823f012a2a1c81b8f7e9ac7358c1f98f9d16be34f46208a7313762b346c289c513ea03ec5d28ef296bf29cc5af8d6294e73e7467189bb159a36147a489c49f3b358c4d78507142e3e72566cd63159a2e2c7b388a3031e26ec6538581155629cc6b18acd1ece228c6188ffa94e70b7c53986ad1d0a2c0450f89211d663ef46eb8bb91e7929ce4518ffa93772bd44dd8d631b5635145398c631d1e358c7598a1719693a3e57a8ac5137635146318d631b5629cc759cfa71ece2aac75949bb9ac62bc465d4af39dbe2bcc7278e4d1376417463a4a6d9aa62c1a6b1cf67084a358c65d8a6d1b2e2aac7478ca70b02316c6898ac51baa0b7c2a9884b1d1a315c7f28d4d178617cc6c14fe5938a3d9c50f89f11aa62c1a4f8c67119962e143328b7516093a3e6b18e8f1975358e5ad87851ac627c43508f189ac73d9c6b182531b0a3f944e2845d138a2d344fa8ba51de93f9657a8fe518c5358e57a8d6317662bd46b18d85198a318c22e89c497672ecc6c289c513ea2d345d28ef497673f946314cc58f0a27cc5a88f009ac71e145ad8d6318063f1c6628df9176611747544bb38bfa36fa754cc3d1ece22546b18c03184e3f1c6628df91d521e145ad84251766304c5018ced186a31546898c230bfa36fc6c68bd3179e1c6c6ea8eb115ce154c5d88a470c3238ec6008b571b0e2d9c5da8bb9175e29644244d639ece22543c28b5b084a212c6ea8d6317a62ee42fe8dbf1a022cf45e78ee306c23a1c5d88b569bf330f45a68b47186a308a606c6ad1862300c60682df1bf13a3e57a8f671a8a318c4518ffb191630c416f8e8f1bfa2f0c6c18c3d1ece228c7fd8c8b0d562e2c5368c131736345c7b388a31ff630c416f8c8b15bd345e689858119da354c6118773155636826fecadf1da93a3e57a8f671a8a318c4518ffb18620b7c6458b8b1d1e16046538dfc9b0731c42928b629bfb2bd46a28f670806318c7db8aab0d423d9c3568c8b1862303435582df143e14dc4908cf91bae2f045dc88951bfa2ec46c14cb5940e3ef25b1cb1d03562d8c65a4ab79dca2adc7734df3946e28e46f94e1194923b7a6a8cb4b11be3542527c9c1149e38441dd8ce31a7a08a47a489f5166138466f18edf188a329c2c08c5518b52cc677a8ef316662cc407d8c41017238444f68e2c949f293c6f18edf188a329c2c08d1316fe345a527cde3149e2714653858118b631541dd8f7b1382338c4e68f771e72345c5a98b1300ee01f46954f3999762e245458f391856389a7bdccc51a75293e6228ede953b2e1c44a8be8949329246224a5194a2293c54e4edd913e))) (q (q (ReplayFast.packedGroup 6 0x2f247818f5b18aa3b4c5e48c5b0b02371c0058c8b1dfa271a6e3caf520d2329c6314f0398aa316c2c08eab1ba6322c77e4f7f8ee601746e04ed39da63dfc7ad8b429eff3f347694b4395ea31545d48c5b0b0204746f98bfb18922d0a7e6cc5518b616047e68ca718893f364f98fcd1efe269c7818ba50e06371a7e6c9f31f9a27b47ed8c989f9b27a46ef4ed398aa2bd462d85811da62bd462a8c5b0b023f3463f8ca718c53f3663e8f5b18aa2eb462d8581138e3f345c3815f1dd2002c69d8c8b15ca28bc77e4fcd9dee329c6224ed39da631fc6538c629da7315476a8ed31eb63f3265dc00b1d5641a65c390689da7315457a8c5b0b02329c6314fcd98aa16a45c38c5b0b023f347558c4719163fbc5f489f718a22e9476949c798aa2bd462d8581194e318a7e6cc550b522e1c62d858102be3ba40058c8b194e2fa46228c511dbe36ac7e68af89def31546168c5b0b02311c77b8f749a77002c34e8c8b1b85315662a8c2d8776358e57a8d63185a34ec2c08ca7138e32ec7d38cc918c530b66168c7d15ea3e9c6598c63194e160462d8d311dbe3d9c55589b7185a04cc56289c719763ea416f855310962fdc71d8c0118f6273c6f189cd14b635747e58da5175e0a546388b1d1c0e269c7f78f371c9e2d4c6a74de39ece30b47d48c2b1d563e9c6598d311bc62bcc57a8fa71966318c653858118b630b45628133136e2aac7b38fa90aa638ec600884b18f629646d2829518e2271c65d8b5305562c5c5d28d2a9bc73e9c6598d311dbe378c4cf8cff1f0e2bca4e7cf67185a3ea44258c7b05be2fdc2a98fa7196634c455589b70266273c7e18b9f1e6e34144d68b19175e381a5cfcfc3150234147f78baf134e377a6d2cb9f1b4932ce4e38cbb059e2d447824aab95ea3d9c5e089b7138e2aac65d8fa7185a3ea421282df03da32cc7388ce3138e32ec5ad8f6716a20b3c4f98ba11b7e363466a8ba712ca2f3c6208e871a7a0b346d74ce398c6338c4db8c2d1b5e349c66e4ce399c634f476e8b4d168e365a76ecedd194e160462d8c55178239c44e38cbb16b62aac6df8d8b141638b44e38aab19762f544898d969c5b31047168797017231c42cb8cb915ce271438d8b069b2f2714583cc49160d3b764e38cbb12ca3b72738c9c719762d6c5558fa7188a34c45a882cf1ce236fc583845d189227124e3caab187a271c6cb8f671ac6304c6768d3b140630b4690855b18e22d8c5e18a010f2e27945618d4d0aa63ea2690cc3d1ece358c4e38c131b2e33b469d8d21186a30b47d4884b18ae2e146894b6397822d8a6cbcaf5185a2b145558b891b2e336c7d38d631fda34ec2c08f67143e2e5c5368b029fdb2aac7f685531c4e30b27f6cfed185a34847b38aab14da2e2454a8fa30ab62fac50f8c8f16da391c5468ac318fa300471d865b184a04cc7d4842519c20b7c0f68c2b1fea315c5fb8e9317fa39fc545845b1b42356c55e8d9d1b962abc6044b9f90722e7a7f6caab1f4630b456281331fda0b7c6598c2b172e38646ff4fa3985a34845558b891a263d9c3558c2b1f51309661e8c25138e30b46098d631f4634ec6768b891ece2b146cb87ab14ea2fd450f4fa39a4230946168f6715562b147d14b8595ea3e9c5c28b02984b2bd461e88b7092e271c6098d631a7633b45c48fa70b02329c6318c2d177630946cb8ac50f56343a7d1cfa31e222ae46158dd4938f271c7d38d31169227e47e7809d1f11271e6cb8c2d1556358c4e38eb11e921ac46718b411662324c4258f5f18ae2c543b78d290b0e34ac4df8c511782315467c8ae708de3d9a598ceb11e9233746714eb1938e2d045d289f51de92d0657a8d9715563e9c6168d6316922d046318b07194e160469d83231c4e3d9c4258425059a1dcc75849c79b5e338c7a48d3d13ea271c5db8229166132964e18eb519493e9e6b18fa7201a34ec5918c2718620b7c5bb4b239ac6403469d8fa7164635bc61882df16ed2c8e5918eaf138a311476f8de3133e358c8068d3b1f4e33fc7c38f6b1ac6403469d8c3105be2dda7c3cf87153e2eda757cd63201a34ec7d38d531d5e31145838fc718620b7c5bb4a779706091c53b8a5108b6297c7204eaf9ac6403469d8eaf18620b7c5bb4eaf9ac6403469d8fa71ed635bc7578daf1e92338a5bbcc2d15562dda806cc3d164630b4609858119da354c6118b83201a32ec5628eb2a01b30f45918c1319da11748064c278c9e309c44a8f6699bb36bc66e8cd89bb33f0c34e8dd894a735745298a611c852c8e7b38fa716452fae5c48e190a6e2faa50bc4fd10723a1a689cf6719f2367c29b8b97143d3dae6b78af29d6b237c5db4b2395562fb45c38a1f1d0a3eda616cc2d16463d9c75a8cbb1556358c7b58c45194e160469d8d13142e26bc51e8a0713ca338c7428b549ed730b47b58f671d6a32ec6b18d49187a30b47b58f671d6a32ec5558c13142e2dd451e8a07201627945798d7b1d0a3bf46764d499a923b545658a0514023d7c6d78cdd1b1e36e41668d6f18e23fbc6188ca0959730f46898c2d1ed63d9c75a8cbb1556304c6718acb143e27945f6896516c233b25aacb55153a2712565cc3d1a26358c6a48c2d1ed63d9c2128eb51556304c5658ac317b2375467682df18622a72616caf5185a3dac7b384251d6a32ec5558d6318c634c4653858118b634ec6898a17147a) (ReplayFast.packedGroup 6 0xc6c1d18dc115ae2f7407d8ba51de52d2e62d8581194e318a745cd9f1d162d2c7bc8e4b0d592d2e5018bd318b616046538c451c222d2c6aa4e4b8dda1d8c72549a598b616046538c629efb2f4c62d8d9f0b02280c7be8821194e384462289a49efb2f4c6cf8c5b14063ecc51c8a370b023df43568e431efa0d8466886ad1716308c18d83a31efe282472449a5934a35566aa8fee9aa3367c62d8d51149e33b454d8c5b0b02329c6228abf1e052a6e62d8d9f1aa2293c6768fb715362b940e28c5b0b022e646118ba51fcd2a6e54d8d511f6e28bc62d8581194e311476a8d9f149e33b475a8fe718463f1c6078c92957f270c5bf8bb69d6b3c0c4e18eb495373edc54d8ae5145e316c2c08a9b194e367c6a88fb7157e334c62d8581194e31146758d9f149e33b47e989fd1daa30f47e386ad18623f0c16f8a21158a375413790011ca12a6e6a88a9b1f6d3f4e6698c5b0b023fbc6238ff11fa52a6e6cf8a9b19a6316c5278ced0b02329c6228cff112626aa54dcd9f038a334c62d8581194e2e646228c3c957f334c62d8a4f19da311467f8c3d157e31447e386ad18623f0c16f8a21153632a42e880591bad26ae4d58f95207a2eda55fccff048a26ac7ca903d176d2e6676a8b8b16de3f1c3568361191633443558b991c921dcc4f88abe97333f0c5cc8ac71996294c5c78e4a987b316c5278ced0b0233fc6118c3d20a22eda6a8cc5b1b3e37142c08d511772367c7558edf1e6208943b78bc91a513cc676a89af18b637145018e1113ea3cc408290089dbf316c2c08ca718c535465728ca718c632c45018e111aa22fbc76a89f5135e3cc408290089aa32b946588d9f1406316c2c08ca7188a354476f8feea01340246738fce9d573aac5e48a0f1d22316c2c08ca7188a384450189a51fde30e46268f84957f2afc7254e91898228dc51c8f7d0d5a390c1f683611412392453f8e909d57316c2c08ca718c53a2e7088d9f140635445a58fee97732ee462d85811d16367c7554e8b994e3a2c6314bb998b6367c6e28581177228e451b8c5b1b3e37147ba8f790d5a322c72186ab15023b544d78f6f145231e45998b3f1a12342c82c8ced13ea3cc40828ba51dd52ee66538c63140627d45dc8ae517de32c25dcced5135e28a47988b33020a2e947754d09971620846844a8194123de4601801319161aac1b086ad044a16a43b78a8114b231446b08a7f0d422ee47418bb1205639246bc8abd178233e27bacc5b0b02329c6314e8b9b3e280c62d8581194e31145728d511fde32c476fca030b523b7c62d85811a6e26947458af91eea2fa461e83ed06c20e8c8224d5193ea316c2c08ca7188a3b7c61c8e4f1f0a35444d68a2b1e953aae62d85811d56374c7088a0318b6160452485a917160fb45048be90d5a0d8472490450746354c6114a4998a226943508fef149230e4626c9ad1c0d374e62d8581194e318a755ceab188e374c7ec8c4d19163fbc5c585a917d226925a5c9af207a2be45a5858b1ea5269669b89a7134a2be26cfcc5b0b02367c6538f4f1e9a401c4e08a4920ba41a46318dc716863f32834ccbb20d2322c6e1869c9b3f3d6c6cf8ed318aa28345078ba918b616045a78b81160531567698d9f18aa3c0a4cfc9af133d2d3e62d85811bb23c0c5a789e317522eec6568ba7162a27244f589ad1c462bec5928f9b1cf20d4c624499f86e6272262acb4f1e09384662a8e10949331545248f8499ff267c67f49a598aa269261ecc3d18aa2f12685cc551a152c0e5818af49f3731547cd8f729ac7358c6a14c4d987a31546264cdf98aa337a501cc55140630f27fccc2d1ff139e673c8c3c995f32bc57a4c79985a31e276acc551da9316e62a8c5a98c7318c57a4f4f98aa3d3a654cc2d1951314662a8c509847308c61e4fb798aa2bd462d8581194e318a6cfcaf518aa316c2c08d9f1f6e367c7698f5b18aa2e245e48c5b0b0237646e98a091e5e3aec5c48a9514b22aa470c8fbf1dd13aee75d8b891faa193c5cd8ee50d5a322c0058e1914ba3d547254f2f98aa283c5c48c5b0b0237646238fef1f063c0a7dbcca718c63d6c5c38ae5179232c47db8bed0d5a30c416f8f2e9d7731546858f029b3f3d6c57a8c551da6316c2c08d9f18aa316c2c08b891bb2374c75d882118a22e9478188e3162a1a846958e071666383a75dcc2d18aa28245c48ebb18aa2e2454a8dab185a28245c48dd9175a2e6c63c8f6f1dee2e24602864f08b628647724dab98a236ac52c8aa91c323efc7744dab98aa316c2c08fd91b562e246ec8bad1ded3aee76a8f6f18f22e6c6858f029b3f2b946538c63145e2e1c5728cb117da3edc3568c3105be3cba5cdcb9b0ab6367c3558c8b1ff63aea579cebb00153c0e62a8c5b0b023c0c5794fbf96de0e0c2708e451f7d2aa60058aa919163fec75d4dab9b56276c57c4e458d5a300c7228ac91c052aa65638aa89def315462d85811dee3c0e6538c449da73b4c7818dc79b8e33ec08e8dc699f731547558cfb18b616046a289e918a241fc76a89af1392329c6228f749b8f371c6f98bfb18aa30f462d85811eb62f326e3cc551b8e26bc62d8581194e31144f48dde9b8f315461e8c5b0b023d6c6e38c551752316c2c089c71702282c6f849c798aa057c774800b138e31546158ed5179231a24e3c61b18a1371e6f98bfb179b31245e64f039da6)) (q (ReplayFast.packedGroup 5 0x2d2c5b780b518b616047248c5117fa2fb46cd8c5b0b023f645258e4f1fde269c5d28d349b37366c6538c4497fb2d2c5b78e4918a202d47938c5b0b0231ac5fe8c5b0b023f645258e4f1fde269c5d28d3497fb366c6538c449cff299473f8bfd047e13f47028a1720be19e456e4b1598b6160458a807d01ce30bc6248b0f193131262818c4918452fb67ad8bec9b3727346cd8f5898d72b946584e499c923b542608c6a96df316c2c08ca718c52e365338b4b171a2e1c5b782471e1e29e453d8df71bea2ac46fd4f3f96963574356890d0b5a38f479f80b516cd39265a58db30d5a3b5472485e714fa2f7a532ca65169527364e68b4a94cf299c5a54b8d971a2d2a534ca6916972d2c7038b51059e3c12635c52b112a31ac7d44e079696381c22e8b4d1c0d3e96010816f1f492fbe1128bef18223b8c6044b4d93ea2d2c5a68ba51de9381e7db8a031c0e32ec5a58af118a22f5c54e90530d59381e76a8e0714723f4c5e98b4b16b636e478184ab0c9e316c2c08b87023a311c52c8b4b16b628245a9807d1b7e362c5e48bcf1dca1ab41b08c0319a2004c7a88d6114ee22541548c231d0e1c6c23f8d629b7331443c285fd1b7e2d4c7814fd394723f4c5a58db91e052f5e5eb8cb0997732ec7818b4b15e231446248b7f1696316c2c08ca7184631145db8503162a30ba65dcb4b19762a0c6458bc91df928e65a58b5b147231443c28d9b0d423c644f68e1114262be2703ce0716962d6c5048dd91e062d4c54a8c5107be1e146df8cd512ca3e945f68cb09bb32e1c7038dd91e9e3bdc76a4fa59f4a333a54aced5170e2dbc32784ab152a2a7471e8af318b1381e5a58b5b1976322c77e8db3179231443508d9b1e3227b47038b191c222be254aca59152a1ab46458c311806002c0098ee91f76358470088991f913b8e724899097db2e1c1298bed1dc63f447a34ee3912a3b8a7a3cb870d5a1a747a34c499892091c6b8800a947328e451b8db30d5a0d8472183ed14fe41145048ce49697316c7088b4b149e367c6e289ad1696293c8338d2f13e6351c68d49ad95f226b477686b113c53bb64fc8b491dda02747c449e393f22d244f18eeb013a04146838a0b1c3d293e6cf8a029697316c6cf8b4b149e33b46a88bd318b616046538c45194a3c0a5a5cd5116962694745876f0b5208946cf8a03147228dc5e98c5b0b023ecc6118b831a661ab41b08e4319a20c6c1d18dc11d062af45048e48969735445e98d9f18b6160476a8b4b1efa08943b78a031f66308c6998c03002630227becf7d15ca28bc7be8c5b0b022f4c6cf8a031f66308c5c189f519d616a451c8a37183a1ab41b08e4319a2) (q (ReplayFast.packedGroup 4 0x302c3568ba514fa39447f38ef32056308c5e98c0d19162b027accf591a16416c2178d60967b280c59e8b8b15ca275a668cc7d1696273462d8581194e311411285a90ede295c6688a0313ea316c2c08ca7104e354c1518fcf1b92308c7288caf17a6322c6584cd19eb2342c82d842f1ac1322e64586ab06c233440e28e8513e23a227cfcc5b1f3e2eda572cfa515c93f6662d85811fb2329c6224fd9939a280c62d85811fb234dc7278f5920aa3fba69bca03139a34dc5474a0394062dbc4f489cd18b616047ec8ca7188a267c7278e571eb127a605a8b4a96df2dbc4f48fb714ca3b5462d858116de3fe465b8f929f6f02d45a54b6f96de3edc8118b4b170e35743568a67153a2d9c55b4a6794ce29a45a58b871aba1ab475690371f723cfc5c68e3d1dce2d9e5a58d5d121a02d45b350239696337c8114b6f940627345b78e4918fa314462d8581194d31466228c51169631f46d986ad1c7629541b084c1135e16a405a8c5b0b023f64793817319d239fc6548bed1e6e14d478a8fef162a393a79bc9cd1e6e2ffc7f74f27969636cc35684c1135e02d47938b8718b616047ec8c6b1f062b0464a8ca90a6a2c5478a8ace9f072d2c4e680b51e6e3fbc7ac83731f0531466288d0b17fa27dc4ea8f5897fb2d2c05a8c5b0b023f647278fee9c93) (ReplayFast.packedGroup 2 0x27e45a48a6514063c0c62d8581194e31145d290211dd631d404e906f1c9927e678189f914052d267818b4914053c0e7818fd918b61604631876f18fa2fbc76a4c63994e318a781ca031e06270c4e68f9e98fb31f45a589cd19a2316c2c08ca7188a08942d4876f14ae3d645a58a0313ea316c2c08827167a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6040000000000040180060100000000040462000000040400800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6040000000000040180060100000000040462000000040400800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j19.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [5,8,34,47,58,66,97,101,102,106,114,152,161,162,175,176,186,234,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b29,b33,b48,b50,b51,b53,b57,b76,b80,b81,b87,b88,b93,b117,b120,b121]) rfl
