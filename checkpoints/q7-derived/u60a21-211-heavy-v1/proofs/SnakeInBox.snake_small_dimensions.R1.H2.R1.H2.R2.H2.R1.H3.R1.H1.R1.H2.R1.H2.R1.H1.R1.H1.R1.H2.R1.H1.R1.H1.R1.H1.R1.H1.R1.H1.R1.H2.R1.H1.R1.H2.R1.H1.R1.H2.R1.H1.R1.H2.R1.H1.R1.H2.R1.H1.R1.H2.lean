import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 39058595863)) (leaf 5014110)) (.fork (leaf 67626206978075) (leaf 4473223))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4473303)) (leaf 53332689952847)) (.fork (leaf 4325697) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 123709085556937)) (leaf 61026049810447)) (.fork (leaf 140203907735727) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 54499815)) (leaf 4301323)) (.fork (leaf 4358501) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 56154801)) (leaf 1247920940039705215139034103928)) (.fork (leaf 469013799703) (leaf 4473289))) (.fork (.fork (.fork (leaf 4374829) (leaf 47380054034)) (leaf 1143928535577245169356555534414)) (.fork (leaf 140204578824383) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 457335431929)) (leaf 629)) (.fork (leaf 68727060930605) (leaf 58384765))) (.fork (.fork (leaf 4506083) (leaf 70927023808625)) (.fork (leaf 437603017411) (leaf 132506252353741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 124807791796355)) (leaf 53778831)) (.fork (leaf 1252872095844639916863203786938) (leaf 4522493))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 53762445)) (leaf 4555235)) (.fork (leaf 1228113899115946189564484649072) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 62126769446957)) (leaf 4407743)) (.fork (leaf 70926889607261) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 473711993635)) (leaf 141304224751809)) (.fork (leaf 871577492225609516479488393248) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 55630449)) (leaf 57088803)) (.fork (leaf 96214716899367) (leaf 53401953))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 110512261243017)) (leaf 4456945)) (.fork (leaf 88521223397517) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 1049843277800703140339202981928)) (leaf 931005867666333555936184696888)) (.fork (leaf 4473319) (leaf 4505999))) (.fork (.fork (leaf 35738356211743) (leaf 132507191861423)) (.fork (leaf 4210967) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 55531042054213)) (leaf 141304358985975)) (.fork (leaf 56548065) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 455724622579) (leaf 443777786579)) (leaf 42336097181701)) (.fork (leaf 52212482138) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 42334217674757)) (leaf 1138976170883411369896697167948)) (.fork (leaf 4243795) (leaf 88520954929289))) (.fork (.fork (.fork (leaf 4571523) (leaf 85218258296859)) (leaf 767577834835439091427274276886)) (.fork (leaf 37934560485379) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4489645)) (leaf 53332690001951)) (.fork (leaf 70927023349823) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 130304812884013)) (leaf 69827243728959)) (.fork (leaf 4211023) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4563499)) (leaf 4473241)) (.fork (leaf 58022805) (leaf 4276531))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 136905641074869)) (.fork (leaf 86322065793051) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 911196409186092210183895384112)) (leaf 4587977)) (.fork (leaf 42334217707533) (leaf 4424141))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4465183)) (leaf 53332287332425)) (.fork (leaf 105015642808479) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 53331750395921)) (leaf 96210556149799)) (.fork (leaf 911196409186092210184164016208) (leaf 4243813))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4407779)) (leaf 5218911)) (.fork (leaf 61026049810471) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 119311307448473)) (leaf 443509318355)) (.fork (leaf 4587981) (leaf 4571545))) (.fork (.fork (.fork (leaf 4587983) (leaf 119311441666201)) (leaf 139104127393965)) (.fork (leaf 4424105) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4440501)) (leaf 70927023743073)) (.fork (leaf 99509359501333) (leaf 51272843340))) (.fork (.fork (leaf 135805190037703) (leaf 4325717)) (.fork (leaf 35736342732817) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4506059)) (leaf 53331750395977)) (.fork (leaf 1129066605497276867736515969096) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 106115557138605)) (leaf 131407143362735)) (.fork (leaf 4588027) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4358445)) (leaf 62129454227497)) (.fork (leaf 64328477483107) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4407775) (leaf 7129)) (leaf 4268551)) (.fork (leaf 593) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 1143928535577249675704961974350)) (leaf 70926889607285)) (.fork (leaf 812149115309177476872504115208) (leaf 4358465))) (.fork (.fork (.fork (leaf 51809779796) (leaf 132506252353737)) (leaf 473980461859)) (.fork (leaf 136901614297269) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 85221748859011)) (leaf 822024830477183337389646970892)) (.fork (leaf 443643552467) (leaf 4391245))) (.fork (.fork (leaf 4325685) (leaf 53332555735073)) (.fork (leaf 80823433846787) (leaf 96211495690287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 134702859460661)) (leaf 57645927)) (.fork (leaf 1119166711812874212685653246020) (leaf 55777923))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 57629541)) (leaf 91819355463811)) (.fork (leaf 18143888236565) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 461630923525)) (leaf 114912724066449)) (.fork (leaf 1079557465668652625655670014100) (leaf 4587979))) (.fork (.fork (.fork (leaf 58384741) (leaf 56924943)) (leaf 812149115899509319876720771140)) (.fork (leaf 141302345244833) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4489713)) (leaf 128106595147973)) (.fork (leaf 4522423) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 1228113899115955198962762645616)) (leaf 136903762026697)) (.fork (leaf 46734143692805) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 68727732084829)) (leaf 105015105904687)) (.fork (leaf 88521223381137) (leaf 58384657))) (.fork (.fork (leaf 4424109) (leaf 55024167)) (.fork (leaf 4522421) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 58384753)) (leaf 136905372803303)) (.fork (leaf 54663675) (leaf 66528440295513))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4268551)) (leaf 250)) (.fork (leaf 110511187435657) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 92919001325703)) (leaf 955748349207967563039883952259)) (.fork (leaf 44) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4538779) (leaf 871577492225609516479219892256)) (leaf 121510062301261)) (.fork (leaf 85214231748619) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 127007486189767)) (leaf 52822711)) (.fork (leaf 44535388905489) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 57285435) (leaf 4473285)) (leaf 1084509830362490931463398277174)) (.fork (leaf 583) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 64328745918563)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 4211071) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 136905372803241) (leaf 38655893521)) (.fork (leaf 54532587) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 66526963769429)) (leaf 46732801122309)) (.fork (leaf 53205321) (leaf 4555265))) (.fork (.fork (.fork (leaf 4260137) (leaf 120406926254107)) (leaf 56138415)) (.fork (leaf 100617059360903) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 140204578889967)) (leaf 51944013910)) (.fork (leaf 141304358969569) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4571585) (leaf 4555257)) (leaf 1242968575382764907674482425974)) (.fork (leaf 100615985488007) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 87421577420827)) (leaf 4538785)) (.fork (leaf 575) (leaf 133))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 87421711769627)) (leaf 792339655980340863884071403552)) (.fork (leaf 841863304062539150880236142612) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 4260209)) (leaf 53332287299617)) (.fork (leaf 4456905) (leaf 41743278143))) (.fork (.fork (leaf 53565813) (leaf 452771472107)) (.fork (leaf 141304358772929) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 78624276406403)) (leaf 54303183)) (.fork (leaf 107211712913411) (leaf 4227441))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 68726792429613)) (leaf 99513654485013)) (.fork (leaf 58384693) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 70926084087889)) (leaf 69827243532351)) (.fork (leaf 464852542219) (leaf 478410187567))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 931005867666333557036501762104)) (leaf 4407803)) (.fork (leaf 4506001) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 35738356146207)) (leaf 98)) (.fork (leaf 62125695672361) (leaf 56711925))) (.fork (.fork (.fork (leaf 4325757) (leaf 125909316690019)) (leaf 140204444672231)) (.fork (leaf 85214097530891) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4571575)) (leaf 110512261111943)) (.fork (leaf 4325729) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 134702591025205) (leaf 55827081)) (.fork (leaf 4342093) (leaf 95118829920301))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 4588003)) (leaf 4506061)) (.fork (leaf 134704738771141) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 69827109511223)) (leaf 452368769771)) (.fork (leaf 141303956250817) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53332287299657)) (leaf 4260161)) (.fork (leaf 50601672770) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4424185) (leaf 138003542139035)) (leaf 119311441764553)) (.fork (leaf 35738356211759) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 66524279136309)) (leaf 105015105675311)) (.fork (leaf 132506789404841) (leaf 4243789))) (.fork (.fork (.fork (leaf 4456857) (leaf 66528305913909)) (leaf 470758843163)) (.fork (leaf 4424129) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 72018481422339)) (leaf 58383297)) (.fork (leaf 128106594902153) (leaf 132506252353743))) (.fork (.fork (leaf 4588021) (leaf 57731139264581)) (.fork (leaf 55401045) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4473337)) (leaf 62129453998121)) (.fork (leaf 1104319288916514748262704726078) (leaf 4342113))) (.fork (.fork (.fork (leaf 42817151055) (leaf 140204310323383)) (leaf 4456953)) (.fork (leaf 95117218521101) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 767577834835439091427274276902)) (leaf 53332555767885)) (.fork (leaf 1049843277800734667185862017064) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 458677773053)) (leaf 110510650499207)) (.fork (leaf 4432411) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4522453)) (leaf 139103322218701)) (.fork (leaf 444985893593) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 1158785629363652716749034913876)) (leaf 135805190037671)) (.fork (leaf 473577759523) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4522395)) (leaf 673482905652376172523805573128)) (.fork (leaf 4489725) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 70926889525313) (leaf 472369652513)) (.fork (leaf 4309265) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4243717)) (leaf 1015176725534081272640691126410)) (.fork (leaf 1178595087991454503741959667804) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 4563499) (leaf 4506057)) (leaf 85218258313243)) (.fork (leaf 931005867408065628105368862776) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 58219437)) (leaf 4358525)) (.fork (leaf 4374789) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4292987) (leaf 140204577906811)) (leaf 4506063)) (.fork (leaf 69827243729007) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4243741)) (leaf 53331750412361)) (.fork (leaf 106113677861009) (leaf 4227345))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 1129071441495734758279226654792)) (leaf 463241732871)) (.fork (leaf 130) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 119307817394325) (leaf 5021876)) (leaf 55958169)) (.fork (leaf 4432411) (leaf 24740957921293))) (.fork (.fork (leaf 42682916941) (leaf 125907840344261)) (.fork (leaf 822053845287203943693542785036) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 88521223397525)) (leaf 58186665)) (.fork (leaf 130307497500845) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 46173003905)) (leaf 56892171)) (.fork (leaf 70927023825015) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 114912724066501)) (leaf 1084509830362490931464203714614)) (.fork (leaf 127008828317795) (leaf 4407751))) (.fork (.fork (.fork (leaf 53926305) (leaf 1262776220732490710621275799678)) (leaf 24740957888517)) (.fork (leaf 4342047) (leaf 4571553))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4489633)) (leaf 98416693764227)) (.fork (leaf 673482905652448238364382035976) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 836910939368709853920291733522)) (leaf 4440493)) (.fork (leaf 112711552868493) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 123708011454617)) (leaf 141304224555201)) (.fork (leaf 44535523123217) (leaf 470624609051))) (.fork (.fork (leaf 109411004637315) (leaf 85221614641283)) (.fork (leaf 69826572574767) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 40266702889)) (leaf 99509627953173)) (.fork (leaf 47834058006599) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4588033)) (leaf 4227333)) (.fork (leaf 4538777) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 445120127705)) (leaf 58384685)) (.fork (leaf 53008689) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 4571561) (leaf 4276581)) (leaf 56351433)) (.fork (leaf 1059748007188411278803332268172) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 67626072694811)) (leaf 4260193)) (.fork (leaf 647) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 141303419248833)) (leaf 1129071441495734758279361364040)) (.fork (leaf 935920755438411884356153589818) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 134705544192197)) (leaf 96214716899343)) (.fork (leaf 53332555767837) (leaf 4243757))) (.fork (.fork (leaf 4440533) (leaf 1247920940039705221737177612408)) (.fork (leaf 139103053652125) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 139105067032699)) (leaf 645)) (.fork (leaf 4276601) (leaf 475322802985))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 118211393151111)) (leaf 4325755)) (.fork (leaf 121509793800269) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 469148033815)) (leaf 120407194820635)) (.fork (leaf 95115071037453) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 48453926946) (leaf 33538661785629)) (leaf 57269049)) (.fork (leaf 458812007165) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 53286355050)) (leaf 121509793849421)) (.fork (leaf 58203051) (leaf 42414448713))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 118207768879239)) (leaf 53582199)) (.fork (leaf 4210975) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 55040553)) (leaf 445254361817)) (.fork (leaf 66527500738601) (leaf 4342033))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4538755)) (.fork (leaf 72019286728707) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 70926621089889)) (leaf 132505178546321)) (.fork (leaf 4358513) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 58384681) (leaf 29139004465157)) (leaf 871577492225609516479488393296)) (.fork (leaf 96218744217647) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 70927023808609)) (leaf 87421443301511)) (.fork (leaf 4407767) (leaf 4522489))) (.fork (.fork (.fork (leaf 49796268086) (leaf 58384767)) (leaf 476799378221)) (.fork (leaf 635) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 46574649350)) (leaf 4555181)) (.fork (leaf 4530727) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4260113)) (leaf 732911280207620468745741565960)) (.fork (leaf 4243835) (leaf 119307817394313)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 141304358904033)) (leaf 111610833232003)) (.fork (leaf 120406926319643) (leaf 53188935))) (.fork (.fork (leaf 4424177) (leaf 5021748)) (.fork (leaf 68726792233005) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 762606125262424593148619816980)) (leaf 96217938911367)) (.fork (leaf 1267728283084220674326203465856) (leaf 53002939))) (.fork (.fork (.fork (leaf 4522401) (leaf 86322064891931)) (leaf 134705544077493)) (.fork (leaf 4358441) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4325753)) (leaf 4587989)) (.fork (leaf 4440475) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 732911281978543932467369508872)) (leaf 58384669)) (.fork (leaf 55530505150469) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 45099130993)) (leaf 58384717)) (.fork (leaf 141304224751841) (leaf 4391243))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4374849)) (leaf 53331750412365)) (.fork (leaf 70927023611969) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 44535522664463)) (leaf 4210999)) (.fork (leaf 56187573) (leaf 70925010083873))) (.fork (.fork (leaf 4538769) (leaf 136904835915977)) (.fork (leaf 68727329169461) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 50064736314)) (leaf 29140078370853)) (.fork (leaf 4292909) (leaf 4235779))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4440525)) (leaf 4571537)) (.fork (leaf 4506031) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 128107668906181)) (leaf 46843117578)) (.fork (leaf 117111747322053) (leaf 39192829977))) (.fork (.fork (.fork (leaf 450892194535) (leaf 585)) (leaf 35737416605713)) (.fork (leaf 665) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 1084509830141125496230477217846)) (leaf 4309253)) (.fork (leaf 4391295) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4325659) (leaf 437468783299)) (leaf 106113677910169)) (.fork (leaf 56908557) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 58384737)) (leaf 62128917192777)) (.fork (leaf 641) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 44535523156041) (leaf 4489627)) (.fork (leaf 1119166712108040132263515553860) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 451026428647)) (leaf 127008023044231)) (.fork (leaf 4374801) (leaf 460288582399))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 53331750412305)) (leaf 55056939)) (.fork (leaf 128108608643271) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 625)) (leaf 4530727)) (.fork (leaf 1247920940039705221736103870584) (leaf 55990941))) (.fork (.fork (.fork (leaf 4440523) (leaf 136904835899561)) (leaf 1178595087991454503742496538716)) (.fork (leaf 105015105871919) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1257824460501553204927940493436)) (leaf 40669405231)) (.fork (leaf 113811198697607) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 435992208065) (leaf 141304224768237)) (leaf 118211393167559)) (.fork (leaf 1030033819615609698666218127392) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 34636696870927)) (leaf 461765157637)) (.fork (leaf 4235779) (leaf 51129237069837))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 123705863905425)) (.fork (leaf 56531679) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 57072417)) (leaf 132507192058031)) (.fork (leaf 623) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4227393) (leaf 18144022454287)) (leaf 70926889394241)) (.fork (leaf 132505178595533) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 127005338443943)) (leaf 1158785629363639204299945443412)) (.fork (leaf 57105189) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4456849)) (leaf 54335955)) (.fork (leaf 4424149) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 107212249784323)) (leaf 1143928535060736335292688089166)) (.fork (leaf 136905641205941) (leaf 56498907))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 51129505521691)) (leaf 87421577486363)) (.fork (leaf 58384761) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 69825364418639)) (leaf 85214231765019)) (.fork (leaf 136904298930329) (leaf 55417431))) (.fork (.fork (leaf 55614063) (leaf 742796666782183246296282071052)) (.fork (leaf 4309361) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 51132727140421)) (leaf 99517413531813)) (.fork (leaf 817101480593356629586108497930) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4366867)) (leaf 4571547)) (.fork (leaf 1158785629363652716749034520660) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4292989)) (leaf 4407783)) (.fork (leaf 48051224604) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 11545744547843)) (leaf 55433817)) (.fork (leaf 138003407855771) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 62127843434573)) (leaf 124808194449539)) (.fork (leaf 461496689413) (leaf 4374825))) (.fork (.fork (.fork (leaf 55450203) (leaf 137997098901595)) (leaf 74225826193411)) (.fork (leaf 655) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 30239724216359)) (leaf 469282267927)) (.fork (leaf 1143928535577249675705230868558) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 138003407790235) (leaf 43488321625)) (.fork (leaf 1129071441495703231432567619656) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 53332690001999)) (leaf 68725718556749)) (.fork (leaf 51407077454) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4292893) (leaf 53332555702301)) (leaf 911196409186092209084383756336)) (.fork (leaf 4260169) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 673482905652448238364382052364)) (leaf 4391289)) (.fork (leaf 53332689936415) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 122) (leaf 4489665)) (leaf 123709622067353)) (.fork (leaf 473846227747) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 123705863954585)) (leaf 56171187)) (.fork (leaf 70925010313297) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4571567)) (leaf 4227357)) (.fork (leaf 55073325) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 125908377215173)) (leaf 140204578889919)) (.fork (leaf 57613155) (leaf 95119232573485))) (.fork (.fork (leaf 96210421899303) (leaf 4276563)) (.fork (leaf 615) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 26)) (leaf 457066963705)) (.fork (leaf 732911281978543932467369525284) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 53598585) (leaf 135804250415303)) (leaf 95115071070253)) (.fork (leaf 437334549187) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 822053844696854088489839919116)) (leaf 4292939)) (.fork (leaf 140204578660475) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 657)) (leaf 4391281)) (.fork (leaf 136905372803273) (leaf 53689057392))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 66528037642341)) (leaf 35736342749201)) (.fork (leaf 100617059377319) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4407727) (leaf 135805726941411)) (leaf 53332690051153)) (.fork (leaf 101716972740661) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 46734412161093)) (leaf 985462536780692576485103419406)) (.fork (leaf 127007083520135) (leaf 463107498759))) (.fork (.fork (leaf 136901614280873) (leaf 99513654550581)) (.fork (leaf 114912858284177) (leaf 70926620958809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1163730740281207899548793618518)) (leaf 54876693)) (.fork (leaf 53330676293661) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 464584073995)) (leaf 136901614280857)) (.fork (leaf 58399683) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 96211495673871)) (leaf 131407277777123)) (.fork (leaf 35737416622125) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4391269) (leaf 4473257)) (leaf 96218610196615)) (.fork (leaf 455456154355) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 14844950634499)) (leaf 58006419)) (.fork (leaf 99509896388629) (leaf 54483429))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 56515293)) (leaf 54680061)) (.fork (leaf 140204713140347) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 88521357615247)) (leaf 653)) (.fork (leaf 4342091) (leaf 84122371432583))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 69825498701855)) (.fork (leaf 35737416605737) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 708149458509379421723259224078)) (leaf 4407759)) (.fork (leaf 703197093815532109814848192524) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4538837) (leaf 812149115899509319876720754696)) (leaf 4596271)) (.fork (leaf 130303739076653) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4440571)) (leaf 127008023060679)) (.fork (leaf 99515801968661) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 43756789853) (leaf 127005338427527)) (leaf 4309293)) (.fork (leaf 101716973494325) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 443375084243)) (leaf 4440531)) (.fork (leaf 4210971) (leaf 47245819920))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 54843921)) (leaf 4456865)) (.fork (leaf 458543538941) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 649)) (leaf 53330676293649)) (.fork (leaf 45636067449) (leaf 64328208916533))) (.fork (.fork (leaf 40132468775) (leaf 4555191)) (.fork (leaf 1228113899115955198964373258352) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 85222151577731)) (leaf 827006209981051255601953816590)) (.fork (leaf 4243837) (leaf 4506087))) (.fork (.fork (.fork (leaf 4424193) (leaf 123705863938201)) (leaf 599)) (.fork (leaf 76425118900227) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4424089)) (leaf 4276521)) (.fork (leaf 99516339658901) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 109410601984131)) (leaf 4243739)) (.fork (leaf 123710025212113) (leaf 140202699579599))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 1138976170440675999679115264076)) (leaf 70926620958785)) (.fork (leaf 457201197817) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 56367819) (leaf 4292941)) (leaf 67626341195803)) (.fork (leaf 48856629288) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4342101)) (leaf 4399639)) (.fork (leaf 4588017) (leaf 4260217))) (.fork (.fork (leaf 4424097) (leaf 48185458718)) (.fork (leaf 24740152582149) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 1049828770395719859609753681960)) (leaf 54494462076)) (.fork (leaf 792339658304644129070137147440) (leaf 681))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 58039191)) (leaf 1049843277800734667185996464168)) (.fork (leaf 631) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 1178586625400023222798062420060)) (leaf 4456961)) (.fork (leaf 58384725) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 106115288703129)) (leaf 435857973953)) (.fork (leaf 70926889525345) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 69827243663455)) (leaf 965653078595662189055595044870)) (.fork (leaf 4489679) (leaf 4440517))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 70927023824991)) (leaf 455590388467)) (.fork (leaf 99517816021045) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 56875785)) (leaf 140200686117039)) (.fork (leaf 96214716899371) (leaf 62129856700463))) (.fork (.fork (leaf 57729796874309) (leaf 68725718491165)) (.fork (leaf 792339658304644129070137081888) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 131403384938543)) (leaf 464718308107)) (.fork (leaf 92918464454791) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 54696447) (leaf 140203907735783)) (leaf 132506789159081)) (.fork (leaf 62127843385361) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 53332287348821)) (leaf 121510330736837)) (.fork (leaf 131403384741935) (leaf 4424081))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 841863304062557166928214392852)) (leaf 62128917192781)) (.fork (leaf 4538821) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4211019)) (leaf 136905775440087)) (.fork (leaf 57662313) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 476933612333) (leaf 132507057823917)) (leaf 125909315919971)) (.fork (leaf 4555177) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 121510330736797)) (leaf 101717107974313)) (.fork (leaf 4374813) (leaf 69825364353055))) (.fork (.fork (leaf 31339772813353) (leaf 117110136316053)) (.fork (leaf 122606352326811) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 881482221023039860632889884708)) (leaf 4301323)) (.fork (leaf 120407060602907) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 69823216607263)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4424133) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 454113813233)) (leaf 639)) (.fork (leaf 137997233119323) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 70926889590881)) (leaf 41877512257)) (.fork (leaf 51132727140365) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 57990033)) (leaf 134702322458677)) (.fork (leaf 106115691372719) (leaf 58384695))) (.fork (.fork (.fork (leaf 42145980485) (leaf 58384705)) (leaf 4473301)) (.fork (leaf 53959077) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 577)) (leaf 4342043)) (.fork (leaf 136905775308983) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 57056031) (leaf 440690401997)) (.fork (leaf 132507057627309) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 109411541508227)) (leaf 4497955)) (.fork (leaf 453979579121) (leaf 53746059))) (.fork (.fork (.fork (leaf 4243787) (leaf 99509896421429)) (leaf 96218475782191)) (.fork (leaf 53331750035473) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4538831)) (leaf 4522491)) (.fork (leaf 53330676293663) (leaf 4456897))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 55531042086981)) (leaf 673482905652448238364382052360)) (.fork (leaf 139105067245805) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 1267728283084220674327277469824)) (leaf 45501833335)) (.fork (leaf 55528894341157) (leaf 4276553))) (.fork (.fork (.fork (leaf 54352341) (leaf 99517815234611)) (leaf 44535523156043)) (.fork (leaf 4497955) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 117110136348821)) (leaf 135804116164759)) (.fork (leaf 4522497) (leaf 4227453))) (.fork (.fork (leaf 53017886822) (leaf 172)) (.fork (leaf 4571527) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4358523)) (leaf 1183547452611514839355532492894)) (.fork (leaf 130303739125805) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 4506097) (leaf 643)) (leaf 4596271)) (.fork (leaf 68727597867061) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 141304224686305)) (leaf 45631544647683)) (.fork (leaf 4522451) (leaf 442032743119))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 53975463)) (leaf 1064700371882249584611865968782)) (.fork (leaf 101716973658265) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 127008828350631)) (leaf 911196408632676376074215096368)) (.fork (leaf 141304358985951) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 633)) (leaf 1138976170883411369896696709196)) (.fork (leaf 59928820162629) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1247920940039705221737177874552)) (leaf 114912858317001)) (.fork (leaf 53823291506) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 44964896879) (leaf 114912858317003)) (.fork (leaf 940910596906454227163330347068) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 136904835670185)) (leaf 48934106603603)) (.fork (leaf 822053845287203943693542834188) (leaf 4440451))) (.fork (.fork (.fork (leaf 4489723) (leaf 4571583)) (leaf 671)) (.fork (leaf 53332287348809) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 136904835915945)) (leaf 454248047345)) (.fork (leaf 128107132035271) (leaf 4456873))) (.fork (.fork (leaf 55531042021381) (leaf 141304358985919)) (.fork (leaf 35737953558581) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4227369)) (leaf 4440573)) (.fork (leaf 1134023806189555049689116655690) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4407695)) (leaf 132505178595473)) (.fork (leaf 4555201) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 62125695688749)) (leaf 53942691)) (.fork (leaf 464449839883) (leaf 53328528777233))) (.fork (.fork (leaf 88521357598865) (leaf 139103053717709)) (.fork (leaf 139100905971885) (leaf 99517816152117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27a25dcc2a913d12cde4f48765166d2ede4f4844f166d2ed64f48829166d2ece4f481c5166d2ec64f48387166d2ebe4f486a1166d2eb64f48357166d2eae4f487ff166d2ea64f487190bdd2e9e4f4840b0bdd2e9647789e8974717dc4f44ba1854e27a25cfc67909320dd25cec6c7166d2e6e1e18b369733010459b4b9792ca2cda5cac663166d2e4e18f8b3697232cdc0178298945328a459b4b8f966e1a6c14c4b8d8c5a2cda5c5c7a5166d2e2608b8b36970f219459b4b8583ee2cda5c1c3bf166d2e064f486a5166d2dfe4f4835b166d2df64018b3696f72cdc28289e896f32cdc2ed89e896ef2cdc13d89e896eb2cdc3a189e896e727a42168b3696e32cdc05f89e896df2cdc49789e896db2cdc31d89e896d72cdc17889e896d32cdc4b789e896cf2cdc137829896cb2cdc3988298940f281c59b4b63966e0a1c4f44b6188722cda5afc0cb166d2d7649e8b3696b719e40e84b598c5213d429c870f049621040a487f310e2106c0384b578f3a0a925aac36f09a12cbe597854905bd2d463bc8b371452289459c4b5390ba19142868b4b0aca10a45a98b2f15d22d24188843705be0d8c2a4846104ee048c5a84b5385a20eac16f4b51899607ba5a5c83315d22d2a5a7c26d0e562b5c56d883a969b09040f74b4b913a07ba5a4cb2b1312293c526825d02ee1a145984b47924227ae2ae8962967716742b2842907560b7a59ac9bf138221f4251807b08b127965a18b4113ca13fc490855d0ff602cc59a8963047201ec59d84a313c22a941454b3b8c5e13fc490855d01661fec59d49e596822d0c3fd84ff016627944f58b4585162a842f34b438c5e2d060fc89c313822d0415686fd0fae0c6c11c894100f629dc2514b4188b226fc43e8a7114e6128c4a0860306361bf259fc2d1075610a259ec5e713c20a2a59dc5e7166a2aac4b184a3047201ea59cc23b00b527a647a89e8966f17f44f4c71108012cd659a89e113d20a2c5518940966b179c5508aa90516278c4a04b33882e292c3914b31882e2c2c3914b2f922e2cb645a8b2b93120cea594c3410a312c9e2758518964b05e428c4b2391721462590c5bf0a312c7e12f8518963b1c7428c4b1b8822146258cc3af0a312c5e01b8518962b254c28c4b138ca21462588c2210a312c3e28c829b03552c3628c881d03552c2e28c837b03552c262b885ee960f08342f74b05879e17ba581c0510bdd2c064bb85ee95ff217c3ab4afd8aaa1d5a57dc1f10ead2be601c875695ef256c3ab4af58cb21d5a579c3130ead2bc63e7875695df12ec3ab4aed91da1d5a575c6b50ead2ba63ab828d08892b9e3ab894508892b963ab87bb08892b8e28c81cb01ad2b8628c838b01ad2b7e28c801901ad2b7628c89a501ad2b6e3ab875d06e92b663ab844b06e92b5e3ab80dd06e92b563ab882106e92b4e48485ee95a30eb42f74acf8bde00d414c4acd8bde254414c4acb8bde0c1c14c4ac98bde1f1414c4ac78bde087c14c4ac58bde1bac14c4ac382ae035a560c3f701ad2afe03f80d6957b23ec06b4abb8c0e035a55cc6ad01ad2ade1b080d6956b203406b4ab3886a035a558c0d71272206a557c0d705fa206a556c0d7093a206a555c0d710f2206a554c0d70ae6206a553c0d7041e206a552c0d707a2206a551c0d700a6206a550c0d712f2206a54fc0d70ec20dd254ec0d7089a0dd254dc0d701be0dd254cc0d7104e0dd254bc69d0bdd2a561a685ee95271fe42f74a9186ea13f406b4a8f86ea062c06b4a8d86ea232406b4a8b86ea173406b4a8981ce0dd2543c82f06e92a162948374950707341ba4a81934e0dd253fc6a706e929f6402837494f70dd4439800094f30dd4102800094ef0dd41e4800094eb0dd4026800094e70dd4335800094e30dd4193800094df12140d54a6d821206aa535c857035529a62a881aa94cf0ed40d54a6592ae06aa531c6550355298618681aa94bf01b40d54a5d91d206aa52dc2a1035529663ad81aa94af11240d54a55835626d428c4a5383561aec28c4a5186da06aa527c1ab051e1462526c1ab12961462525c1ab0f861462524c3fd0531291e0438298948b241414c4a438c220a62520c2c1053128fe3bd8298947b066c2224a3b91b2111251cc5e5088928de1448444946b1d2c2224a33888a15dc3ab4a318356049440d4a2f835621b440d4a2d8356159c40d4a2b8356080440d4a29933a0a62513c15f0531289645082989447168c14c4a21848a0a6250fc709053128761fd8298943723fc14c4a198c1a0a6250bc2bb053128563ba829894270a6403585ee942317cc14c4a0f85320a742f74a0d8532146c2f74a0b853206c42f74a09853203442f74a0788460a62502c8d31035280e061881a940324cc40d49ff8da6206a4fec973103527ee336881a93f30ca440d49f790361c3406b49f59036021406b49f39036240c06b49f18c1e206a4f7c81b01e2035a4f6c81b0a6a035a4f5c81b0732035a4f4c81b0042035a4f3c81b1322035a4f2c81b068a035a4f1c81b0fe2035a4f0c81b09e6035a4efc81b093e00024eec81b026200024edc81b10f600024ecc299062a17ba4ebc14d05312756448829893a7163414c49d184620a624e7c6f5053127361f3829893970e4400049c9803600024e3c98b00012716000854b06e9270e00083dd06e92706000806906e926fe00088e506e9) (ReplayFast.packedGroup 6 0x5bc4884d3f97e22b4c1d4850e995f0dbc40a4b57862232d410881670586009c2e2886116ae1c9c5a98cae967f2c2c20b8b3f05bd34f61ea8d3b8e020c0263ecc7d102934e65f88ad309ae020c140850f12d234de63d800a9a6b11c460c85e69a67008c2fa897499d306046744cff830233fa64ac85d0aca32542144cb9887632e41b34d318e4e0442697c395015932565878c9514961c8c16f8c1b1a5b0eac12e82d09a572e6c4db4b4d969a073a694c47b081a16f43f68b329a4b21745748d25039d349e5fc820a9a4b0b7c4d081ef1252348e36682409a431c3c07b4d1f8502167a68ec2d30012294268dc8330a1934362f083331a193466582879a984f017c6134d0989be2b746844d1798020de268acc01136d344e4d080b89a23141c0dc4d0f897e1d7a686cad515ae2b6467a8d0108e5309e5d385e10a6e309c0224d0b96961432684cae315be178407e840705ea18c40fe8cf511460112683c5ad0efe08aa661ccc310b932ae2848caa9a0b208c3b185129a07029420b8b2b0c3932ae42c87251956013a680cc430c6132962d6846b0d26099c03880a9132a1bc43f98841115232940a4854f054610bc05a8cf498ab31542034cff85b6013a67ec54f06de02d267dc47b0e4633e63f6840c99ef139412e82d107560b7a671cc1f0b3a11841b18645086e1434188883319c61c1267ac491159e0472644c5251911321e0d18c86965f2cbc2ea4b4384aa2d0a65accb50509323e64784ca985b0b7c3cd83ab0e75309e62b829499bb33744274c9d9252268416f4c5d83e6162c62e8c9d0de615742ab82a51896309c6164cf3854a33c62ab86f298b32f445848bdd10a6316416a8cef86de153a676c7e119d7124c0014a6598161a5c53281dc99d321640274ce78756330a672c3cd01d1338e586841705be21742de86cd08f626844944ce18fe6106a66fc4d30efd337639187ed0e35336e0628cd9826a0dda54fcbff153d317662e8b4299af114c2d881f499ab0dbc3204b3188f610342de87ed1661334e5fc86d899a30dbc4804c1f983e0b7a667c73b0f353336164869e9997052403884d304ce11ac3494c95992a0b7a664c4d308d532a63498ca898bf317c5a14cc784fa24d2662c6cd0e09330e214856498b7316c46e4cc197a2214a62fcc5318be0d9a629cba718a532fe61c86be997b0e5415e4cbb859204dc02e85b2997304dc02e88ac996f24ec4bd4cb593520acc0ac8c8f991e2cbc13b4ca581521fcc652884099671a4c3934cb188420d3c1648c9b993616ca657c69307a632b62d6846a9957011463e86409953099c0384b2d87562cb40524ca791a21eaa652c5ad115211ac0a486931942099c15180709947141c3384ca192aa2cdc3294c9f8e9a1ef264ec92109fe11c44568c9b80ba208c09b87630a2610ea64cc43b026e017264bc39502b532565868417167f21745958b3f0ac9317662e8254953f2a7c56d8ae10365324e46e8c918e26033c2bd8980991f048c42e4c8d82b60e541b24c8b9822117a644c5e9190f251c10c867b080a2d0a642cc1908e21c4c4c0857b019e237407086f303e6155c2c587630a2610ec09b805d0b660b2434f89210aba270c4a089630472312c1524c83829201c4454841b190321043f94c7f8a0e06b263bca9515c62b7463b4c7d86de21a263dc493023d31e60228acf0341313654a8c4c98ef19342af8c3f034131d65d381a698e7093c638c823037a1d8c4094c6f937e21f422c89e508e21c4c4c0857b019e2374070882298db294c1ef4c6b906228341584ae797522b9c1b286af05ea24c43d8854d173e2a2c5478ad094ff145c53f829498d327345f08337140305a4500824c98cf309c4a04c658e26208c4c080e10af623740674c6394e2128a630c55d0e5e0a2a62fc25518bb26042bd80cf11ba316e0708822986730cc4dd4c5998020a8c4388ba3028531261bb8c490341315e623886898ab0e541b84c539792205a628cb8f055e1de41eb4c4f8b76205a626c64d0341312e53a8a791669312646881c2988f0dbc4dd4c458f22248a621c395080d3106468837e987f248c3c889b2987b141c2914c3b85f230e63c881ec986f07b43c88514986b1904619c36f002530c64dd8c2f86de26aa616ca7b138625025a3c9e113c6179c4a0869f168d30ae490855c98532d0427f84710339309e4b1823896870674423818d1685309620b82df1656308e16883aa9843306c3914c1f84ba0b441d584290aca217260ec47b0b7a105a60dc9890d092cae5958176965b2cb404e4c198ff62d0a5a0c0b31681305e04a890c982b185c1634c138f0211ba608c0f91085303e29f81de981b0e8c0164c0b93361a62604c34b0fed301e27d8186980b231c2e54c0384da1caa600c41d01612ffe48f862a97fb0b8c3d14bfb891e04525fcc3bd007d2fde4af865c97eb0c5c3e84bf38982053a5f8c8930b1d2fbe11986f897db0fac03b4beb81ca20b25f4c527038d2f9e1c4801497cb268c3514be386b220025f0c8cf0bb12f7e13c874093d3140c4f44bdd831e27a25edc5d113d12f6613989e897af1ce44f44bd58cf208a25e9c67907c52f464f483ff0bdd2f3e4f480910bdd2b4e56989e8979b14ec4f44bcb83b627a25e4c39f13d12f1e01489e8978b265c4f44bc38d2a27a25e0c34913d12efe3fa89e8977b13dc4f44bbb8306)) (q (ReplayFast.packedGroup 6 0x1b526dacc11008936ce5f081a09b6329544c64da5971e36926d7cadd180e225a6d6cadf18121cb262fcbf118bd360e5148d829adf2fac6b74d4597ee3512629cbeb18a52d465f88b50994330046504d51982a35425adcb6516b531b65c88c6c9abb30546ae4c6b982231aa634ca2718d136ae60883209b53052445488409b4f124c2da4da597e2016c12885789b232e8c6c84b45965615745a282c9033932ee5f687a0968f2fb42464d2599261bcc41181f30aae162c69287630472144c5a3843b19760672627cba717d608dc6274da3960a219a617cc2f102936761b787289b030e741334da18972210436d870e9a332e7c1ca87b098c72fec07e4d698c060ab44e08c631ad135063a687bd07b23502672c02719630b0c599c1671677084465accb501920d8c59d82d116661184658859c991332244114c2d86c610da649c823192630a26cdc6731ad7023c642c53916af13d46acc62919e333c41f28d589697052c6cfcd9f169636345ab4cb19b1a0c426cfcc95169533c601e86f3077633c2637cc6f0de6155c53d82a493cb067453989e498df06745398c6e99e327ac1524d2598960a926cccd9919e234926ccca790549306e0ce8a7113cb35a423889e49a4b06745388c6e9b2f28545f58a0711962e142be4ce7982a0a4a595cc4b047229ec4b189c312812d364938b4c94eb29d46b489e508e206725a6cab9169936561578a23108a0f5a5a6cb4d13d61bcc01e862909ea14e40478673154e365418882ff10ba2cac1688ce70a1a24ec4bd870f10821fcc05481f3111e235c6cb89eb03e6223c692847b183616f420b85330c6a1d7a6cbc723068618d43af4b4d93d61bcc01e862909ea14e40478673154e365418882ff10ba2cac1688ce70a1a24ec4bd870f10821fcc05483470496235c692847b1622161417a83b30c622d346cb8d991b3e07cc2c58d2508f62a846258a7b1496105c41185bd09ca238c0ce8cb1190a046c2f38d6b0bf6366c17486469b3f1c8c60d8d9f0b7a292420b4b4d93d61bcc01e862909ea14e40478673154e365418882ff10ba2cac1688ce70a1a24ec4bd870f10821fcc05483470496235c692847b15d22d343668b110b0a0bd41d9863115b22b5461689eb0de600f431484f50a72023c3398aa71b2a0c4417f885d16560b44673850d127625ec3878841068e092c46b8d250c3a11ec2068ae9169a1b34588858505ea0ecc3188bcf15b22b546cc86f119ea2a5c5fe81fb14262b1c5658ce50b7a105c52587ad1a321c8c6d08a1b0fda029440c8d80985b30b43918a4b1b3a105c3788cf50b7a2a5c5fe81fb14263392616cc1b1b3e16f420b8a41185933962728c1b10321c8c16f83ab0e7633926d0cadb15aa05245d28bdb096533963cd8a1b19c9367e2068adb15aa306c3f685bd0d82105c5c88c6d17022e6c0a48ba509653676692847b10ba2ba45a686cd154229ec525841705be208c2de83ab09ca1cec471879b0b6e067464285e70bf62f9c0154d9b8ed622c40154d9993d61bcc01e862909ea14e40478673154e365418882ff10ba2cac1688ce70a1a24ec4bd870f10821fcc054824b11ae349423d8b110b0a0bd41d98aa115b62b5453d86370fb2125420b81490b7a32842728c1b180a238c3918823033a32142f385fb17ce26626cbcad915aa1bc454b8b0503f536565508a4d082e27ac379803d0c5213d429c808f0ce6293c41187231b2a306c46b85bd08f634926cacaa715461edc17f897b06221c3c4f6819d1082179c3f980a91909364e5fd85409b23300456d8ad502522f6c3e54b3b88c22cec42e4d8f8bf20daa6c6ca4f149a307a6c5c9c3138219d4169824713e12cf65f6889496832d041454c19951a2a3c2cf4d7d94662d945ba8d7c98bf2e3c07d8a17042d317653a82a50aae1bcc0ce8c5d18be22641b34d559aaa06742388c190bce278431a828a985306745568aa708e230a460c8b3c9b130f3422f4d87942e2e3c3f783cd0eda085c69dcd3b07e5321e0708c869b0b329c0e14d8393e6081a6c0ca410d16216c2954d7f92c6165a6bec80f16e606ec5ad84e7056935ee48c86ed142127ee43f84a705a6103c12387b9042e016c50189fb13e135e62c084a69aef129c2c087b89aeb2fb42c84d738f6e25ea6b8c70f108135be503821a965b2cb416f4c8181521c3c6404d6d97f62b5c56c82ca9aa72fac6a94d1985be294c52587231622306c2c2825d05ea0b440f483ab15a21cec68c4d6b82a6270c1e08940969716742308363019208440b382c3004e1714430879d0e4e0a943498b4b08d614342d6864507a535a622c89bf10f9307e60f8d67967e30826b2c70107a9358e2ab822e9ac328cc5f58b65130604e448c88350d622d6c5bd880e993332642d94d5f97ee25d4540856c968b0d3c490872f0d3e2d12673c2df19ce2d2a611ca41072e03a25a4cb4918460b7a4f5ca7518de06725a3caaf155a2a9c1a78b470516270c39789eb128135760308b750fcd2cce5878b0d165709745958c1b1665356e5f081130ed61f8a649c0e11925356664488229aaf124c1c24d55968213fc238819c9aa71f546294b3994522fc450b8b8b08ce2ce26a8c4411766237a6a7cc11160a0a0404189689a9b3044582828111fa25a26a5c88f0ebd352612e861c9a8f06043f588e09a8b2b5456b82089a870bd44d88aea9a83) (ReplayFast.packedGroup 6 0x242c1c08dc69e872da431180490cd13d065b385890d62371a660ca530f2211fc6604f3f8f221cf405d4f3d96ce06ec6e34f3b96ce06a46e34f3994a6027c6604f3794a618846604ddd83ca37726a6c7c11a9931265f58bcb152a2e9c5f0865f095220fc62482949a8f2e9c5f584c51a8d316652985ff18b13cd660985b89e672fd456b817e9e63281c5f586e29e5f281c5f5898298a328945f88c5099a728c46694d279462349a796cc0715ba164a4edcbe313b6036a795cb8f17e21b7a794cb8f17e2016a793cb8f17e20f5a792ca0717d6260a791ca0717d615f2790cb8f17e2085a78fcb8f17e215e278ecbf115a6143a78dcbef04293c666048adf083d3c5e5ef8a8d09b53c565d38beb102d31d65f58c749e272e9c5f588e094ff2fac5d38a7e9e232fac5d382949e1f2fac5d38516989b2f846264f0d980e2b7411a4bf995b22fe4571874693bf2b645fc8ae304fd2ffe5ff89df12992f4e5f98ad517a52f565f98ad517a92d2e41181bd169617e435c4c879046321c0de4d8f90462d2c6c74c9f86ce327c1ec84dc96870d9c5a180cf0af533360ce8ccd0bcd34d669a819c9a8335040ce4f0b833a0b241a74c89833a11c427f4d318516173c08d4d1385be344c3cd4d2d9a5a0b7a5abc2df06aa0baa6b5c311097235ac49d8054985b0c442308c2c996f32dc1884d9b9b360bfc1884cdf829208ac59d8cde990b321412581489993052459d8cc896672ccc309822a9a4308ac6908b5699630a943788cb1073a34c2672c2a500e2339446081109ac70a943af8d63191132ce1528cb302213c2601885e69e0f105c05285bd0f1d337666e841699f302943918cf90f1d35266a480a4996b32d42ba84b89e0b1b6c25c4d818de201c46588d809e071bc40388cf1132a106a780c6f1132a02a26accd59068e1bc2670c07119c233c2691c85d1a4607ba597c85d0f362cbc2b24cc5998a217277fc85d008e02026cfc89d03dd323e64781ee9a1f367c6874a118e02161c5084b5b8e02118c5ad4efd8e020fca77dc70100853be638087be9def16040758b5a9deb160410e4ef38b0217aa778c5810cdd36c609a80ed1b612c4609a87c716212bae09a852115d52b4609a847d15a13bbe09a86389ddb04d44dc4eeb826a171a774c4930c4e043a773c49303822baa5cfc4930e8a2e7a772c49310113b8e24983229dc3124c3704edf8926109276ec36f05c2043a5dcc36f00e62ee24e2c36f0c02271276dc36f01822e7a76cc36f12b13b5e0668141142127c606687df13e1360e06682f71b053b5606682b516b53b4e06689429da303343254ecf819a084a528c90b103e2942766c90b11122842636c90b096a31b2765c90b04793b2648586489d8f242c1814ab38a3e142c5594ec58a3e0fbc4e24ec38a3e06445cf4ec18a3e24fa75fc51f0f193af628f88c49d77147c4b54eb9872a00746d84eb7872a16145884eb5872a122c0874eb3872a1d245594eb1872a1da44e24eaf872a0622756c3950d193aae1ca84a09d530e544bf4dbb8c460b646dd4dc38c460d746e14ea78c46091c4f84ea58c460d42751c62310ed3a8631183e09d3f188c3a84e9d8c46130a74dc58906fa29425bec589002e2df274cc5890b4e27c274bc589044e31b274ac58910ea360a749c589106a2d6a748c5890eb13a3e2c482909d1b16243324e8b8b1204ba6bfc9410c8e0f040a94d699282191c6bf8d689d131e444438b109d0f1e440088aea9d0b1e444788bb89d071e442a68ad09d031e441418ab29cff1e4431f8b9e9cfb1e443e94e7b8f22111a73cc791032539de3c886569ceb098c6dd4e73937a36ea738c7cd18d939be4458c6c9cdb05146364e6b8dde31b2734c6c118d9399e06c8a509ccb06d45284e638a3a2942730c1c916f9397e1828b7c9cbb088c5084e5b895a284272cc38d1b85395e0958d829cab1ecc6c14e538ad6360a728c5831b05393e0b189f09c9b133c4f84e4b8ede2d6a724c52d16b5391e0338b5a9c8b04fc5884e4386122c42720c4af162138fe053810e9c7b20945754e3b87d22ee271cc85115a138de0cc8ab29c6b178c5594e3391aa2aca718c079138938be2ee8b9e9c5b073c46b4e2b8fe602a2695c42102352d0e4c08b429ac335f46b04c2797d6309a63cc57f17c230442f0809918f133a65fb8ce89a672fdc6994a0197c22802611cc11184534365fd8d0c980330046954e2998020012713cc1112d1389660886ca9c4730443334e2198220f1a70fcc17040538765fd82ca9c372fec2394e1997f61e1a70bcbfb109138565f087e297db2fb44314e1397da1562708cc1509c1383e60084b29c1b30543a94e0b9802050a704cc010615381e5f2808c9807300c41d4e059806074a701cbf7079538065fb89749bff2fdc1044dfd97ee013a6fdcbf70ad927164e284569bf330544c24df7982a17b26facc1501a537ce5f383529be3302c4cc4def981607726f6cc0b0a7937ae60583a09bd330040d74de7982a0cd26f2cc150cfd378e5fb80889bc32fdc4834ddf97ee09226eecb810ff9376e5fd84269bb330440744dd7982214aa6eacc1710dd374e60b86ce9ba3302c34b4dcf981600aa6e6cbe10499372e5fb85a89b9330443b64dc79466203a6e2cbe11155370e4fa88069b832f8426a4dbf97c216ba6decbe102d136ee52a87949b732fec39b4db797ee))) (q (q (ReplayFast.packedGroup 6 0x308480d8c991a0a162c0f98e2b1ae232dc67b894f183e4082811c2751f75408650b8e3581f63c9a800d00f2006407c8008c992035400613a8fbaa03f285c6618d8f1a8233dc4a78b2b203e301c2998f291e4e2dd45b98e69141e3944630884503fe3c2280fccc3192a407c6c78cf7129e2d4c1e98a7b14f214cc7948b892036327c80081ff1c69407e0f9858b1a0a326480d4d4d9a9a3c0280eccf51e01406e0ff8f64a03310ac5cd8e68a02f2dcc72850159e5228746828cb8a01f07fc80781f31c5635c4685864507a632b47ba8ae9193a400c7ae8cb7161a2c3c694900f03e638ac6b88d0b200619141e98cad1eba32dc6c78d41201a3dd45748c9d165640546308f09202e09d46875017929e2c3c5868feb1fed405680781f31c5635c468590030c8a0f4c6568f5d196e40347ba8ae9193a401413a8d0ea00b253c5878b0d1fd64012809cb0f161a40465258d2ca01f400c2c581ff1eca341464c4a4b949630927b2cb2b201630aa806d00d155a3d9465b500d965630ac6828c99201733344f08f94a013340c6a48a4b94963082803c9d712563942802d005142e3c9a802cfeb129e285c07d8f2918422dd45b98c1d017a39445078e689fef285c4228f269fd714cc1a18fed984230727facb4f197a0eca801c2e90c6a2a9c55b8ab913e627ac59590031b1e35045508f0b19323eec78489ed1fd1400e6958fe520063fd45508aa71fd93fd66858ff513a23fdc7f54ff59eea2ba464e8a23154e3fac64c8c810dd2253c7fa88bb1b7d400e6a58fbb1ebe07cc64c8e2b168a35c465b8d0b198633dc3748a191ff140067158cad180a2b6c56a8cd519de32846d48531107232a45968ad715aa197c41f8e029fff04f46bc8fef0f723ca27feca430dae322a7fdcc3b1bfd3fe60898dbe9fef288c64c8c810dd237327f9ccdb1e213fd664c8d8f16a60f4c6568f7515d227ac56c8ad51e3e3c9c5bf8b8b17062e243bc85330686327c7ac8ff51ae232dc5a48f671696333c7f98f009feb38ac0f9858b1a093fce58281d903f63f547f8ccd90e6532067ba8ae91ede32027f5cf7515d2327451189f3168a3fac08988451fde3c9c1808d651b7d3fbe272853306862cc27f6ccc319ee253c3748d8d14462cac6158feb199a3264682858b03e638ac6b88cb7183e3c9c45d8dbe9fd71ba451181131b7d307e60f8d0a9fd332044a78a17154e21146828f270b1607cc7158d71196e342c60fc5330686307a640caa719ee330c6828d0b0b1632dc64081f29fcf32647854fe594f6312c7f1c9c31afd3f860078f809fbf3c2c6828c989fbb330c67b86e91fba282c0898dbe9fbb330c67b86e91fb728647ecc1131b893dd64f58d731b3635c47ba4fd78a22391a574ce2d15d2348a7eac25b1e1d3f4e5558aa91cfd3f4659f859c9f9f36342ce4fcd8c6e14cc7344fcb97963c3a7e4cc2d0b3a3f2431b89d5185a067c2ce8cc319ee110c5098fcb13aa30b40cf859d198633dc2218a1317323cec0868b2f160a10241fa4fcb984a2c2458183f50e2e2cba7e4ccc319ee20645098c25183e2c0c5978a1b0e2e04346c44fc789ae3c727e2caa515462e7a7e1c8b31e1d3f064f389ed199a2d027dfcb7f178a2efc7dd8b4b142e3ef61d28f209f77343c68249e5955a3ada60dca751836279473f4fb99bea31f46d54fb78bc236d27dac5e11c4d29463f781d51acd3ece6708d710c8a32dc1e98d25195a32a2641cccd1681332e6448d3515422d0259dcb3b037e1acc6654cf199e2003c2888c8296b32d646784fb199e6358c7d88c5b19213ec664489cd1f623da44e68b65171e0fc45ae8fb30dba25f47648e951e4e03ec0828ecd14be29427d9cb5d07e227345b28b8f1c2a22ec3c98f2706022d6c51e8a109f632d045508d3508b621140898f270602359470a4faf97123c8a7cfcf9f18a53eb664e8cc49f5730147034fa99e463e9e38f8e149ef32e6c7bc4fa588a237aa7d1c5fb1bd53e8662e84bd1f3f3ac41b84f9d9c2a3e6e38f8f9997123c8a7cbc9d91b993e567858c609f273c246304f91979629fa7c7cd35191227845a04f8d9796313a7c5cd2b133e3c244f08d309b3735cc6cd8d711c5634927c4c85b1e753e1e4a78a490c6e131c7348b751e513e162eb8c6c9f072e7479d4f8193aa3dfe5b08e469efb1cfc4eb83f49ef70e5c7344d2989ca34a27bcce29180210fc5ff4f7798b632427bace2b1ecd3dce4a784e51da630746a4801f172639c27b8c79718053dbe7a78c9c9edb28c45158f551e013dae5158a2d1bde1b0c6f64f6993da34d44f38aa119122d027b3c1f319e6162c7b2cc9b1ea53d8e5958e869ad335a46124f5d93ce2d047ae89ed1e1231845958cb3199a162c64d4f61949e29347accd491a0635a65858c209ebf343c6828c9913da279c6158f519ea233324f7cf5d13de27b44f38f5f13de279c5548aa103fe158c6b48d0f1eb231827afc63504ea3c246308a779ad229dc323866102a529de5398a7716693d766c78d409eb7162c6824f5999363c2a7abcbc31e293d560aa8a0f11353d4e4f689e716893d467858aa118c13d3e5278a4d09ca2cc26cacbf11b2932ae6088bf719553d366088c269e972e3c5f883a50af134e66088d3899ff13145fb8cfe98ef2f845828c769b8f2d9c380800d1b8d3d265b38581135a371a7a3cb690b021b443344f4596ce) (ReplayFast.packedGroup 6 0x2ba464e89e113c6279c8008a7b189638ac6b88cb7155a2c345878f091a5234ac6bf8185015e405a81aca7515ae2b546ff8dfb12c2303481a4adba052408c6858c9519862d4c67b83d3195a22940c280af202e3f946958f0b193234142c58adb2052342c6618cf72046061405790171fca34ac7858d8f180a3fca56dcca903e5405e4a78a23139e405c7944d4d998633dc3748c9516a60f4c5fe8ad715b20cdc1668e15165e341c5ef902aa05340a4800899f1a62353456d8b2b1f2a326413a8fba95b740044cf90291a62353456d8d0b0c8a0f4c6568ca503fe3d72652cca515b6342c59590291f2a326465b8d711c5607cc2c58d04994b2cac8148f9519323dd45748c9d204a253c8008c6120462ab478481851fed400e3188c431c312b6e800899f205234c46a68b2b1f2a32648118bfd180a2b5c53d8a7915aa32546828b530b160f4c0f98cad023207fc7198cc71bfe2294654503999fa3282814d02905d240e2814d02905d23532814cd2b1e16326431a8fba9a9b2cac81190391fca35347ca8c9920522b6c685864507a632b46a68bfd1c5635c48068d0f1162244c3408d0714a232dc2b18f5c94a33dd45748ad715b22b7456f9013203a333c31885e11886387256dcb2b1a9a3e5464c8bfd192a34145a98fbb0b160f4c0f98e2b1162244c3408d07165e17847a6cb5307a632b47808b0514f629e42b18bc51c6638dc69c8edf18f62c4480e8b171c4d35366a689eb1e9a330c5538b5307a632b455c8bfd180a2b5c56d8ad51c5622c480e80b519aa33bc6508da90fd21a0441c8ca9165e29445964f4d83e618d46a54d4d93d635346858aa7165638ac6b88cb70c6a3d7a6a6c1f30c6a352a7faccd51bf529461cd8dfaa07340044cf90391a5634c47858aa119323c244f68fe8a0732cac81c8f9514a23fd47ba8ae9193a2cac81c8f95193240946308d4d1b1e3fd4685864507a632b48118fe511623c047158d71155a32dc5a490391eea2ba464e8b2b1f2a3264812894f14461fa44898681030a32a46838ccf1e522c145bf8b89193e25847a64d4d9c5635c4685864507a632b44a790011eea2ba464e8f091eba32dc5868b0f1fd63fda528c1f30b16341464c4db183aa3fb27facf7515d2327459590391f2a32648128c611fca408c5fe8d050b1607cc7fa8c9516563e5464c8d050b1607cc7158b5307a6330c6968f7515d23274812894f1446408c5fe8ad715b22afc5608abd12261a040c28d07165e3c9c7948e190bc203ec1d28b8b115e30845a58b2d0ee604046d84ff5992a2d4c1e98cad198634b44a78fe520022fc453d8a791c6638dc7598f091dbe31ec0f38ff51be63c0480e8ff708aa29445888d4d165d40e64f590391b1e3f947ba8ae9193a400c7158aa716a60f4c6568ab91fca288c5c7902317fa301456d8ad915aa342c6618cf7129e1fa445889130d0206146548f01194a341c5978f291b2a33d441c8d0d16fe2e245a28271205e2cb2801cf7515d22a9c7158d71196e3dbc4a78f5319322d245a983d3195a2ae46c78a2320462ff46028adb15b22b543f488b112261a040c28ca91e0232946838ccf1e523efc67a88391a1a2e24138902f1ec140e60f98f670b1640e48118d0b1986341467b8c99129e400c5a250399a0a32645538cb71ae22ae47f2902317fa2b6456a8b451a0a40e47f288b1204540e66ac884519ea02d466a8a2320462ff46028a7515ae2b543f481851f663c9c6ff8dfb060225846068ef9206940de56c8ad519ea356281accb917123c927fac6e9144627440898e14a0672dcc7235003830a3fda80ecad915aa4072817c52f193e31fc1cd8f0ea047408c8179003205a363c80189e1200234ac7858f0919322ab46828b530b160f4c0f98cad1c5635c48199001200627846958f09155a279c7158d71196e342c6618b5307a62b0455d8c050a620cfc3048da91e0a2cb47fa8d90a06732a4800900313c234ac7848aad13ce32dc6858f0b205e301460f8ff2a05b279c7ba8ae9193a3f9451189cf201e1ba433a86dd12fa3b247f78f291e4e2dcc74a80bd01f634727f9ccc31eea2ba464e8c99204a253c7f98b511e522cbc50e8c9f179225848164ff396fe2e2c5c48b2d193e20fc4b08ff2a007400c817902320023dd45748c9d16563e5464c90250dd2267c6988fdd1fc940c67038b371be93f7651189cd1b9940066c78d40a05f40bc8008c99205307cc2c58d04a05f400c7158d71205e400464c8fbb20463dd45748c9d193240948148fe50dd23f7450c900e9fbb408c80190291fca342c5958c610ac63f72817c645201a40bc1e98d0f195a158c7ae502f9c5635c47ba8ae92006408c64e9001193240943748b2b196e2ab46c78d41133e40bc6c78d411eea2ba48118c9d1932409437489e11e1234ac7f28a19201d40be6308d311e123f944e68fdaa05b14dc7f94fdd9b1e35047ee8f08a057178470d5029a006363c6a0899f1a5634c44f085631e11409e2788397107a3d627f9cad715aa3fcc7014dc18dae37626dfcdbf14163702812cf7515d233dc7b78cc31a0a342c2c581f31c5635c465b8b0d161e34a2800d00313d63d4c7b28aad2002400c8118f0b1a563f945958f950dd22864807500199ee330c6858cb71ae238ac0f985631a95403e4e78dcca047400c80d8c992046403c6c68c951986400c8008d2d167e)) (q (ReplayFast.packedGroup 6 0x3e546308c991e12327481286e91ff1278e7b28fe514323dd45748c99168a278c64e8fef1fee0c046b28ff893c73f9408986e91b7d36466c885631b22278c4f38fe9155a32dc6b88e2b03e6162c7f38fe5201a22c48164e3596be1cfc7284d9193c627848008f091a563f9445889e1165630ac6668c991eea2ba464e90250dd228648074d0d820e3bb46fa49e39fd2408c7ba8ae916563d947f289e3155a2a847ca8c99193a409447188b1169a32dc6b88e2b03e6162c6824c27892a34524f1cfe91eca3f9445889e31c5607cc2c58d05184e2cac64c86351f29278e7f48f651fca274481190011eea2ba45958d711a9e326464e90250dd2238c5a68cb7154e31847ed8f08969b28b45158dee984f3fa47b28fe513a23dd4574900d144632746138c99204a1ba46e64c279eea2ba464e89d1168a309c7f78fdb1a7a3fda613c9d10dd23f6a6a7cb2b1ea63e545538cb6a01b27ac5958d0f1a963d7c0f98e2b1ae232dc553900c9ecb40044cf8d2b1a623c2c5538aa119323c244f6902e9fd33fa47b28d4f184e2d347f289e30ac62af45608bfd1a1632545a983d3195a330c67b8373204627ac56b8ad91a9607cc7158f0112261a046838b2f1c3217845828d0d0e2a22bc5bd8b7316be30e46538da91b6a389c6c88c0d182e384459649e39fd23d946a789f313c2278c6858b2b1856333464c8d051f76162c71a81f29f3721c46d44b4d93c240046958fe71e12158c6874f4d9a0e11d46544d0d960a2b5c56c8ad51a1a386460387151ca231144ec8866984f353c7b28fe9184e22c47f24c2793c240046958fe71e12158c6874d4f9eca342c6618cf70dd2353c4e78a191b99353e7b289e11fd240047f28d2b1fce3c242b18d0e9a8b3c746188fd49ecb3fa46858c9516a60f4c6569001133e2cac56b8ad91eca2a845608abd1f2a34c464c8fe51a0a3eec2c581f31c5635145fe88b112261a047808d07165e34342f08e19160a1c544578ca71a9e309a6a2cd0b19863f7467b4f659fd2342c64a8b5307a640044cf8b2b1eca3fa46858c9516a60f4c6618ab91a8a2ff47a688b112261a045978b4d19322d1450c8cf70dd227346ad4f4d9fd23f946958f0b193218d47dd4d459fd235146958f0b193218d47dd4d459a16330c67b8fdd1fc93d967b28c611a6232647f28d051f76162c0f98e2b1a8a2ff47a64d459a1640047848cc319ee1ba450c8ff8984f389c58b8e88969b34147dd858b03e632b47158f01203a341c58287330bc2329c7138d4f02ba2d326a6ccdb1b6d3fce4ea8fd69fbb286437489cd1b99369e0ec8fd49fd3342c64a8b5307a632b46618cf711c6253c696902315ae2b647f48aa115822af46d38c1f1fba40846e88deb202e2ff42808fe51a563f9c785858b03e638ac6838e190e2a311461c8e7d1fe6407450b8b391e4e2cb45378d911a9a30827eecc1f1fd22a846858c9516a60f4c6568cc319ee253c6c79001133e2cac7ca8d3119323f946828a230b163ca40f98b7f171238ac64f8fdd0fd222c4489868119523c046838c27165d3f766858cc319ee1ba47ee4d4d96163cb27f9ce2b183e342c64a8b5307a632b46c78cc319ee401c2048b5f195236a44388ff2a04302f459f90211841309e4b08b05184d32fe65f8f149b4f21ac7f4cbf11a1632545a983d3195a330c67b813d0dd2363c8008b2b185629ec53c8fe913c227cc7848ccd1c663acc6958c99198e369c0f3902d1fca34146f98bfd1446273c2c585ab03e638ac6a68ca91f3635127f4cbf11a16325453d8a7918163fa460f8d0b198633dc4a790011b1a2b6c5fe8c1f1a16330c67b894f1b1e34b45118681203e3ca47938b2f165a2dfc5c18b891fee03ec5a28c211932327c3b98281169607648144adb9fca34ac7fb8f089fd33acc0f38df2a053388c62b8fd49b1b342c6c6900120523f946958f0b1e123fa464c5029983e342c6618cf7129e1ba45118f27117636fa80fcb8b1b4a3ca4610801f167d408e811901f2052326413a8fbaa05340a44f9901b204740a44f3902315b62d3c64c8cd1193227844f189e7200229ec6258f091a5635fc52881f30b1634125a7cadb203e40a44f989e713d63d945568cb71ae238ac0f985631a953346556902f996e32966828d71194a162a528c64507a632b45fe8e2b1ae232dc45889130d0229446834ca59c5607ca56dd01f205227cc4f089e32046342c56d8c991a0a3eec2c581f30ac638d67158c9516a60f4c5fe900114f6312c7848d2b1afe3d3645889130d02341c59785e11e992b6e81180af198633dc81489e314f6312c7858d2b1afe273c5ae8e50a03f407c0f9858b15b6341464c4adba0522b6c4f9901aa03f40a44f3901f204622947d981850c8a0f4c6568adb1eea2ba464e8bfd180a2b5c56a8e2b1ae232dc56e8b0d161e34a44a78e3516e6285c7944e35a00e407405a8cd5023237fa80fcadb205227cc8118d0b1986407c67b8d2d167e253c6108185015e38d45b98c5e9c6b39445058e3495b73dd45748c9d205227cc4f189e720462ff46028ad714f62b6456a8c4b15b632940f98d250b1632dc7f38d7f205e3ecc0c280af12261a0480b8d2109ca33dc8128ccf193217847b28abb1582387412b8cd519a237ec5a7839b1ad61a246a44f9b9446258470a8f9b193d40be45290229fcf34ac6828fe69b2b329c7134ca59eea) (ReplayFast.packedGroup 6 0x316a828cbe72059413e1668dbca09b1c7c6de4f81801e3e02825cd0720931e7c6de504789da36f2822c7992087291c79d50419872328281fca07027a396c0f58f22a07b2eb465d503b8faa3c42625ca471f05334631b8b93131e3a5a533cd5d14ce31aa5a7c90f1b8540a650a901f8c4a35827b5cb911cb52c7e05586f7025a376a6b6cb8d0e423c926a7cea514321b5c7ee8c230ece34725a2c4f1072e34724f1c13b0a6e36aa80ec4f1079a3762640cecb0db93fd65158a31047d3d4e5b88b6f1cb536565b880fb020a35ec52f8d1c95b737645078dc49fbb1e7c36b8db89b1b315c6d54da799222dfc5c58b83171235246388da719713d964eb8a171e523c9c5ba8b7301f6360c7298d1d16bf292473850358dba25f476490351d2939567648e54a06b2dcc7944f858bae275c5ba8b731f0a395281bc8fd113e3fb2528cc331e2929d615586d7015636e2598c4e503aa1fbc5984fcd94923f327f2c1d50fde34727bacb8f0dd2253c6e288bb0f263dd27b9ca491ee535a669683430a6635a27f3cd2d02ba020c525500f9a5a182c2d08a4a9fd31d9c6f84f4d995a3d347155003a00633d2595cc071b9d359e2b48dfa94df2c0c680cbd719812b5e5ff8ef39de6126a795c82b1e09408e5ca8f3a95ab1e7c6e24da38c6e29244c78b931cd129e653c8d2c967f03ec610500da01a31c271ac9d71c6929e644f88fd149529ee40c813d191609847984b5396a634b2817ca3f021a322a5a9c3f9099a292a812cf1f117638527bacf1f16e2396a806cd971971364650c8d0b82263852816d02d1a16364413a900ca0372ff433e8df10ece341a6c8cd9113ce342c80d8c991a0a162c0f98e2b1ae232dc556902d023236444f38d0b1b1e406c64c8f7515d23274812894f16a640bc6678b511712327c5c189f314f629e45a5825b18a61afc8028e80a04302f45208e68a03736444f9901b205930fe61f8db2983f12a46d94d0b96a6342c5978a1b198633dc4a78d2d1b2227cc816901b04ea32647dd8c1f16a240847938b7516e603ec7288c21141e3dec59f4b539b222d4c6c789f3205a3dd4574901b04ea32648068c9d204a253c6d18ad51b222d4c4f9902d2036326413a900d1eea2ba464e8da3204a253c8038b73142e3ca256aca171e522e0c5c48c9f0c8a0f4c6568d051696162c12d81f31e022b541388c7f1aa5368e4f38d050b1607cc7158d71196e2c346d14b539a1632545a983d3195a330c67b88e3129e34b46c889f3205a408c80d8c991a0a162c0f98e2b04ea3eec60f90211ba237ac5fe85011a0e3cac7808ad71a022b52795c94f200e2dec5b98f291e5628345378fcd1acd36466c88b2b201a09d481649eb97263842800c4f1072e3fb2815c08302ba0c948044b2b9b222cac8158f951932318481681ff1eea2ba464e9025129e19141e98cad20023d7478489eb1eea2ba464e8b0d161e3fac7fb49eb996e35c471581f30b1634126d1cb0f1fd540be809902ea0570ba48164ad982663b2430a8df11ba217ec31b8d1c95af2b5c56c809920552b5654a8ad915aa19346d14d919a16330c67b894f205a400459582e904ea07fc80d8c6119323c247dd8c1f1fed40b68168d9113d6279c7f4900f155a32dc6b88e2b03e6162c7f38fe51a0a2af45608abf0ac640345fe8a191ae235644f38f7515d229d456b8ad915aa32745288bfd1432273c6b889e715ae2b6409e87e912263ecc6908e190e2a095c6228cd5206e40d46038b5916be3942528ccf70fd2244c3408fb31a42333c70c8b050bc205c438a88af1d76311465388671f6e2b1460685370b3e32e45f48b891ffe35ba816c9eb201e279c7f48aad196e35c471581f30b163f9c81685632019403e80089eb13c23c246958fe514322cac6158ccd19323dd45748c9d204a1ba48078fe913ce29440f9858b1a0927ae6c88fe90c8a0f4c65690231eea2ba44f58b2b15ae2b647b28fe51b1a2a845608abd1f2a326464e902511c63f745fe89130d022b6c5168a2b16923d9c6f58ccf1c563c0460b8b051a0e38642f08d9495b729440f9858b1a093f767ba8ae9193a3f748124d8d9fd23d947f28a1920023dd45748b2b1b1a3e546308c991e12044c64e8adb204936566ca88ae9b1b18d46c64adb8dd2273470a4d8d9fd23d947f28b2b201a363456d8aa11f2a32647ba8ae9193a40944718fe9157a2b045fe864507a632b481189eb15ae2b6456a87e912261a047a98a2d14562d247b38deb199e38ac65484671a0e3d8470c863d07363fd412b4f5394a207cc2c58d0495b736347f48f651fca19141e98cad14f629e456d8ab91b1a2ff47f4900d1b223d947f2864507a632b48118f7515d2249c7a98c8111c6244c3408d050b1607cc7158a511e0240746838a2d14562d243998deb199e329c4f14f5397fa28647ba8ae919323d4c5a28d4f1ae2356481b8631016a1ccc6218eaf19aa329c64e87e912261a047d98d211ada04f44a790351fee18f41a184670a663d626b6ccf71fde333c7fb8b050bc20c046b68e271df22c7c7b5903495b73d746058df314a2151c6928e8093c7305c4f14ca5960a3ed27b5c9711b59278e2f08b051c4d36367f48f651fca3dd45748b2b1b1a2a847ca8c99193a3f748124d8d9fd23d947f28a1920023dd45748b2b1b1a3fa48068aa71fd2408c4f18c8111c63dac65b8ca49b1b)))) (q (q (q (ReplayFast.packedGroup 6 0x2b74715864507a632b479589cd143227dc78c8e15204a1c7c09c86251e613cae65490a91e562e146cb8fa91d9a21fc6858e151d4e2f7c3cf8b5d1a0e3a4c0858bf320053cae6148c9118e20ce432d8c73139a286432283d302a242a45608e1502a20ce432d89cd14322b8c56e8d7107a625f476780931d9a2dcc7498bf319ea09c43188d111d7a328c83a8f1d20d6341c60b8bad1226381c60289711e5637c2857cb5d215e32a40a88ac09e3325f47668b730d663a4a560cae315be2f7c3cf8d0702163b140b88e189d9b1b74763897d16ca3c8c79281eb146a28e47668b771d2542a64e68a19138227dc6b88d731c5a19141e98bfd0276137c6e68d070cea1b747518ecb1dfe349c6a78d12a15b1dac67cc6ff19052b6e50c8bfd0276137c6678d070f3e1b5c56d50af939a2864374813d1c8e373470a81d70e3e3cc2812c9cd138627046c890851d313ea650c813912fa3ea27a7c6bf06e230e46978e09175e41aa7a5d0651c5635c432283d3195a32cc2c58f07212a356465b83d3195a32cc2c58d0519323d2c1e98cad1966162c6828c99213a38ac7a7902517ce0f4c6568cb30b1627348578d4b1a0a3da48398cb9179222642dd8f1519d61f8485a5025939a28645158a2d07a632b4659858b215e352c263909a9e9f0f4c6568e2b19522f9c7a78c0510e218f46d4902516c227345158a2f16ea37a42f881bf16b540964e68cad1ae235cc71690251dfe2d844e68a2b145e2d5c67c8b971bd217c40df8b5a9e9f32b4659858b1a0a326484e8151139a28647b48f4f0dd240946e68e1516fe2dcc5fe879f1c8e341c5f9810b1bfe10c463f90a71a962e248564f4f9ae235cc7a7858b1a0a326484e8151139a28647b48a31145a38b477f90a71a9641cc65c8bc90b763c5435f8c7f086234cc5fe813b09be42a46e64f4ba17629da82ec3a520ba3d2a702ceaf197a25743cb8c0320ea38145608b251e3142f65d68e069aef28541d28d971aee3c8285dc2e903fe3f0285ccceb0fc2381a85bca9f1c1142d66028d7107a60cfc2988f051b5242ce4ae90b19746381a857cd051932429a856ccb9215716ec78a50a99a26341c33a8ea51fb9429e31a85631f81409665990251a96158c31a8f5ca14b32cc2c550a399aa33d463a88a31a653c1e61590a113ce27846828cb719322ab46664ead9a5e384c1678eac9e6728547924d6d942a35b2756cead1a5e3ac47098afb1e6533e62728a4f149a33e45858f06a143428465b89ed1a0a32647a850a1954e326c7ca509da13e3f045558aa92139427e5528aa3213b416459a4f638b76423a812ca170dd2253c8124d33898a34cc67f8f62a1371fa46e68def21333b3c0494f519ea230aa84bc09b1fb9425682a8cb718ca30a2685ca19139a342a528ca950952197c5288db2a11f2f0c8475063930e418a849c681199d423e8478f56a1233c54847c2e51e1d423662b8f0ea11703bc79050818fd23732832d065210642046798f7720fa0ba453b5089971228546cb8d771e95421e60e801f1a91393e43882a31abd4206832908320ca33cc84086351eed35ae32d833920d63bac7185085939e28643f48dcca10727846799076a0d7196c8354c5d96c23172840d08119e6358c6ac8c6f1b32420c7bb8a97174227345b289c320aa3ecc0a88d25196e2e3c4e08a191b32421422d8d3518b63242842d073210a419c33a86dd12fa35945e485bb1d463a9476490791a4e41bc35f837119d6321c73c8c450fc2196c7038ab916b225c45b08d6b1d262fcc727811320ea34845fc807503f633d45098bfd1d9a0b5c6dc5085939a364469a8c5b1921420e59a907d20b13cfe5b48f3e93c72c144f150758216094c7584f779eee4182840d08119e634946ac9055196e358c6799075139a41cc22d9076a0eb419c44c85bb18a633ac2dd8bc919e634946378d990fc209a414f88551c6622646298bcf152e2e9c35f87e9188e2e844e68a1917ce2ae46e686dd00ae3b24778906f190e41d427486771d062c2472250758cb6384c32d889918a60dc47568cd9188e1afc5d387e920ea0cf47418b0716123a1c48a8e44a10333cc6378d99166a41f482c507f98ca418283ecc2b1eee322283dc8990b76314a83cc89918a541de6328d34a0cf316c5a149e986d2391a83ace0717ee38c483a8e071c6230145fa891d0146377c54f8bf306d2321470789e91d0d41d657d891b1e65419683290750ac6419a83acaa120c2414c648506d8bfe3ce262ec3691d253e8658283331b55413e3cf904ea0cf33cc4e790551ac60fc48338d6307e2273c8398d6319e6316c6488c6f1f4241646448c2a9f43316c5a183f11432366459a84bd080616ec44c8fa118ba1afc1b88d2f20da41bc64383311792384c57d8a331d0d419e7d98cf320e6316c5a18961192231bc6cc8c891856416459a84030b763e8416d9066a0e728647ce88bb014238547d78d7900ad41c60be8cfaa0df2e0c7a5506d939e28641808d650fd23732835c339197541a64e68e5a9f3b27345c48a191e3e0c0477c8d651f39419e4b08c530d7e28cc743506583fe415a831c2db1d6141866448b40a0bf3c7c82ec6c31e41416e5bf8b89189e32e282cc9c318cd415e6798a771856316c6488c8894ef270c53b505598ca3da26acc64507a632b46ac8f011ae2349465b8f69192233cc62d505399e6) (ReplayFast.packedGroup 6 0x2e842c58d0519323da46488a31145627546cb90df18e236a45df865b10e2381c3f08cc7214e352c5c48f25181a291c1c1870309922ff472750f1868614cc68e4f719e0a25747b84d8b91322f245d18c291922191443890e70fc2381c5f3865b200631c2877c65b178a38ac6d48ba3195a32a40a888711c0e05941968c391dd638245d78c7320d53fc66cc8c6f1fe241646798d2514ee2cd483290db1ac6415465b90dd20ce2f2444c85bb1e2a33ac3f090e11f6643bc28889d50dba25f47648e9316e643546c550efa1ae34d462d8c90a1db10c46fe8cff21d7008c71e50e991623712873cceb1a8e29fc0118ee6a1cb16ec83c8c7f08620dc435f84df20ea009469950e38cea1b747648da51a39407e28889d5148e407a502ca0520ed438650c8f771742438486b8d3518b63242870cbf70dba25f476490df16b2381c5f3865b20de321a86fc9d5001e2d8474950dd9a7e34d462d8c90a093286407f9048a1b718d47bb4e0f97aa383a86ccb8f13aa2d9452187791af6129479350d788b6342a86aca19108a432e22d8f1e9a7f2e2450c884508b63c7c69e8d0a9fe333cc83e4c5d988e391254fce0b1c1e169454f4e5d9432373470a835f0e3e39746bc8f22a15f33cc83e50a99dee3972795c6e913ae39444058dcc93f7274412c8a009fcb292472d4d77994e36d2812c01f1fd93d2e22d8fda9ab32f0c53f5065a0ca38ac6b890951ab219141e98cad1e962a9c5568aaf156230a46488cb30b163c1c682905919322cd48128b7f17922f145df8cb91a9631c41d28f9d14ee35dc09e8d969aef1bec3c28c7713ee2c3c5868e2b1ae235cc7168d291dfe344c6cb8d771fca21fa69dca1b1a52206480084e31a75411e50c8dd718d6283c82350cf943234a440c8681200234ee51f8dd6a1a72e148694d6185d207fc7ae4fdd97fa04ec26f8ccf1fba341a81bca4f149a40da7ced0cd1f39434e4658d6ea0372ac45579059166a16ec6298c47135631fc49682e708620dc435f8c4515c62b7467a8d33114603cc3d7863d20362c3c5868465056e3c746ea8b051b69406e0128eb0a04b3d2c5588aaf20ca38ac6b8864507a632b4659858b1e0e416459a8d05185232444fb8ae315c22b7484a8d59204a2a5437d8785203604f44a780d504ea352c50b90d3142e2e247cc80a117ce3c7a869ccb90b76314c52886bf06e2311c6758be71f66311461c8d2f00261f848378db318e22ff432d8eb117ea42d46ef8bf306d207ec6d48b071746383c7438baf21a5406e5588aaf1ae2162c7839059166a341484a82751a962f9c6b88d73161a2c3c69486fb0f0a31dc7168eff1a26286c5ab8a951386270461489f70c8a0f4c80d8b8f1ae235cc5868b0f1a5231dc7168eff1a26286c54a89c3138227dc5718add171235845c48a1b13ee1de47948d3b219d35866d989b3188a33d42af8bf3142612246b08f2510fe3f944fd501b997216ec6298a51188e33ac80d50259e962ac455790651c5635c45538aad0c8a0f4c6568cb30b163c1c82c8b351a0a32646148ae315ba42546ac8a77139a40948328e2b1ae219141e98cad1e962a9c5568cb30b163c1c53b8ab1155e416459a8d0519322b8c56e8d591e5622642dd8c530d7e31148548be7219142a67158d711e0e2f9c6b88d731c5a3bfc5868b0f1a522ac45579059166a22642dd8c5318fe10c41b88c430d7e273450c89f715c62b7c32283d321523ecc8578d711ae62c345878d29193a38b477f88990b76314c67587e118fe0b9c4e689c3138227dc32283d30cea25f402b8ecf18ba3bc40498da9216a1acc3f48e931bc22d746068e991a46400c0868ff117fa2e8c62389ab18fe24b46148c91161e2c345708add1ae219141e98c7118e63d3c69f8f1d180a04a40b08c171baa3c146f883331056341a7f8d0c11a2542be70a8dcd209e2f7c5fe83371a0e430c6894f2b9e9630a46488b0f161a2ac455790651c5635c432283d3195a32cc2c58f071a0a416453b8c9919722cd47958d29027a365c638865b06722f9c37489cd14322ab45538e2b195a342c70a8dcd199a2ff48578b409e573d2c832864507a632b4659858b1ab22f9c79550259a96433483990251972432444c85bb1fe2314a812cd711ae638b477f8b0d161e34a453b89cd14322ac45579059166a34146148c9113ee2ab4553864507a641cc65c88990b76314c35f8c7f188e33ac21882e7109a1f848548fb3204a1b744be8ec918ba41bc6d48c711746196c8658e06a04b38546e6904f204a22ec5fe83371a0e12947938d13182e3292869cafb17d9320e11d82af1905406e7d980130fc236cc2718779216a19f468386d721a20bec01986151a4e29d46e8901b1c9a02f466e50d19d9640ba867c64507a62ff433e84a91a0e3ecc36b841518d5433622d83f11905432e2d58df2a1931ba44e68a191a1637346668bfd168233d45ae90c797e6391a862c76b0dfe3a62861c5e118c5430658290bf886636d2801cba302261e0c7248e0702c23c140db84511b8539265f1895d1b86114478250a9961a2c3c6948c45139a2ac45579059166a270c4e089f715c62b7432283d3215233d46998bf3054630146d48b9d16c23a4c5ad8e4912fa17c46858d1505da3a9a827ca19209d412e50c8bfd09be412a795ce2b1ae22ac45578f0720b22cd44e68a19138627044fb8ae315be)) (q (ReplayFast.packedGroup 6 0x2f9c13a82e91ac2352c65b8c291a0a32e45768d8b16ba401a576ca151712211478f4d8b9682326c6664fa795ee36d2877c4831946381a689c64507a632b4659858b21b63c1c53b8a19212a33cc83289d52112110c3748cd71a26419432283d3195a32cc2c590db1e0e29dc84a8cf321de4222689cca904b214444fd8f6d1c8e32dc5ae8aa71682341464c8ccca1df162c7838eff02a22fdc50c8a7314e238ac4ea894f0dd219141e98be715aa341c085825321de16ec7298c530cb61afc1b88c431a263a0456f8ae31c322ff46e650ef97ce286484a858b13aa04f4374864507a632b48778be7143242542c5813d0dd22a9c31a8cb71a963da46828cb91f4e3eba877cf5d196e2b745708c291922341465c8d971f02385463890ef0e3e3ebc6a54d1397ce42542c58aa70c6a32dc6a58f6920de31c464850d99486370650d8dc099db10c42ca843d0a6e43b40a38db6940b1e142ca906314663a1a66ec56917b6382286dcd711c5633cc8418f7705d2436a83bc84520ed436e6b88e2b210642bc53b8cf320aa36646379059166a419484490db1ac628644ea86e917ce337437489d517ce2b54690894f143241bc6438a0520ce05d432d8e5299bb3ecc5abc2591b9938b65b98f1e9ca7054483a837120f12b5650c80ff15a928165c48e15140a3c7a7f8cbeb17124052844d0890c8a0f4c6568cb320ca3fc44f08d351922316c5ae89d51256279c5f382751d2a394c6a584a521e23d92861cae315be430a87cd0f91b2d3b4643f8ed1168a166c6ec5089a11238ac6b8864507a632b4659858b1e0e38b477fc64507a632b484f8f5d196e2abc5588bb9a0b22cd2716cbe7211238ac6b890951ae638b432283d3195a32cc2c58ff120ca2ee437d827505d235846a59061168232dc50b8b0d1a52341464c8eff199a2d5c66e8ff719da35c432283d3195a35cc7168eff20ca2f9c659909504ea352c4228ff706023bf486c8d130b1634146c5864507a632b46598d71212a09d46a58be71fee0c0477e8d731c5a3bfc64e8a1720ca2bb46898fa5130e348a6c5cfa50b7632e2676cfb30812407c56c8cb90b762f246a98ced2169436650b8a430b6e436416b8dd89ccf399c7b8c63716bd3e9621e864507a632b46598d71212a09d46a58be71fee3b2430a8d61196e2b8c56f86fb0f0a41947d2843d0c8a0f4c6568cb31ae2425413a8d4b17ce3fdc1808133108a358465b8b0d15c22b7c56e8a17171e174c37d878520ca30147b88c3d194636cc5678d8b17ce35c483289d516ca19145198d43148e418c50887931c91362e0fe83b3024e362c78288b71b522e8c7048bb317b6370c70f8fb51a0d3dc6602843d0ba609d437d87851ae20f4c241870b1ee230146b883d30d6e004c0e18e051e0a22dc6d48ba3146638245758bb3176e2ed45d7872505b63b627b8cdb3159e3dc449682e709062e8c5198e091c7a2f6c2198e1f1c4d3dc66d488b71ee13e9656c85430fb2341c7d2810b1e0a38640b88d8b92ba1e5c7624ac19b6643ae0098c3d188e31d40c090ea9773335c8325089a1123fc2576ca430b6e12246eb4cdd868614cc66e4ed99db233546fe8db715da03d45dc4aed844a2bb45e94fab948616dc6ec4dc38266150c6e18ad917c63eaa844ccf305d23dda6e1c0ab0556370a87ac7851b6534fe6638dfc9fe33fc469f8e2b1ae219141e98cad1966162c7838a7714322d7483289d721ea09642888e9312fa2f9c6e650f593ce38ac6b88cb715622abc4f0864507a632b4659858b1e0e416459a8d3517ce19141e98cad1952054450c89e71c5635c465b8ae315c22b7c56e8cb30b1634146488b5d20ca275c87a8a190c8a0f4c6568ca902a238ac6b8909513ce32dc2c589d7211219141e98a1913ce38ac6b88cb715c22b744eb88b11b9a1b744be8ec721be365c8778c70a113352c5c4908918e2196c19c90e31b9a38545fe8ac0a1eb32e42dd8bc918a6439c1b88855188643d44be90491b9a38546838bfd17be43da69fd0831fe143de0858e18a1eb437c7498da917e621c465050e396ba275c4f3897d21c6175c74a4d6b977e35aa72ece5d21f33a4c09c4ff19fe238ac6b8864507a632b4659858b1e0e29dc87c906513aa286487a825921ee25f487950f5943219141e98cad1eba419472790f4a1f33fc47158d710c8a0f4c6568cb30b1632dc5538b411a0a32646668e2b1ae219141e98cad1966162c7838a7720ca275450c8d5b1c5635c432283d3195a32cc2c58f0714ee32dc6828ab1155e416459a8c2919222b8456e906513aa425433a86dd12fa3b2486f8da921f225f486f86dd1d8e28642c58d3f1b2e352c638901f21dd43e665c90f91ae232dc558864507a632b4659858b1e0e2abc82c8b3514ee41946c5876b11322f245d18d71185232445708add0c8a335c2dd90790d7e0dc46758e77187234bc3f0900318e231cc32d8cbb175e28cc70750f99a9643545b983831d2543de2888a31145627547468cd7113543d64ea90f29def275477b8967148e1c0a879cbe711623732727ce2b1ae219141e98cad1966162c783909f195234147b49065212a1b744be8ec91c9e32e48798d4b21be2f246568ca902a228645d08f69192238ac6d4887117ce41bc638865b02ea381c3f08ceb18a543ce32283d3195a32cc2c58d051932429a727c97d1d1a1b7476381511432) (ReplayFast.packedGroup 6 0x305c8008ccf08322e8c5e68d0d1c1140a65ed8d61129e2b8456e8ab1155e40a47dd8a1717463efc704885509062e7c65186fb1c0e2f9c32d906f169540a66b98bdb192a393c7b68c9d20b633946588a47033e346c6cf8c2915c22b745588aaf1932272c4e18c67166a261c4ea902917462f3437d8cb9197e38227a7d009172a411282dcd61129e30a46488c93161e2c345708add15622abc5568aa70b16352c72e8d051fd6285c64c89cb1906270c6338f291e4e41bc5d18bcd166a416c5f78f4f18e134866598ce508ea2cca72ecc93155a2a9c2c58d4b204b40946828c991905438e7db809903fa310c86150e1979a37d2812cd61129e2c3c58690249c5b08dc2dd8c74a04b285c8124ffb95c62b7454a87a89c9f302c6b98c9d2026358440c8d25161e2c347278bfd09520f6c21e8ccf2002286c51f8dd7203a376451b8c210dae30745998e690c6e3c02727cf6d1a3635845878b0d15c22b745588aaf1c9e35cc2ca8f6d192a346c5878b0d1ff62fcc3c28fad1b3e404c16d8c851bfa10c417c80c5187a30e46538db3159e38b45708add17463372716d0091f1242fc6674e4f9cfe2cd45cf8e2f0d7e158424b905910aa32845f988eb15d63eb464289cb21e640245d18cdca1e735cc6c790131ac22c3c5868c15172a3e2466784331c4636d470f8a131e760b7464f8bc31f85272e6158aad154e402a6b0cd73161e2c346948c9ca1732bdc2cf4f89947e2e547c44c859ae6404c5878b0d181a170c3929009199e2e5451f8f3a9ff73db468d8c951ff60b6c6cf50d9909643627fdcae115ba3fec6504d8b942a0b748695055985642946488c88998b30b4661859c991b2f0c6468f1c95272a545498f012107420c6798f7695d336646378b3520b233cc83e4d739ae62ba47b68cc51a35366e5568d41154e3e2a6b8c99f1a83363c6a04d739ae635c47158d9b1ecf3d9c82a50659d4e19d27eec6751d4a1ba467b84df1fba0aac6835095942a281c51c8a3d1e6207ac6bd50a1942a3b32852cc5b1966352a7c9d0a51f2532de701888d1bf93e4e6668d051931422e50b8f6919222ef45e58c711ec20e948454d1f80b2347a802d071200a3fdc7c95071855e08ec7c9501994924062843c4e5210e352458590709b630cac6f04abd89522a5455e8db298c702646314da5944a36946d88f28a0cf17ec68e4fbd97063ef27d2c7731a512d3e2fd8b4e9e57288c4ea8b5d07e23cac7234c8d991a167a7b6cf6d1f4a2c3c8338cb70c8a0f4c6568cb30b16279c850909503fe29da84acf6d1f4a2c3c8338cb70c8a0f4c6568cb3212a33cc8328d8b1432275465685631a96321485c89cb1ac1362e66b9064a0bb2e0c82e4f6da0ce19141e98cad1f4a2c3c65b8cb30b163db46828c9921753db68328fa520ce19141e98cad161e32dc659909519e6162c4f390a114ee28644ea8cd71eda2fdc8338fa50c8a0f4c6568b0f196e279c659858b214229dc50c89ed1b164254679906513aa393c8794f6d995209642888f6d0d923b3c87950679ae238ac85790671c5a07fc53b4e2d943235c47158d9918de42bc82c8b3519e6415483289d520ce12f47168d63171e43845ae83f118b6438c56a8e5d16ae348486e8e531f6543866b88e2b20ce2a848309053192138b62b19066a0ef2f0c86ecc5b1685419e6b88e2b215e419c53b8cf321060ba47bb4ce188563de2833cd711c5633cc832906719c2286486e8d6320ee38b422d8d3518b63242716c51113aa2d5c36e897d1d9238b474950dd9ae238ac8418cf30c6a3dda833cd711c56366463790af20b22cd48418cf31eee41940a890671ae238ac8418cf31eee437431a8d62a0cf419c5e4863521ce358c3f090e098cb05746674fa59f4a19141e98cad1966162c6328e2b1ae23c1c77b81ff14ed35864ea897d07063a4a77bca191f4a3bdc63250b991622d662638dcc9def19141e98cad19662ab47158d71196e425483285631a96335c4ea8cad1dee272c642c8b1098e3db46e68ecf0d913bde5158cd714620e0c77b4e559caa3c7a7d7c68f1be9319663281ff1f4931966798fa515522aac6328fa520ae2864679909520aa41944ea8faf14522d7462d84bd0ac6358c1f890e320922d5c6908fb31cba394c5a14faf9f4a33cc550906118b63242632cb3520b230ac6328c889ca716ec7294e5d93aa286470a87930e3e2d945c48e5d1f5d438e5ae89d512fa438c86f8e9316fe2e24642851116862e8c7d98b59113216ec85c9090a113292452d83f49bb708b46ed4b5793aa2d5a77fca471cb5436e50b906e9a27042c12984df1c312b062548ac09f4b3e945e48d1321b619141e98cad1966162c7838eff0df642546798e2b20ca422406a894f17ce09d46b08d4b196e285c8378c29192231c432d81751aa60dc467587e10f0a3ac45fa8a051952144472490650c8a0f4c65690db212a33cc8448d131f4a2f9c1748d61196609d46a5858b1e0e3bfc5e48cb7129e285c8378c29192231c40ba8d5319d61f845028ca90a221bec715829716c238d46c588451e3e2dd485a8c269c9336a45d18e07180a10246ef5025a0122e2c7948da52049348e4c988bf1d0d281632283d3195a32cc2c58f071dfe253c50b906f196e30a46488c7102ea354c1b8865b140a1afa7d2d0db0c8a0f4c6568cb31a26419484490950b16253c32283d3195a))) (q (q (ReplayFast.packedGroup 6 0x3db468d8c951a4a2b8c56e8ab1155e367c2198dd3152a1934582855f04e21ccc7618ca71c4e36d404587251e0d374e73b90f3192a3db468d8d9f0866416c6928ab1155e32c4780858b1992341464c89cb1386319c59a89f71b021c9421e8dd305b636d45678c3493ef35cc5588c991396270c5578c6716c206fc59a89c1173a32746b082970eaa30a44fb8b0f161a2ab455385311a1a345468b8cb905da1eb41328e2d046e2d0460e8c7f188e333461082e7002617ec63c8b3308ea02ac0968db91bb62b5c69350f39ae639dc82d8c9d1ac21d542218d251c5630a45878b0d15c22b7c5588aaf155a2a9c8798bfd087a15fc3268f4f148e3b140cf8d191b52332466f8cb30b16341464c89cb1386319c59a89d51a1a0fd465c892b0c6e38b45a08c1d06e233346108cbd0bf602ac58f812d1bb62fd465a895d180534660cf8a471ac2110c24a89d507e93b165238d61088634946548cc9092a26bc4ea83f49e9f32547b68d1b1b3e35cc6068c9d1ac234945878b0d083240245238f4ea1e735cc73b905b192a3db464e8d1b1ac234945878b0d1b3e291c8798c0d0e4a10647a79008a1e73db464a8d1b1b3e39dc2198c0b192a3db468d8d9f1cee416c8798f6d192a28cc68d8d9f1cee416c5588aaf1ba636d45678b051d8a0b6c73f8d1905f20c3c5e983191c013b1682d8ab1155e30d473f8d1905f20c3c5e98dfaa1e743cc7628e77161e2ab457d8aff150e2a0c5408ebb1cee2c3c5868aad158e2b3c6d986b70026070c6978c971d562d546538eef0b3e388c13a8e1f1e362f3485e4ebb9b6a0b9c75e8ca31d7630f47608db3158a09d42cf8f1b177e42f2762cec5158e2b3c4c3906f05ce018c71f8e230f0a2c3c55686fb1b661adc64b8eab1d62167c32d895d1e360c9479a4ec59cee2c3c5568db505ce3aec61e8ec10f0a261c37d82751b663b14562865b1e36167a879cd731a8232746b088e315622abc5568aa71cfe2cd435f8561092e416471189cb182e3264682858b1966339466488db081214c424a90f31ba240ac8388fba9e9f2e5479d8f4f135e2eca783cb3b19cd41be3c28c3d0df636ca85ed0bd17d930d62ca87851bfa30d46d94dd395622abc17388691d8633546e94bb3999232a26e0cbc91e2128165b0800f14093c166b08b0f161a22f46d18fec940b2e5c41c8c269cef35cc73b9013199e32746b088191a4a2c3c5868a3f140a3c145fe867d200237046b98b0d161e32740868d3a9b8332a46e08b329e0b35cc5029013199e28fc82d8c9d1ac2253c6148c911a4a2c3c5868f051ae6404c6678a3f20b635846648bb31ae6281473b8a9520de404c6678c2915622abc244810d19ca162c6828c991972272c5e589c318ce2cd47838237188e004c3c28db2976706fc7c14f059952043459d8f3b16ea2f9c6d28275214928166b98d8f192a3db468d8d9f2026333c51f8e7720de416c6b08ab1155e12a42e18a0520de32547b68d1b1b3e170c2ca8e7709520b6c6fe8431187a2a543c28db2940b39fc59a8edb0d7e416405a89cb193234142c58cb319922e745028f3b0912392664f8bcb0cbe3c42502cae315ba2fcc4d78cf49a8f2f2c6a34dd38b2a33f616d8dfc9cef35cc64a8f6d1a36367c8098ccf147e28cc837905b193a35842218d2518522c3c58690011c06162c6828e4f19722f2c45f8e77167633f40868d81195216dc4ea8cc9092a0fd267ecd73161a2c3c64e90011436358440c8d251bae34ec2db8d809c9f28fc50d8819027a12246e482611e61380e6b98b0d161e32748008a1b1ac220646598cb1199216dc80c901d1fd939de6148ab1155e326465c89cb1f86197c4e18c670d7e31fc59a8e7708620b6c5e98e02a0df35cc64e8b0f161a40247d3cd732026333c50d8c9d1ac220645878b0d16ce28fc7c4885b1f4e286c6b0881917221a2c6e482d71392396a7d3cc1d18423bde2e083cd1b9130fe2ca8785187e33d282dcd73193a404c6b08819161e2c345718ae115ba416c77b90091f4e3bdc837905b152a393c5718ae115ba19345828ce717e6328467e87a89f4f333c51f8f8910b62fcc1c18ca110aa286c76f8cf517fa20f46eb4ce79ae62c3c5868c9d20122e546b08ce7181a410c3c286fb18ed339e6b98b050c9a2c3c5868c951eda32748048d1b1b3e339c582864d172a2a5464a8f6d1a36367c8098d6118522b8c56e82e70ac231fc622855f1f7e410c67282dd0b16341465c87eb046e31d2673c4331b693bde82d8c951eda346c6cf8ae115ba2f6c77b8ce710aa041c63d8eed179a3e9a673cba31c113bde5e68ef718722b845ed8add1746382277bc515192a3db45ed8d1b1b3e3bdc5788ce7092e2c3c5868dd29def125c28a8bdb161e2c346e98df49e0f30a46068489021a33942c58d0514fe32e27d9cce715e237d265fcd73193a2c3c5868d3a9ba709d42e98dd2a0df35cc82d8e4f193a404c5878b0d15c22b745588aaf166a2e7c76d905910aa02d44e58ca119322fcc682858b19ca3efc8048bdb174638227d3c4190c9a2c147d38e0c9f7f35cc54a8d6115c62b745ca8f890f32333c821864d160a157a82dc27520b53436359813d142a18947928b7516e63cec814ca0f1c8d3d3e0cf9042a0b735cc7278c9d1ac22c3c586905b19ca32c40cf8f4f1ae632547b68c9d1a36367c8098b0f161a2b8456e8bdb2052) (ReplayFast.packedGroup 6 0x32e44c384330832305464e8d61027a32446928d8119620b6c2c58d9718e23fc43c589f71c4535de6bb87329c07349458fcb1f180a358414b81291ba6332258fc63d195127de75a81fc99bf1e1420c82371f1a31fc62382e7002642fa82dcd73192a3db468d8d9f202641646678c7721e634945fe843d0afe193482d8d73146a28e464c8c05193a337c6b082971a4a374c4fb4cdf825235843aa84431a4a38ac5878b0d155a2a9c6648da919be3c044ea83f5125618dc0258b41183a32d46668c21045a2c7a82dcca920b6360287bcc951a36367c20c8ab11932272c4e18aaf18ce2cd46b08d25185243dc6b0813d1e4a30fc5b98a0f147a391a87bccb9046e2f2c3f58f1518fe311c17380130c7a04a459d90f71c922e7432690431b0227de4fb8f00a1ef2ac44e589c3155e319c59a8c051ac203546928b3b199232a47248bfd1bc139263c290bf9b662b3c85f4c3f96ca04f47928f3116ea2dbc0f58f3b1392396a82ccd7318ee32746b08c29161e2c3482c8cb92002393a82ccd73193a41645218c3ea0b335cc5868b0f193a40045588c771932272c4e18aaf18ce2cd411b90590f0a16ec69d8e4917fa186c87b8e031ae62ac463b8c991396270c5578c67166a41645868b0f193a400469d8e4917fa186c87b85bb0f0a08dc6088ae315be2ab48758db3152a2a4c8718b331cba042c7b18c551c31380e6728e031cba004c6238f56a1ef1e1411b8d2515c62b7c7c68371188e310c0098e0318923c0487b8b329c93286c6b08819147e375a701cd61103234946c08ca9152a36cc5fe867d18d63e9e36b8b32a0b335cc5588c771932272c4e18aaf18ce2cd48798c05193a358440c88e31a4a30a45878b0d021a416454a885b201240043c28489197208dc6248f8d1952311c5f380131b662ff433e8a1b1be22ccc36b876718463fb282ccd73021a327469290591ae62c345878c9d21e630447d3863d201141666c08a43187f2c34587900114362d946b0881913aa16dc7d5901d05ae308472d8b91183931de6b990f3193a404c5878b0d1a0a162c63b8ccf187e32c45219059021a33947d390090ad2380a82ccd73202631dc6678d050b1630fc64e8b0f161a4004871cd732026333c6588a431436358440c85b71bad30fe6b98c951a0a162c6598c3f21c6332454a8f6d202631dc66790f3180a327468d8d6110320a5c5878b0d15c62b7c51f8b9d1b3e299c67281bf1f123cec6429009091241642ca8b611a2a1eb43c28a1b183a36cc61086b7203a310c30d8d13166541666c78ab1155e39fc59a86bf20b239244e54a67973a28fc4088cbf821a3cea61fcd73202631dc6678d050b1632745878b0d095233940868d3aa1c735cc871901318ee333c8798c05193a35841b98819161e2c345718add15622abc8008c3f1ae6404c63b8ccf1a0a162c879856919ca043465f4c3fa01230fc76d80b519ea16dc6d18c1d10b6299c6104fbf8d663e2261fcd73152a404c63b8ccf1a0a162c6b08ae315ba3e243598383187e3392871cd73202631dc66790f3193a35845878b0d17e63e24094900898ef35cc5578ab118ee3b6c05a90e30c9a2c147fd8a9515c62b742af8b3520b239fc2b08e2f1a0a162c65990f3180a32745878b0d1f7e35cc6a08b051a0a162c6598c051eda327468d8aad154e305473b8dab1b6a305c8158fbb20e23f94664806f08662baa7dfd0091e0a3efc6648be71fc93efe5f990f32026051c7df8ce49fcb35046b088e3161e2c345568aa7092a406471a8c1d18c230847d18f08a1c735cc5578ab118ee39fc38a8d050b1632cc8798c9d161e2c3465890e31fca2ccc68c8d170c7a402268ccd731a0a162c6728cb315622abc63b8e7f0e2a438c7f28b3319622cd482c90f3193a2c3c58684091a3210246568c051ac2238c5878b0d1e0a368c60e8c210ece309c6a08409180a35844718755155a2a9c09687671bda24ac7834c27984e37b268cd0090252346268bc543180a35844718b0f161a3c146d18c1d18421d9c6f6849510e23322837c7711e39309e24a8cc89fcb026486150e39ae63504682858b19622abc5588c77166a41646598cad21e6301464e8d6111c61d545878b0d155a2a9c5fe843d0afe339459990e31a0a162c659843d19ca2ff465890f302523462871d0091e0a368c60e8c21025a1d9c6f6849512563324783cc611e1205840558ddb1969346668c8cc898ef35cc682858b196643cc64e8c77087a19346728cb1204735842888c05052e2c3c5868a471ba6332409490090f32408a63bcf6d192a34142c58d1b15c62b7463b8cd71ae634142c58cb321e632746b08297161e2c347838d7313aa2d94682858b196643cc6028c9d1ac20a5c60a90e3182e40ac7dd8fe516ea2dcc0948cc9001e309a871cf6d1a36325473b90e3159e367c2198e2320de0b9a871cf6d1a3632cc73b90f321c62ccc2a1905a9e0f40245028cc9172a0e0c821879910e2339263bccb10f0a2a545828c770abe1654318873319ca329c7838ae51b3d3c1e5828f6d1a36350c359843319ce39dc6da4dd387062d8424a8b9d1a29416e4ea8d610886291c1c183f5092a04a46644e77992a39da7f2ca17171e35844a78b0f161a317c7908c21020a3f9460e4e778832367a7f8c58b1a0a32646b0894f192630a45568aa7182e40ac6a58c831fe143ce8798e7720b6)) (q (ReplayFast.packedGroup 6 0x36d27f0ccb111622f9c6844cf999f233927f8cab11396270c5578c67166a0b6c6b08c8502a237f2819cae315ba2fcc1c18cf4a04735cc64e8b0f161a408c63b8d6119ce40ca811d009142a408a782c24f1e393dfe5ca82dd07063cea650cca11991339e51c8a3d19cd40ce8798c951eda346c6b09033181a3dfc4e58c991a0a162c6868d9f0b863392877cbcd15c22b745d190ef19b940ce64a8f6d1a36367c8798d61027a40cc6b98f05182a327480984890c4a333c19287dd1fe232cc6728fe113aa43cc6b08aad154e391c61b8faf09063afc6f950339a1a3dfc4e58c991a0a162c672903316ea282c09e8e4716f62dcc79d8a0d1e49282e5058f24a1a7285486950339ae632547b68d1b1b3e404c6b090431e763f8451f8cce9eff358453b8f7f139a40ca7f0ccb108662c1409d8cfd1b693c168798d611e0a29dc50f89cd1fc228e47238b7716e628d481f4fe19ae62f347828fe121e629dc4e68a1f1562270c5578c67166a3db48098d1b1ac204f43748d2515c22b747bf8f3116e62e145c48be91c8e2fcc0df9093179a3db468d8c291922054469f8ae115ba416a69fccc9196642942c58c710cb634fc0038ebd1946381c5d6824f197534fe64a90251b3d424e6548cc917b632840838eed1bea2f9c73b90931b993ebe5708add16c62d847048cc8986f35845ed8cc916c206fc723505b97b632840838eed1bea3ecc3478aea9fc343cc53b89cd1ac218947bf8b730d66391a782c9cb193234142c58f051ae6272c64c90131ac204f450a8fe1199e122482d8c37179a3db468d8c951f5e05446cf85c3204a0b6c69f4c3796962e147924f059e0a339269fcd3f0d79416e6b98c9d1ac220645878b0d17fa28fc8008dd69fc334142c58cb31eda3f847b68d1b192a39dc82d8d9e9fc332c47f08bfd13aa2f3468d8d61088632545708add0706291c6cf83f5092a33245ed8ba31f6630dc66e4fe19eda346c73b8c951b3e33f42198e2296772f645808fb8a0b704ec5828ab1155e33f47128af715f2354435e8cc7173e05446fe4cfd95622abc17388691d8633540a88cfca19f35cc64e8b0f161a433a7d7cab1155e39fc28a8e2f204a2bac5ec8faea04b1e2c2e18d5098ef35cc64e8b0f161a31dc804902520b62dcc59d8c991a0a162c31e8f0519c92cee8798d611a4a272c31e8a770252273459d8e46a0b735cc6c78b0f161a327463b9009185232e464f8d050b1632cc6b0812919923e0482d4f059a1a3582812d0251e0a358409e8a151e493c166b98d8f204a2c3c5868c9d18ee402460290f31ac203546148cb9193e34144e5858b14ee32cc82d88b11e0a33942b48fe09eff358409e8a77143e3c92782c5111bc140966b98d8f161e2c3464e8c77201243cc8128f051ae6363c5878b0d193a31dc8048d611932327c682858b196628e43128ce50ad233244e68f7ea04b29dc4e58c99193e34142c586250c7a3392782cd73161e2c3464e8c77201235846148f05139a358450f8a39146a391c5bb903e9e0b32e4682858b1966416c7c08129199131de6c78c0521e6358414b8c771a0a162c6598f0516e62e3464f89cb14ee273482d8a05199221c47eb8ce49e0b363c6028c771a0a162c7828d73180a409464e4f05993e416c5ca8d73196632b46028c9d1ac20dcc14b8b0f161a28146d18f05199230746f28c210c66058465a5059961e2c3445e898f1fd9408e5c68d61027a0b74792505b99622ac44e18aaf1396319c59a90f314ee32cc8098aad154e33e46728bfb215a342650c89cd1ac21ba46e64bfb9ae61a044898ccf1666094c5fd8b051a1133e650c89cd1ac21ba45568aa70fd2356c67c8dcc9fc33f846644c779ae632746149025197143ce6b98c9d18522c3c58690f3180a31dc82d9009204635cc64a8f6d202641646678ab118ee32644e589c3155e319c59a8d1b046e43dc72e843d1ff61afc63f8c4705ce004c7248c9515ca367a724ce491d0d3fee6b98c951eda404c82c8ccf21ee2ac463b8c991396270c5578c671c5a2cd2811ccb9204b2e346b08373161e2c345ca82dd1c22379c5308c21183a2964673ca15187d39766b98c951eda404c82c8ccf21ee2ac463b8c991396270c5578c67166a08dc6e086bf188a39745828ce69cbb09d46b9905b21e6327472e902519ca408c65850259ae632746148c91155a2a9c65990a50b1640926e5c37301aa1e643598dcb1aba2fd47fd50f79a3609946cf4ffb98263ad2673cd7320b6404c82c8ccf156231dc64c89cb13862abc6338b350c9a339c5f98ffaa0b735cc7b6901320b2333c63b90f31852416c87b8b1f1ae63db48798c77192a404c82c8ccf20b643dc5058a0d1a36367c20c8ab11932272c4e18aaf18ce2cd4692823717961fac31e8c7519d631fc623800b0d7a0b9c0098c931ac21acc79d8b7b1c8d324e6728c93070639243268d809927162c50684191ac2193c6148c9119263cec5b68b751702285c3e484b11a960c9478e8df718e6304c59e4b1f942a32e282dcd73192a3db468d8d9f202641646678ab118ee32644e589c3155e319c59a8c2920b62c7c3128cdf19712c7e6b9905b192a3db48099059199e346c6cf841921e62b8c56e8b1f152a2c14701855f086635da58fd05b192a3db468d8d9f21e6349458f8d73185231dc5588c991396270c5578c67166a404c82c8ccf19be) (ReplayFast.packedGroup 6 0x286480d90131ac21ba46928ccf17ce342481c81731b01325680d9023178643cc867858b1a0a32644e58a771eda325469290f721462c1443487e912263e84654501b9ae6408c5e18ab1219e162c6828c991396270c5578c67166a13148798a772026349480d90cf0b16341464c90f3139629dc5fe8be71a11406e80d90cf0b16341464c90f3139629dc85688b11a11406e80d90ad1ec63c0468483710d02244c6218ccf1666430e12990c2a19f35cc86789d5193a35845878b0d186e40247eb8cb31ac2433c7c08cc910e235cc6a090231562366c55790f31852270c6bf8b35098a2c3c5868c9d186e40246598d61219e275453b89cb193232b43278aad154e2d8c1c190ce96c7391c5b18b6b16e62d746308bc91e1235d487390229aeb1f847038be30cb625745a58cb50e6a35d27ebcce50a223f5c5bd90449aeb1e0c6ba4c379966358486790f318523e0466489d51562366c55789c31afe2cd48118c3721de2f2c4ea8d6115c22b747eb8b63113204a46518e08a1df339441f8569098a2f2c5708add174643bc66e8a8510aa33ac7894ca390aa120c6758ca31c0e2a1483c50cf9ae632748098b0f161a433c6729059199e043469d50599562366c55790f31852270c6bf8b35204616ec83c8d7318fe0b9c64a8cb1160a3db481190f7219e33945588d9b155e43cc61489c31afe2cd42dd8c9d161e2c3482c8d7318fe0b9c64a8cb1160a3db481190f721e630a453b8c9d1a36305480284331b3d40166a089cb193235844a78aad154e40147105059a01241643048dcb17fa3edc6904dcb9a3632546e584331b3d372e1b88d1b1ac232546e58d9ea00b305c81590051f75433e6b98ab11b362abc8798c29138635fc59a90230b7632546588f6d2026346c26290cf1ae62ac46cd8aaf21e630a44e18d7f166a408c2dd8cb114ee272c64c8cb3193a358440c8b0f161a2b8c56f8a1b17ce344c6b99023193a35844a78b0f161a2dfc5e18da51f75344e84883711886344c59986d72002186c51f8dd8a19f333c87b8c7518fe0b9c8674c29943230a434089cd17ce35843748dcc98532f9c6b98c951eda404c66790231852326450c8c77182e3fac851886921ee327468d8d6106e63e1c7dd902b219228646b086e913a222c46e650c9996243246b98c2919323e1c7dd8c951eda404c6679023143231dc60b8feb21ee35843748ab1155e3f5412786bf06e233ac73f8d2f0fc22264835865b139a2eb47038dcd196232cc80987e917f63392864cb4b170e433c6728609172a1e6470850cf960a325409d8db50866367a7c3cd73192a3db48098ccf204630a464c8a1918ee305c7f590a310d243dc6598c9d1ac2253c3748b0f161a2e3c7948f2716e203ec6108c1d1f0e32c486788bb160a283c6e28bfd12263e867db8b329fd735844a78b7f17863eec2638f2898ef35cc6b0894f1eda32546148c9918ee3eec2638a19161a32745878feb1e522dfc851886916e23c9c5c7902321ee1ba407d8c21183a3e1c65890cf1176278c7d08a0f1a42371263bcc951eda408c87b8a19196635843748bc3214626ac12b88691e3a2f9c63b89d11162432456a8dc519ca2ccc5ef805f218531de658877119f32c147105039939a0cdc6e650c984b2358437489d11b99428e64a8f6d204643dc5588aaf188e29fc76d50cf9ac204144e68e5a98532f9c6b98c292026433c6678cb3214634245fe8a19139a35843748ae315ba2ab455390c91c2a18c45ef88c31886430c59950ad955a2a9c85650a3916227346b086e914323732614ccb117ce22c468450cfa19e2ac44e589c3155e319c59a8cb320462b8c56f8add17ce30a45fe833702e6026c6728b33098a16ec68981710e2a095c63f8c45214530a651389cd1ac21ba46e650cf996205cc5f38d08a047363c6b990f32026408c64f89cb14ee433c6678a2718522ff44e68d610dd22ab45538dcd1402333437f8b409853363c6b99013219e333c8118c9f139643cc53b89cd185232e4682858b1ac21ba45568aa72072363c6b98b0f161a3db464e8cf9201230a48118cb91a0a162c6598c9f139643cc53b8c771fe140e6672903918d2391c6668b5d16813fc66b98ab11396270c5578c67139a30dc59a8c95193a346c5708add1b3e170c7f88bf3037e357c664904105f13fc64e68d611c8e3fc461d8faea19f363c8118c9f139643cc53b8a191b1e408c64f89cb185232e4682858b21e629dc8678d8f1ae640cc7b68d1b161e2c3464e8cf9201230a48118cb91a0a162c6598e771562327c4e589c3155e319c8798a77139a2cd463b8c371fc233bc6b0871504ae30e466a8faf218e357a677ccef192a2b8c56f810b1c3a031c6cf4cef92262cca867cce50fd23f82819cd8f2046327c4e590f314ee2ff47f08d8f2046327c4e590f3143229da7f0c9cd1ac21ba45f38dcca073408c6148cb91a0a162c6598c7715c62b8456e8bf30a220da46588cc9207233d267ccd8f2046327c4e590f314ee30a465c8d050b1633e46c79023193e272c8798a77185232e4682858b1fc2363c6b990f32046327c4e58a77202640cc09d8ccf10b6433a819cd731b1e32547b68d1b1b3e408c64f8c29197234142c58cb318ee32745708add206602d466a8cef1fe22fcc0df8ca0a06735cc64a8f6d1a36367c63b8c9d202635848198f89190a333c67e8b050866))))) (q (q (q (q (ReplayFast.packedGroup 6 0x326464e8fef1906317c769809320ce341c7a68bf90ece2cac2af50678132046462649eba05a366c1e98cad14ba3c043268b05152a43545fb8a171c5632cc2c58d05193232747f789eb205a366c1e98cad1966162c6828c9903fe402a4f5d0f1190627ac6b0906701f6301c58b85ff1e4e32946d48ed31e9a14c40498dd0a0cf40b46cd83d3195a32cc2c58d051932320c7c78c9d1fde285c2728d6101f63c9c3dc8ed31dea024c8338b8b1b4e352453786bea0cf35846cd83d3195a3c045828bf71c5632742729067160a32742728e79188a29bc2af8d4917f218247db8c0d172a3842833c51520ce301430485311a9236a487b8bdb0e0e4382833ce2b1b360f4c8338fb71a0e3d347f449eb993a3fbc2728d29050236d487b8d4917163ca44f58ef50f7127ae64e84e51a5230741408db5181a43dc6a4860913d5419e64e84e5181a43dc6a48b951c2129768168d9918de42bc5dc50d5a05a285c67b8d9b07a632b4659858b1a0a326464e84e5154a2a8c4f9909f1cfe296c61586bf108a322486a8ccf1b4e2ba460690f71a92421c79081330f723b4c77a809314ba22945ca8e1094bb3dbc15786091ba237c47088a5d20cd43560868c9d1662285c86a83011dfa138c76d50d5a05a366c1e98cad1966162c6828c9913e6296c4228a1717ce3c9a76dca3f1bad2ba68168d9b07a632b45748f01213e30ac6448aa5154639fc35f8cb30b16341464c89f314b63b6c59a8a171e1634ac64e84e51b4e2b745fe864d1fc61dac86a8d3d1ff12b764348cf72182330a761caa515463b0a570d02d15562aa47614fa58e0e3e92877cc11193a020c6324d758dfe1dac6654b639ffe2ab2614c793147a396a6cdccf71ede3f724f0ccb9191230ac4f0909f20c13e068168cb29faf402c53b4c37991e2d245534b01999e2c045a48aa6961b2aa45518c9b9936402a587c6a902e2277c70d50ad94aa34a464e49e1997227846448aab155230ac5dc4fa1a05a1afc1b88e831a5e2a3c80d8e7e94b73d4484f8b41199a43c65558aa917713ffe09e8f6f1ffe43c443f4d8d9b1a29fa7ffcfff1af21ee407d8a1717ce3c9a7ffc13d1ede35e43dc887f1a3a3ffc52d80bd192a2f9c7fb4fff97ce04f46bc87b91ede21fc7ff8c9521e23fda851cc89185629da72bc9cd14ed3ffe50b813d1ede21fc68e8c9d1af23be411d8fef1ffe2dd45b98e6d141e395a87bccf70832330a52bcb7514ae3c8264ac13d1ede270443f89c31d4d404e1218bd7179a0bcc7d950c3929238926b0cb0b19f63272692cd5b14ed342662b8c74949b29346d18cf71fb9408e5158a3109913fb68088a4f949a293c7f64c678866261c76e4d5f980a20e46af82a319912abe50f82dd171a3c9287ac59521e93eb6581815d1b552a7e42a829f153d346e68d8fad165a3d847ee4d678546359a662c9e713da331259dc4331d122c0c0ae8e20965f365c6384f47930e0b6c77450e59132439256cc9ed15b1361e5f88c111b0d33865268ce09ef329347bc4d89943630446c44ca586663292839c9cd20e541165ca819f2089417650b905ca0772f2481d49dd93ba3d1a7a1c9dd1e853cfe54e8f3e93bf2a444ef4bf995222fe25ffca2f17fd367e68d8b2f1b3d330e68d8cc31b3d2c06597859c9443330c2ce4d4f9226353a756cbc11d59369e6828da6a07f285481f4a7b944229ea7dcc7071f713dd65118f749957017c6554a758c3629d280eca1b2039356e50c8d5aa073289c81c504993a2412256ac9d115a93e165248f84a0430e5c810501787e2405a7bdca411ef53ef650b8fbc94df1c1c5374f99943a3e624f7cbf113dd3896816863d0ee6389458082811c4615844348e87195e2c8a712d02d179a18f43b98ab11c4a2cec6a14b238a8a3542712c77303fa06947128b231aa12ac63b989370a8a389463e8d50a07b40f4703500ba01630aa80dca9b153a32ea4e5caa70b3a30946614f6d93c241846828cb893c327846828cb91a69346e68d8f6d205b2f9c81650f38a6e3daa6b8cb8b02fa317a7eacbbd1fa9327e63d8ceb160a388441b8f0e9f172e2c7904f6b92c2370277fcb671dfd3f464798c209bdb12546f64cc59e123182525cd2d0ee61c1c5254f7f948e3dfa7dccbd716063ee2808d05120223312616d051185a33147e88f6b19ed3f768288cc49ae73f746b94c5da0a2317256dcadb1ae535066a08f8a9f9341447e44ccf999e35ca7b7cf6f1ae52ace8288ab29c6741447194eb3a0a23aca784cd411e11363e6c78c9e962341445884e41a0a23902722d0511c89390e8288e429d6f414475b4e89a0a23a2271bd0511c6d34c66b88d309d0341447404aa7a0a230b264ecc9d1ae5433e82884d8955b2e2450e8f2498cb35cc67b8c651a5140ae6b98c9d2056333c8078b2ca0a341445564c4b935e312a556caad219e162c6828c99154e43cc4e5901b1562270c5578c67166a408c2dd907919d6040c6058df2a03743cc867858b1a0a32644e58a7720362ff45f38d08a037406c8118ab1219e162c6828c991396270c5578c67166a43cc53b8d251ac2430c6b990cf0b16341464c89cb21e629dc8098c950d02333a861cbe7219e162c6828c99139643cc6848a769ac316ec83c83711886358486190f717ce342287bd0f701fe0b346c050f7966632a412c8f009ac335cc87990cf0b16341464c89cb14ee) (ReplayFast.packedGroup 6 0x9d45b88cfb199e1a042728c9d17e2352450c8be7178a366c1e98cad1966162c6828d6109e23b6c6298ceb1b7e278484d8fc31985314e816909f04ea2dc450c8cf719f6333c3408d6109e23b6c77e82c500fa35e42728c9d17e235245eb85a11b360f4c6568a5d1e022c245f38563194632445e28e2b1966162c682800b0d7a3cdc78e8c070bfe093c5328da9165e301429889e11bea20fc6544ad19a5230743058fc7072e002c76d8ceb1b7e278484d8fc319853b4631e8df498cb32742728bd705ba3522700ce01001542363b88393211a38827a2cc9d0c1616846944dbf8b363b3c03e8d7914323cc438f8dbea13733dc45f8cc299f7139464e8bf11a92427c13a8b7114322f9c5e28d9b07a632b452e8f011c562c1487790f71a6e34a467d8bd71c021af479b8df71bea301c2ff8777180a18f46d48da11952038c3f4909b1bde283c30a90d510223d12700d0ef160a33dc63d8e210866330a69bc2811f8e34dc7104bf1a05a427c13a8b7119ee2f9c2b18ca319222f146cd83d3195a32cc2c58c9d09ca2fc46398c71172a330c3418e01205a33dc6cd83d3195a32cc2c58563194632445f88c7119861a0c5ca8c73213e09d45b88a1917ce34145e28ad314ba3c047b78a55215a22f45848c650d020f346358a3f11f2166c7688f411d9e2abc5f989e1174e2b44341800b135633ac6ce8fd518a62bc43488e1295a33c7458b8ad114323e5c7724ad184d2406c7198a8f15222a2c568873303f531963418cf70ac62f1464e8ccf18ca10cc78e800b13560d947718d9d1832406c7594e019ac233ec60e8197131e38048168a451432366c1e98cad1966162c6828c990d02375c47c859b1d2e3b3c05e8ff914b5380666790ef1e3a002c4d58ee31b3a306480d8b9e98371abc5738d3995322a747424bf1a05a33dc5f88ccf21de366c1e98cad14ba3c045828b87178a32cc2c58d05172a330c2198d39117a24946fc88831df2434c4f082651a7b3f0c62b8e209a73366c1e98cad14ba3c0467b8bf1199e2c145c3909f04ea2dc45f38bc51c5632742728d6119f6307469c898f17fa04ec1998ca91a0e18243cf8e111b7e3b3c2554bf1a05a2e1c60a909f04ea2dc450c8cf714ba38ac6cd83d3195a32cc2c58d05193a409c3408edb00fa35e477a90d313c2330c5ca88b31bf23844609861f124a18246d08cfb1952121c0cb8b2b211e3b7e63f8e3e9dcb3b9476f81fb0d8a177c5fc50d59b360f4c64e84e5172a2e746a481291b5133e667c8cce950b04ec86050b9935636740058ee3049e1a0c85c8b46a13f40b46cd83d3195a2ba484f863520a92ba68168d9b07a632b4659858b1a0a2ba44f08a850d7e43545528aa31cfd43568168d9b07a632b452e8cb30b16341457489e121aa32a44b0902d1b360f4c6568a5d1e0233dc659858b1a0a2ba44f08a8518fe0b9c833843119d6040c35f8fd321aa32a45958a1717e238ac64e84e51a7a40b46cd83d3195a29747808cb30b16341457489e1150a419c35f8c1b1922311c0098ceb0fc20dc46978fd321aa32a471584a9152a36cc546852f08ca3acc8168a9b1532366c1e98cad1966162c64e84e51792406c7038c71180a18f44b8887117063ef46a48da11b521ee45cb87351dea379269ecb711a7a38046d48f9d15b6341c6748c050c7a35245c58b971e521ee477a8e1110b6330c8608cce99d333dc6748cc295b7244c3cf8adb1a7a36fa56dd02d1a7a366c1e98cad1966162c682906719321b747648ff714b6273c6ca4f9d9a7a366c1e98cad14ba3c0467b906721aa32a471589c11ede2ff409d84df199e341c3cf8f9d0b36190c56d8d271a9e19d27ced02d1a7a285c6cd83d3195a32cc2c58d0519323b3c7698dc51fee273c52d4e01854621c46f988811c013cf676b8f3c95d340b45c48a5d1b360f4c65690d51952285c7ff8f0119ee32cc2c58d05193232742728aad1b2e3c8c6618c0d09122fa405082dd199e35245748b05027610cc86082e70ac221a45708e79188a306c8058f9d192229dc6388a9517821e2c76e885917f2219c0798fb9156234a2542ca5d1b360f4c65690d519522cac5428bc91f852a1667b8cc299bb2cac67b8c751166330a761d02d1d85328e6448f8f1856427a69ed02d1b360f4c6568cb30b16341464c845b21c30fc452d4b2b99ee27ae0c08cc2a1ab40b46cd83d3195a32cc2c58d05193243544f58b711656296c87083011aca435a7f4c2651985438622d90671fed2cae86a89eb16e20fc4796908587e2273c64e90851fde365281accc30a8a34a26cac97d0cea285c5c78f6f1e523c9c6ca90349e5b0c046b29084a0cf3fbc64e4b71a05a366c1e98cad1966162c6828c991e1634ac53b8fd7161a3f8e5558fe3166927ae67b89eb199e04345b88cf713d6333c086830120ce29045cc86b31b8d419e67b89eb199e285c64e8b31021a0c0477e81331ede34741e68a3f1b912dc65f3902d193a2cc450b8b8f1b360f4c6568cb30b16341464c84e51e523fdc7938b7516e2296c082817b01f6358460e8a411b9223e474b89ff1af5317e1578ff693d740b46cd83d3195a29747808a9521aa2fdc659858b193a1394582864d13d60b9c2b08c7f187a2b8473c8c451cfa306c6d38c5f1816419c5fc88670abe12dc7964c5f9ac240b46cd83d3195a3c043268b05152a38ac659858b1a0a)) (q (ReplayFast.packedGroup 6 0x229c7758b691c2640f43c590d51a922abc5c68ef91cc13e7e44c8f9ea1f32ef4574833919ee1314848837120c6330a66ec9f51922332c5ae89d31b360f4c6568f011c56337465490f915d212f46cd83d3195a32a471584030b76226483c83711d6207fc8278a76a1f32d0c35990f8a09f2ba46cd83d319ee330c05186b31a0e3a4c4be904e9f3708dc1328c4d186730cc7164abd898a31d266ecae913ea33dc6488ccb13a6100c6cd83d3193a13940a884bd19ba30345958b4321a604e46bc805719860b6c83185c30e4a1adc3da8d49199e2af45ca8a3f14ee3d048258bf3037e3e6c6ff4cdd95d212f40a889f519ee32446658b5d13a6100c6cd83d319860b6c83186b706e21ed466e8abd168629dc50a8b851d9a43e48258bf31b6d419e09d8b05050236d2840c4e5193a42046a48b8b210e419c5b88a17171e27d44e189c11ede2f9c7948133094a1ee47538ef513a62d7474a8f4316ba2d946b08b9516f93d0e05e8c1c96fb2df46fc89251e85420667b8b711c0242046678b8f142e2ba42dd906721362f2c53f8371188e004c64e8b3121a22b146b083cd01f62f4464b8c81174e27d46cd83d3195a28fc6c38dc916ea23e45ad8f4114121acc71c89d91e052b168168c9715d2100c4fa8cf71b360f4c64e84e51a52307402c8a410b3e2b145048b5b1db637245fe86d71986151475a8a81014636cc6838e2b20ad2d6e5b289c313823dbc30288f91d4e274c6bd50d199ee32748688687181e2dc4700906717962ba484d8a7f06e2325c67b9081199e320464e8b31188e2e9c50b8d9b07a632b45e88d611c7203ec4ec8f0316b60c0477e84e31db54346694819719852d6e50b8be71e4d276681689d919ee32745b88e012102333c5988a171b360f4c6568a9516b632a482b4b5b942e27d44e189c11ede1acc5ad833721a239345ae8e4a96b740b464e8b31142e366c1e98cad1966162c6828c9914ee3e545ae8be71e4e2d6c1804c81993a2cc457485bb142e2e3c20189f516ca270c4e08f6f14262b1c55f859f181e372430288f90b363a9c76989d31af604145f38f26a0af3ec482b508195d2426c5e58a7f06e2325c2dd8403193a36545638b031a3e34a26cacfa515d2426c5e58a7f18fe0b9c67b8e210866330a833d02d16e238045748d9b07a632b467b8c9d09ca30348338c9118b633cc7808ca9021a333c58287991a923e4463f82e71f4a38842198cc2a0cf2dc44fa8d9b07a632b46448ccb20ce32a44e98c2b142e32747f7823b1b2a07fc8408a76a0cf2dc48168c891856285c0ff8a7720ce3ec27d2cfa51939380681689f51c02320484f8ccb215227d484f8ccb210a366c1e98cad19523cb40ff8a76a15333cc85490dc990340b450b8d9b07a632b4659858b1a0a32046158c89155a32e2640d02d1c02285c6cd83d3195a32cc2c58d05190233cc6548aad197227d46658f2d03fe29da640ca171ffe43745c48f24a13f40b46cd83d3195a32cc2c58d05192232e462d8625195233ca842d02d1b360f4c6568cb30b16341461590af191232a43128cb89e5b0fc47969084955b3ffc5c48f249c0338048168fff13ea366c1e98cad1966162c6828aad19722d0c6448ccb18b633cc7158f01047632747f78ae913a630ac50b840319ee427c6cd83d319ee2ff409d84a9199e29dc76d8c812095427e84f8c2b1f7236544e98a17171e2d9470a879311763c9c1808a3f14213ee60ff8a76a13f333c0a884bd19860b6c4c38725213d389687b8c9d179a18f47128fb91a5136564e98d949c0340b44fa8cf71b360f4c6568cb30b16341464e8e01205a27d46cd83d3195a42348168cf70912333c6068fff13ea2ba464e84e50276365c64f902d19ee1224667813b1712303450b8fff15d2366c1e98cad1966162c64e84e51e46365c66182dd05b643046a4856110d2335463380a11ace15143c58da91a5231c45b08a6f1922301c665823b13a6395264fccc31c560b7416d90c119e635244348c870f16319a846cf0119e6316c64890a91995380665c8b431912332c62d8c2b13a633cc7158f011c0204ec2548ccf14ee2cc41f88d95209538065748cf702a238046614d958dba3b246ca4e0195d20b6c606840319ee327427284bd20c607f43da90c11bfa333c31e885b1a91427e8608ca71c6142a65ae89d31712285c7ff8b8f16ca3c8c0f58a35147242a25b8d02d15d229cc5388cf71b360f4c6568cb30b16420c7c78e331e02324463d90a5142e2dc484f8ae914e229cc7198ceb0b7641e284fcf6d213e12246678625195204ec8608cc296e340b450b8ae914e229cc7198ceb1b360f4c6568cb30b16303484f8f6d0b7641e284fcfff17123c92574d02d1b360f4c6568ae9213e2dc48529055192243c47c74c1b89e237225d4cba918352dc68168d9b07a632b452e8f0119ee32cc2c58d05193a2f145b88c0d1c0230345e28d9b07a632b47808cf7211a30345e28d9b07a632b467b8c9d09ca043442d8ca91a92258431e8dc119d6002c35e8cc31e8a3f1c7d98bd71a5142366678b0521de423478e8c9f001538064f08489199e2c148778d371a52380478e87711c4221a46578c65181a366c1e98cad193a139431282dd19523b446a44b71a05a427c13a8b71143233dc5f38bc51b360f4c6568cb30b16341464e84e517e2352467d8ccf0d022b448168cf7213e) (ReplayFast.packedGroup 6 0x2ba66cd83d3195a37846544fb1979a2f5c6fa80071a221af46758d9b07a632b4659858b0ac63c7431a83931e1e3db26c3c0fb1b0d42562b18d5495270e0c5b8502da05a2a4a875d02d21d52b068168ac0a10740b48415055a05a4152852d02d2149348e8168d2299db40b467650afa05a42ba873d02d21cd414e81690529fa740b47e94fc5a05a3f12658d02d196132ce8168cb29c7b40b471e4d43a05a350a743d02d1d0d3b9e8168ee695d740b45754e2fa05a38ba5cfd02d173d33968168ce49cff40b473f50a1a05a28c45158f55196133ce8168cf29ac740b46b14cf196e2366c1e9863d025233c2692cd61079a2dc45218c171b9201f42cd8b7113aa0e0c7a48b7b1da935e65b88a431ac20f346bc85b71915328e64890f1194535e603e8d791e4941e65848cc0a16b316c6488cca96e32dc413a90b496e342d42b1902d216a366c1e98cad1966162c6828c9916e218d48054b7196e228544e189c11ede29dc4e69079192234944e68b7121422dcc84a4d259a4a3ec481690b516e22ba46cd83d3195a32cc2c58c9d09ca2e345c28d4918e631c432d8f449f633ec474c8c951f523c8c197904ca0f327345b88d351aea36448508b7321293ec64e68a1516ca28a45ae86ff1c2a3ea43c98e93147a35ea7a2cae9067242d45dd8cf71e8a3c744d58d9d1c261e2c6614b71a16a158c81690b51b360f4c6568cb30b1634145b88ae90b763ec467590789f6342d45748a7314e218d47194b719972355285ad02d193a42d46b18a1716e23fbc7d84b71a05a2dc485a8cf318b632446448f789d0b3cfc74250b5a05a2dc46cd83d3195a32cc85a8d4b205a285c6cd83d3195a3c047158aa115d233dc64e89c109ca3fbc5ac906519123e4c1578ff702660c047518ea51dfa349c53a902d19ee32747f78d9b07a632b455090651f260abc7fb87b91dea32245ac8f011c562ba4659858b09ca04ec5828ba51b360f4c64e84e507da23dc60e8da916c206fc74f4ba5974a366c1e98cad1e022c1409d8a971c5633dc64e8a531a52329c5b081bf1d3d329e6d482a30d8a1ccc65390670e4a330a5d2cc1d174a36a466182db0e4a2e748608add18ce15846238c1314de369c7728d4894eb333c53a8d0709be042c68e8a53148234a45958dc5205a33dc64e8fef06023bf45208b2b142e3ffc5c78ae916ca366c1e98cad1966162c68282d704c2330c50889871392271c7cc8e9f197236a426282a31a9937166e4885b1a92330c2a28dc49a3b32747f782af1fee0c0477e8ed30266211450b8f6f1a3a17ec1e68e75182632ac6068a3f1b9132ae574810b19ee37146614e2599ee1c946614d4d9a9a31d2595d02d142e3ffc6cd83d3195a32cc2c58d05181a2cac6e48cb904c22e246b74dc5a05a2ba46cd83d3195a32cc2c58d05193a13944c385091c7e28fc63f8dc90912216c65c8f911a913b9641c8de4974b2a5c5d282a317ba3b9454f506596b2366c1e98cad1e0238ac7bc84c715d227344f9906519ee32742728dc51fb62ff43408ccf1c4a35246558987198532ae5748d9b07a6244c683810b04a633dc3408ccf160a05446558c9d1fde131c7fb8ec90226211457484510d12396466e8be3181a27147004cab9b4225c46558cc29b8b40b42638ae920e627344f99065193a3fbc50b8aa11386366c1e98cad1966162c68289c11ede34d474c8cb9094a16ec59590791e4e311c45d8e011b892d6681689f320ca285c6cd83d3195a3c045508ca916b227cc8328c9d1fde285c1578ff7155a0c0477e8cf7193a3fbc50b84e5168a3b6c6ca8ccf0c123c626cac3011dfa33dc64e8fef142e139466e8d491db636546674aad955a32247318f7896b33e4c7bc89cd0fd22d62731c9cd02261fa46de4b4599ee3274272810d0f32333c78ccd491b2b2c146ca4edb89c63b6a66ec7b91dea2e2c5ca8e10955b40b46cd83d3195a32cc2c58d051972427c5564f7998560ba453b4e9f894a3a440998e9f0f5a3de2832cc9d1fde270c4e08f6f0dba41947648c5ea16b2ba455090b51b360f4c6568cdd195241f41748a771542316c6488d35139a286478c8be71b2142d686e85bb1b360f4c6568f0105d23374654907d14ee41e467587e1179222644e68c5b192234d47158be70fd2356c85a86751aca0b145a28df108a20aac6d08d0712ba24741298f9e968b33dc64e8f6f09ca2d146678b051b2a35244c788bd1cc533768168cf71542316c6488d3520fa366c1e98cad1e022a5c7158ae9193a27047b784e519860b6c4c38cdd20fa3b2c50a8aa118b6324469a89cd1ae62dcc7668be71b2135ce5508c5b192234d44e6909517ce3642765c2e914ed337686e8b2b098a31d463f8c4719ba29dc50c89cd1aea38047ed86750dba3a8c7658d271ae643b456e863d199e352451f8b4510b6375a700ccf717fa1a0456e8cce99bb40b457484c50f0a2b0284ac9cd142a1b744be8ecd1d8e3a4c5b7909496e340b45748b6519ee366c1e98cad196632742728b7113ea100c66e8ae916e2100c67b8e010b76420459584c518ea0dc425e9063198533766b190a51a9641547158c91199628a45ae8cdd190e0cc419c83b903fe29dc5df90f913ea32446658ae907720ce45ae89d308062864574904f0d663a4c09c897d1f3e2d0c3128f310e3e1fa46de50f9995243e40a88b4319860b6c8318e311ad6))) (q (q (ReplayFast.packedGroup 6 0xf4c6568cb30b1634142198e2105ce31fc6888fc31e3a32e455f8d54a1cf328c85290551686281453f90e7098a36a463f87e119860b6c6768a771ba2301434490b31b4134f62198d3ca1332f1473582dd1f0a366c1e98cad214a2f245a14dd19f0a366c1e98cad214a32444e18b7113823dbc86288b11aea42646e84e6b96e2291c7354c8797ba2c0c09d85ff1f5a31ec79b4e6b9cd634945b84e6b9f0a366c1e98cad196604e47358bc5214a352c5df8bc9190e434c5a14e6b9ac225f409c8d7d1c4a28545c68f24986b0b6c61a4e2599ee3a646678f851b360f4c6568a5d1952389487790a520aa32446ba8a7703fe0ba47c74e2599ee3a646678e2516063e146cd83d3195a32cc2c58d051cd630ac82a8c891d4e32e2735ccf71d32333c7128a5d1c562c0c7c28d9b07a632b45b88e6b214a36346488e969aeb2dc47c289d51b360f4c65690a5192228644588d751b993a8e67b8e99199e366c1e98e9716e139ae67b8e99199e38945818d9b07a632b4659858b1a0a3a9c65c8b849d2f10f402f8a771a0e35d456a4ea79ed633ac63f800b05ce3a9c78e509b98b632445c24a5d99ee3a646678b031f0a33cc52e8d6321de437466187eb04ca426a6c6ccf71d32333c7c28d9b07a632b465190a51b1a2d0a74cce991ac213c474c8d61079a3a5c47c8a1b1f562dc274cc4e5193a30741cb84e5193a307474c8b711d2e23e486c84e5193a307452189c10b6e18dc5cc8a391cd631b475183c519a627542644e9997223a5c47c8a1b16e2290c6eb8dc916ce2e6474c8e711cde3d2435582d71dad3a665b38a431436375c74c838f10163cf274cca1b14860b5c6e44e9b800e351c68890b69a8f366c1e98cad194642946a38b429d2f3dbc74b84f1072e3a6a74bca1b16e216dc4e089c31ede3a5c4958e99148618dc74d901d0b363b3c77e89f5138627047b790c51fb127d64fa8f851b360f4c6568cb30b16341464c8f771fae29dc31a90549eef366c1e98cad196609d48528d4b19223ddc6448f789dfb27545b84e9797ce2dc42db8a431ede3a5c74d901d1dfa0b142cd84e5193a30747468e8b1436270c4e08dcf0bf61d9c74c8cd313ae13246c18a3916e6361a74bcb7114862e6474b4fef9bea2c6c7064f8599ee32745b88f6f142e3e147f78f6506023b4c7b88ad91f0a270c5b889c11ede3a547698ad9193a3fbc7c28b711ede36ec157884513ea024c56c90871f4a43dc64e8fef215a3e8c2fd8b03180a373c5fe8e7513823e147458b710a86334c5fe9087215a295456c8fa521ee302c7468cf71b360f4c6078e231986158443481fd148e29bc66a8caf18863abc6a8847715f627541c18dad0e0611741f6831d1c3a420c6fd8f4c9ceb39d46098d510d7a31ec6d54dbb9d362e645af4e959d32275c11d8b5d1d293dc677e8ccf148616dc80e8dd71d3628dc7b84f65993a3fbc7c289c313823dbc62f8f651d312b668438fa521ee32747f78f8513862dc44e08f6f09ca301c31b87d91256307474d8e99160629bc07d85fb18be0abc56c85610a2a04cc6028d51182636ec6078e20a10f32747f78f85142e2e3c4e18b7113823dbc2728d49210e2e2c0998e9d1d42425474c8845055e26fc5b289d517ca3dcc31b87d91d362b642fd86891e813dce64e8fef09ca35244e1908717160abc5f28b7113aa2d944df88451da6024c0998ea11d3a3e1450b8b8f1ee63e8c2fd86891e83291c5ca83831e8235ec749861916d636ec1d88481167a276c5a74f73993a2dc47b78d611ee63a6a84acf8516e2275c495823b16ba3a52733ce8f1d22366c1e98c9d16e213945ed8bd71b523074670c00f16c23382843c4e5193a35245c58f85142e2dc44e08f6f210e35c479488451d363a645248b9313fa3a5a7c2cbe71f0927c62e989271fad3e167c289c3094a285c64e8b7113823dbc7f78c5f1e523c9c4f88b7501f6399a843cc9d09ca35248438f8a9f0b3e147f78c9c9f0b12945f38f84a14732e48514f85942e32745b884e51e523c9c7c280fb1ac230727b2cb711ede24ac11d8f649de32f2c7e150b7978e3f1a73dce7b187242da6e3cb710a22139464e8d7d1ac230745c98a490f32371a6bed0ad0c1235f284dcf0f152731fc1738a929def286c77b4d7d9ac21e646be8b710f32426c3734d7d9afa2e545304d7d96e214444ea8799148e35f2549c2650866388284dca4721353a9e3b88e209947366c1e98cad214a41546514a619c2229846f34d879ac22dc452183cd09ca32746c38d490b82372447c8b71172a0e0c7a0509b972a067c7a04d25972a0e0c7a04dd196e237446f8892b0bf6332a6bccd9b07a632b45e38bcb214a2d0a6a3c6bd19d633dc6a38cc29b0f35845b88a431b0e35e46cd83d3195a349484d8b431d4e4292692cd791a4a2a4c5e68bd71ac22dc45218d871b360f4c6568ef1179a2f5c67b8d6116e2290c6c38d9b07a632b4659858b1a0a18f46fa86bd19d6330c7e18cb9168642548524ef19de22dc45218d611b360f4c6568c5b214a33cc7158ca90e2e362477e82c51f62301402581291b4236a427880e31bd93bc66488b43191230ac4e18b851ac632a438b8d890c0a01f42cd8ef113f629dc81d8ceb0d7a2ba46fa4ea79b360f4c6568cb30b16341465c8b8495d3301457449fb9d9e2dc44ea89c11ede27ec81c8ea713f23b525c2c5631aa9) (ReplayFast.packedGroup 6 0x402464e5027a04e3272681cd0319393d667ac8c9c9a93352464e4f619ec2327281acf170b3d3dbe2d08f1c9cd72eec7824ee5972e3b925dccb8b14463ca254bca971d053fbe85b8bc7135632bc7f74c6f9f7632647a84e39974e38e2874c9d121d136666cc8c6f215e2ee27d6d07b05d233ac719501f97ce2bb2501ca031e512dc65e681291be9280e5018f209b1b1c1c3b98e88994735fc59a4b85957e3c7283cc3ed20f13e164e6876b1b2135161278d4495e72bd45798eb09a53151415c8d50a01b324467b813d1a0a4032736cbc1020237da5cfcaab15522e7a678ca8f15163a0a7d2cbc3211e0e4c78e4e3394e229cc71950f7986e330a6cdcd9b208a346a7adccb919623d6a6bec5c3186e330a74ccd0519ee04f46488cb921a631c286dccf7129e436a865cb8303c2432a67bccf7193a3a646678d7d21ee3e946788c7b1cda34a45818e210866330a736ccf71d32333c7368f85126e330a7c2cf85170a328c6b18cf11b1a285467b8e99199e35f487b8d9b07a632b45b88cc31e8e407c6544b85970a35f45e38cf71d32333c7d28c9d1f5a001c6888f1d1cd642dc6944fad9f5a2ff464e8f6f1a5233dc6be8bc7206a3a646678fa521ee32745b884e5161639b460e8df70c6e330c49b90b709ae0d9475c8c091c5635f46028be71bde399c2364b8599e6316c6488b849edf3dbc6784fad99ee3a646678cf118f635f47d290f7193a388c7d682811a5133c667b8e99199e35f47d28c9d00161af46788bc71e3a2afc6aa8c9118b633cc73590b71a5133c66c68d7d1f0a366c1e98cad16e2358c7158bcd206a3014678863d025232a46d486250812437c6d84d8d9f0a366c1e98cad1966162c6828c991b1a35e482a85630c6a402a6bccd7d1f0a35e467b8e99199e3e946cd83d3195a389452e8a8319ee3a646678d7d1f4a3dbc0058d60950742945418b431526330a712cd7d1f0a35e464e8d291c4a2dc42728cf7193a30745248afd17fa35f474c8ccf1f0a366c1e98cad180a2e6c64e8c671a512e6e6b18e2b1952275428881291b5218dc5cd8e8f16c225f46008d7511ce17c453b8c6d1df619348444e25a06a1af46758c671505363667b8e99199e35f487b8c9d1b1a33ac63d8a831f5a319c6944d8d9afa33dc74c8ccf1f4a43dc64e800b1b1a34a47128cf7193a002c6c68d291afa3e146bc86bd206a3a646678fa521ee366c1e98cad1966162c6828f1d0fca2ca46aa8e2319720b9c63f877d1e2138965418c7f05ce0a047114d8d9afa3e146bc8cf71d32333c7d290f7160629746c68d619cd63c727b7ccf71d32333c6be8b031f4a43dc63d8e210866330a541cd7d1f0a35e467b8e99199e43dc6cd83d3195a328c8528a7f1685319e67b8e99199e35f47c28d791f4a43dc6cd83d3195a32cc2c58d05050242dc69b84d7001626ac5638ee3198639b461889e118ce261c541859e95fb2ff46be8f851af233dc74c8ccf193a10f453b8afd19ee3a646678bf71afa3e146bc8fa521ee270c6cd83d3195a32cc4e08f6f1ac22c0c5eb8a5d1c4a38ac4be8d65218a0b1484d8d4b14ca2c9c6fa8c7b000e3884688906ea13735f47c28d7919ee3a646678fa521ee426c31e8d471be92bf66948afd19ee3a646678d7d1f4a3e1474d4afd8c7a40d2532cd9b07a62dc4602856914ca12546d44e6b9afa2f1c67b8e99199e3e9487b8b0b17ae330c7358cf7198635f474c8ccf160635845858be7157e2f1c7158fa521ee366c1e98cad1966162c5b88af708ee1e2c57d8afd1c423684173856103fa31ec63f8e791cfa29bc6218eaf164e3c3c6038097157236b46028cd708ca3e3c6d78f6d13be364c0718c910ad23d346f78c71213e185476390d29cd737dc35e851518f62cea736ccf71afa1514661503599ee3a646678d7d1f4a43dc64e8df51aa22f5c81a4b279afa2f1c67b8e99199e3e9487b8c9d00161af478e8df51aa22f5c5938d289afb3e146be8cf32136358a6becb7113aa139467b8c9d1a9235f460e8b9314923a646678d9b07a632b431b898f1cda3bec7358bfd1b8e32a409d838307e939ae7358d2519ee32742728d491afa34a474c8ccf1f0a366c1e98cad1966162c6828b5f1912324465c90a519c22f248778a7f19d631fc00582e71e3a2ca47114b5f9856139464e8d4916e235f460e86371726263c5af8cd112fa3e146cd83d3195a3a445b889d517ce18d45a08b5d1b053a468528d75192229dc0ff82e91f1d39ae668813909ca32747358d4899c333dc7f44cd196e2139464e8d491afa334460e4e8f9d1e3a446704cd194923342692c4e519ee32746a48d7d183a2dc45248e99199e3e146cd83d3195a32cc2c58d051946349464e8d2921de33dc6618265186134964f082dd1cd6349409c4e6b85ba2e3450a8f2498632f0c7e38c311f8535f66b08d7d1b360f4c6568e6b05ba41dc6548cf7198639ac16e90771c5642644be8c0d1d32333c5818f851b360f4c6568ea31b360f4c73582dd195a32cc2c58d0521ce33dc74c8ccf21de39ac6068b0317863a9a873ccb917093a8e65190a520aa32445a184c50fd631d463f82e71d4610cc6da4a9396062a4a83bcf8519e6358c83b8a5ca13339ac16e8c0d19ee35846be8e99199e3e146cd83d3195a2dc474888bd213229747158ca921ce33dc6618cf71d32333c87790991cd60b746068b031b36)) (q (ReplayFast.packedGroup 6 0x3eae8448faa94cf299c67b4d8b9736362a673cce719ed40e657e9038a1a72e6c869504795fa422482350d9a112436282ecc6720b935b65cd8d6ca1af2bf486b504995fa4122825ce2b15fa412a685cafd1a152b5657e8ad495db319c5764b5795fa2d5a7a9cf5319ed40fe81f8cf69fe73fcc67b4c0198023fd27bacf7519ed4076844901c9df742248174a7b94f633da6c8cafd1b21405663390149fef319c7fb4fcd9f9a33da810d02119ed3f6e57e8fda9b47368c67b5007a00e33da80bd01719ed38d671a8cf6969b3bec5a64f9997363e626cbcb9b1b2d391e7238cf699a73e0c67b4f3b9e7633da7bdcf7b19ed39467288cf69b5336a47154f019e0242ba6c0cd81215d39ce7398cf69a0f341c7154f5b995242ba850cc0121413df66008f7c9cd339a467b4e8f9cb633da6adcafd1ab5280657e8a009673319c59c4c23a112308a6b7cb9b1add3cc65cd8f309e5f2e6c7974b5198ce2d42628cc6718a14146828816c9e53319c7944f2798ce3c9a70acafd1c293c965cd8f249e472e6c7914e1196523842790cc671e413c7e6338f1e9abb2ca46ae4df9965237e268acc6d1a2937c677d8df09bd73bec6f54de998da37a26f3cb291bcd37965948de49bc73a3c6f14de19d1e37826efce8f1bbd37668448dd89baf42246eb4dcf9df6373a6e6cafd1b9927f660083f498d742246354dc9a1123722645d089191536f657e8dbc98d32bf463449ff98ce33dc4ff89fd1e4e3ca40828f529eab42246338cf7142e2e3c5b38dc902f60b5c7908e5b16ea272479d4edf8a8a3b7c7e54b259966065c4c38bfd09c6186c6728b3305b606041298abd06e2310c75a8b251c2d2c662c58d0519323d3453b81ff1f592b3e8578acf159a2b2c5098b0b14a62c245818b1516322c0487b8f55130e3d6c84490af1eaa334c87b8b0916062c0450d8acf14260f3480e84f117fa16dc27186810c3637246588f011b022ccc606885b0b160b6c28482531a3634145878c7f187a3bc487a90a29eb730845108ce31ed243147ad8c9119623c0462d858b1a0a32647a68f9f215e2ff42718681186636027cfcf9f18ce162c4c3823721563bec5158a2d19d61af45f38b4d1b9e30148138bcb1f6542ae8558f572116352a7cfca77212e028c1298bc920f63e7c35f8ceb097a196c7428ba11c6530ce53b818118653d5667b90af211243dc5818b0116122c6458a8a531616284c6698f552112286c51c83831962162c6828c99213a306a7aacf891eaa346c6588f010b16341464c89e1213a22cc5e588bf154e3f2c51086bf06e233ac80e8e791fa62c9c62186bd17fa1a0430d89df1fae37dc599809915f62bdc70d509d9e9a42727aad089180216dc80e8c2119c628ac5188f5498372a9c51083cd1835334e5818c3f16013d6e7b490c5187e3d6a862cc01146228ac8624e67a112286c1e687ef1b913e2e6338a171f16041467b8a17171e275477f4d618a862cca718c4bd113238c24f2cb0313c92a266238cd515113e6e3c28f9a9b0b04ec5428d851ac12a262628a88987f33dc51f8a1b091230fa531d0891bae298c6454e2998da30045b089d513822e744d78a47092a374c3818e291cce22dc6698ef317fd420e6368b7516e63452679cd4b21b93cae7958cf69c5738ac8574d999ad21de46674d63960a36ac55982e6a15f42bc6b18d9919e6420c6b18f6717ce436a510cf5f14413d9e6798d631ece29646338a17216a2f9c7944a5998ce358c50b8be71e3d42d667b8105142e2d945c790b513a6396c5ae80fb14b239944ee8a3b1cbd420e5c490dd03fe3eb282fcc6720bd358e6b190af024202dc84150afa15e29dc5f38a3d15fa42bc53b8be7139a33cc62d8c911b22332a85ac84521693b1e6338f1f1e4e2e2c1a185331eb1427e7f48daa947b2bf467b8a19139a2d945148b5d1c8e385451e87931cb530a657e8cf716ba274c7238b6514521bfc50c8c291c29425e6ba8cad16660f4c5538a2d1462425a7a6c9e713da3d426c9ca6519612a2663a8a891b6d2ee663384c717712a5e5828a969ebf34b472bcc1d184136365828d8d1c412de68448cf7143628fc5b38cb319ca32b42718cbf205e0f4c5bc82d7154e396c7af8e569d37422450d82d718b632447b48fdd07a632b465484e3205d351e0058a8302d63dbc720507f945241fa532c433160a2994710506f954e341464c8fc0964f2a945518e7ea04730048114a658e0e1dcc720509b8f162d1a65fccf7147e1acc65f50c593aa0e0c3814d6597ae37da594c37319ed422640c8cf69df7238c67b4c6d852e33da6bac75519ed30062218cf69d1f035467b4c67929e33da5cdc13d19ed2bf63748cf695332a6454d8e06949312a46b04b43957e3c72559ca7314e218d42b18ab29ac32a5487a4abd8b762af255acbcf156a2972541c60b1f8d2976675800b0d7e2f5c7b7824f1d0930ce61990f49c4b2f2c41f8c491e222a3473f86bea11f33ac84750cb9446432a4f4cb61139a27a2805cfcb106e3882870cceb182e1af46fb4a039716288c5dc8a0321c127c643589f0a0ab17845874d7998e242941f890da9b630f4c65690a49ccf399c1fa50df99ee253c6968b2d1ae23082733c56f0e0537be659858a983b2c2c6124ffd99ee20647fe4c9d960a19346d54a4f949e32727f6cfed1939422e64e8b7f211540de81b8c9ca013) (ReplayFast.packedGroup 6 0x3ecc68d4aab978a40e45558d9b1bc22c146368c051f652aae87b86b316ba343465c8d050b1632cc81c90ab196210cc5828aab20722d746868cb91a0a162c65890f708661acc5ca87991e7629143048e269557346c7b48d371c423fb42b0886917ae34046578c070bfe37d46648c05173a2d8468a4fb39ed243dc85584331a6e38847f6886917ae32bc7d94de1a072366c7b48a4713aa43dc35990ab218a10cc7e48e211a6e15847f68d01180e10244fe4c6da072366c5ae8d0d197234142c58cb3160a3da487b90ab086634dc7108fed0ac234042ff8c6d1991389e81c8b051a1a363c8558a6114422a9c84e8ab305ce389c5fe8de0a07340e455390551601429e8538aab1552328a853cfd7154a2a8c6514fbf9f7e346a81ccb0113de2f9c81c4d919a46356282ac10d09c628fc5f6ca1b203a375c665c3971441355627190271bad313e5398a711786048405b8c4f19b238da527c60b0b42293a5d4cbd917512d765ae8aa11aa92d7683089d316ba1acc7234afd8b16341464c4f69883243da84bd04721ba2c0484b89ed1ed22bf45e08bc71a1e30a46654afda1ba2c0484b8b05208e43dc21984191f0a388443482e71d7a4374580904721ee106421989871852425c4f68f69160a2bf45d78bd71fda34dc2a28d0f1dba2a1c5f68cca95fb21a46578c7b0ac24374580904721ee1064614909713da3da45398a711bee15143c58fed20f241847408d471a1e40327c2c7070ee63fb2665cccb15fa3e12665d00d199527b655f8bcb14fe33ac63f82e714ca43da7b4c4c720e6417484b9047139a28647b48d051696162c19c865b1b9a32cc3f4891319ca2ccc6be810b0c7a054483a89ec9ed332e46148f6893db1ed465b4aaf93da2aba7b4cf6919962abe7ee8d6918bd425e84b90dd1602411c7808cb10b1634145578bfd0fd20cbc4898d81166635f4085825320aa31fc7c88d9120e632e47b48fdd1ad230a462f8cca9b23425c55787e91b023c044898b3304a643745808bfd021641541978cb1139a36446148ccb1922316c5598d4a955f425c658858b1a0a3c0486e8b01208e27347ed8c29199632445578c5b214e273450c84c71b99429e6a590ab214e2acc65c8007219e33246738b611c8d425e50c88b1139a2f9c6e650cf97b604a47d990f69b5710645828dab1c42166449b8a6f1d11437660890dd1b320e5c2788a21219e1a0461489cd1fb63eec6658c91214a425c6378c5b1a962a9c5f08b791ede32c461f90e51971433e50c8681139a433c6068a3f191613b46de50cfa1ba0e5c2788a21154e1a046088d99219e411c7f78b8117ae43dc5278cbf130e2a0c2a2819700163d1c7748eb71eb53fbe86e839709e228845538681182236648678c17208e3fbc6028be716993dbe521838320453ade05190969fdf29cc5388df51fde001c28a81a51dda3adc6888acf1ede34040b58ab91c6d43764e68681143228fc6ec84ed1b793fbe3058fee9c1318dc7bd50479a36411c68d8c331c122ff43f4832f1162244c86e88b10fd230cc60b84670fb609ac45e898f14422a9c51789e713da2d246f489c119663394658909f199143765dc90dd177227345a089cd1ab63d5c5828bb9186627046598b33021617841298fb705ce21a40fe8c7f19aa310c55e8d5f1c2e30246f58a2b1fba30a46658d6319723f9c7dd4b4199ca356c4e050dd996236047808f571666042c129905518fe2af486e8ab31a95382668d8c33139a3f6c6148e09182e119c3ed88bd131e27045108cb3154e28bc5158b491bc233946f48cc9213e32c41c190a09c1327347ed8d1b1772270470489cd1fb630a46658d1b18662ee45a08fbb1972270486790f70fd62afc6e08c7f05ce33ac3f083710d7e226416d8a851871382667287990c123822823cb010d02409c42d9046a13f3d5c582813b0546358c84f8a8910d1358e6658cb91ac63eea6f4cb61172e37a26f0c6b30f323782704c6b31bc130e661c8cb3196238a42198da3148e0e0c8628cc91d6a27f44e58ba310e2301c5ee8e7b1c0e13bc7044b419772433c4e68fdb185230cc8538d8f0ac6333431a8b409eaf1c9487b50ab9fce05740418a4f1fb9410e1c1904298672e3416e8f32a14f43dc3f582651e1e1afc6758c7f1f3e002c1738fc71675433e61489cd1fb62f146658d0f155f2f245df900c938327045e28d4b18b632446148cca9383162c6828c991852332c6488c5b1a9627046e08aaf1971370644c8dc1157f099487b49c1938627045398a710d7e33ac0058f9f1e3a18d455f90a7219d3e7e0ae80831d113f6e3b58fdaa147060487b50f596ba391c3598f5a971f2e3c6a5907e987b13148314a858e4a2a12587cb05027635f46d54ff59a36437c00f8c1c9e1f09947874dd383aa1fbc5104da19ea229da5cdcfbb1f7a2d2a633ca3f14362d947c4885b1392372416b8e8ea0530b745c68f329f0733dc5b090291f05432e63390ca965327a467b4a0398ce280a80fcc67203d3b965948ee49e972bf47a550e995fa43a2799cb9b1e6529865948a609def422477b4fbd98ce3ef2597cb9b165d38ae6d08e2a94af319c52b4d7198ce35c262fcc6718bd2abe5cd8aae9dff3bfc67b5019a03233da636cc6d1ba528166368a049a1b343467b5043a08633da7bfcf7f19ed312e6258cf69f7f3efc67b5045a08a33da7c4cf8919ed)))) (q (q (q (ReplayFast.packedGroup 6 0x3e2c68d8a4d183a335c7574f8b9f163edc5548d351b6a316c6068abf1eae33942c58d4b19e6341480a8cb909f228746ae8a6920bd3e2e5548d1b16663e2c8524eaf955207f47578c430ac239e417388b117fa36d462d89df1ae23eec8528d4b1932358467285e11c3a042c2a98ae11d8636b46318fd69c3b07f462182e71c3a386c129809915863b0c7eb5037a06e29e47ee4db59b6a10248118d9b154e28847f98fbf21ca2d747dd8a1701f62f9c7934d9b9fe6420c6da4ff3a0463f747df90e516ba35a47dd50239b6a27542888a47204543967df8db521ca291c7dd8ff31b6a366c5e590f7117e067c7df8d050b163e145bd8db51b3643dc45f8c7f1de12dee1738b7b0d7e2a4c6d58fed126e34f47e48e2317fa42827f9cb01021a1c5c5128dd7182236625bdc8bf1de13efe6da8fbf160232fc5bd8ff29f7f34d47df8d0d179a32e46c68db51a7a291c5a64d8d9a6a2c147df8d0d19722f3469ecabf21ee3e1469e4fbf9b6a411468d4db59b6a2c047df90391b193c8650d8b8b01de3c840bd8dc8a07336d4580810d20722aac7dd4d6da0ba2d2a555cb01147e36647aa4db5a1ee10cc6da8d1b15563da47c28d6d1a0a162c6598cb1160a3884173856110d23af46578bf51a02301c2ff8ab897eb3eec87b8fed213641745a5509b8d0639b45e08677175e426a6b6cdb51b1a346a6dacb950f3236d450986b31e7536d687b8db504ca2d746b68fbb08ce3eec5c58a1717ce3ca26b6cd351ada32e26dacd351b6a2fd469a8db516ba3c3c65c84671f752fd65fa8b5d1f76285c5c58be71e512fd66b68cb89e1f1e6450a8b8d1e5d36d687b8db5188e2f247e14db5a1ee22cc3cc8b95086621a47108db5182e2ff43048e111aba2dfc6098f0f06e23ad45fa8de29c1b2aa45c58b871a1e31c2537c0fb1441363669a8aa919322aac87b8d0d197222fc7788ceb18fe0b9c6c68a6f180e2ae455490f7117e3bc467586bd17962aac62d8bdb1c1a43dc45f8ef118fe0b9c67586bd06e22f2c5558bf70bfe23dc5328b011c4e04346609055169242747e090af19ee286c51f8aa116ce2de48448a1b080622cc11b907f1a9632cc67284e3205e1b5c59980a315763ac283fccf7143628fc5508b6720fe3a6c72d89d320c2316c6484b7996f2352c83e907f1d3641a453b4e0d9962162c6a5905d18e21e2c0948e0c94df42947808a65160228fc0868d991ea9363669a90f71a1a32e445f8ef1188e004c63f82e719d62f2c64c8aab17ee36345378a831962364c5808a1b1c4e138c82a8b79213a3bec3c28237152a1b5c6d9867d166529be5548aab18b6162c6a58d0515052ae666485311a292a0e69a8d0d21ee2a0c65c8ab9021a2c047e18f850d6643dc35f8ceb18fe29bc35e82e71fda151449b8d511c4630145fe88b31dbe2fd46ef4ab99a6a343465c90f715061acc55c8d351a1a32e487b8a831f8632fc5c08ceb18fe1af46608acf173a3ce255ccb011f0a3f0c35f8a6f1fda151449b8ab8998332fc5c08a3f21ee3fb42a28df7182e3d526c6caa921ee32cc7ad858b155634148528c991b1a34d468290f7159e2f5c5ce8cc10d7e2bd46068419117e2c0465c8a2517123cba57acd0515ea34347e189e09b1b3fb42a28a831b1a43845548d8d1966162c68290f71fda34343598aab214a2a0c2a28c991f0a24dc55c8af5213a3adc5cc89caa1c32c0451f8cbf17022e644e5909d15ea43847aa4ab999d631fc35e82e71bee38845c08a131e7536365548cb30b16341487b8fed1a1a2aac8528a83021a28d451b8b011f0a24dc75b8af50d7e31fc1738d8d1c423c045a6d0c51f913ade5548d351966162c6828cb919322aac852909d13963f347808ef119d631fc1738a651c4d2a0e69a8c0d083222fc5808cb9144a2e247974af59a6a34347c88cb8973b305c7c28b01144a28fc08684e31bad34565b081bf173a345278acf1115ea3c5271bca7114e638da6a0c4d71776283e4d58d9d00163b8c62081970d06306480d8e369fdf279c7f78a0f07a63f74553823b1ad2285c7284a0f9a563c2c64c8d050b1632b46594e519e523c9c5ba8b7301f6288405e8e51141e39a27f7cd2b1fde27cc2b18d409fdf3eec64c8f0a9b7b2f0c4599090a1cb2aac6cd4def9bde326260fca8d1516307a543ca991c5e38dc5438ba11c0d336e4b08f6b19b632da7b7c8bd144129765848e3898bb2b4c52e8c5c9553324469a4def9bde34125a9c96d16a6333a651ca271e020f3452181731bb1332e2788cca9623290c2db901c9b5f36bc53750138912434a776ceed1a52404c5884c2398462882841ca47173218dc7344c6da12e29da685cb95208543ae11b85bb21d62922729cbe7004a2b547298d069f1f07fc7d64c2b8b6e409c5218dd69913028482f4d359a6a07fc69a8aa120c232246158c2914ed34d66448c2b1a6a3e3c53b8be71a15378632d863d1c0d3e3e1748f8e9c4f2a9c82a8b009ffb212c7fe4fb3999e2cb46d18c2499e72e345c58cf2955740e45ae8abf215643dc7788c310d7e31fc1738b3a96bb2d746868cb91a0a162c659903915562dd45b98fb30d66389c5ae8d0d19722aac7d98b7f18da3782713ccb11c4e2c1487b843316fe42ac7b48d371c423fb42b08d01180e17fc8418cc89c4f346c3cc8f3b141e391a7d9cc0516e62dfc682858b20723fcc6588b050c12) (ReplayFast.packedGroup 6 0x317c63f843119d61af435f8fcf191e28dc8128cff14b642fc81089caa1bb2a9c84e8f4d21ba42ec53b4a579ba6286c7338dc917da28840bd8a571ef617247934a4b8a12216475a4f219dda2c0442d8f2097732aa469a8c4d148e3bb462d8db51a0a32e45dc8b0321ee346c45f8bcb1de233ac35e8bbf0c7a33946cc8d4a977334146da8bb91b4233925dccbb91552316c6a58eed1602286c5888a4b144228dc7e64bb9a18a2a9a6d0cd35148e32e48518c4d21ee22cc5818d1b17963f2c67586bd0c7a2efa581ceed1602216c68550cf9166323a523ceed160228fc5238b751dda2c042448ce71e752efe87b8d511bea15145eb8fec948f3bb458084891e653e966888c7f1f492c8e7768b0110b6342a549cf8518622f0c7f68a931f853bb669a8eed21ee10cc5918d1b1f0a291c658858b1a0a2efc5548a471962162c6828c99219e3bb487b84331646346c7c28c5b21e631fc1738e211c462c0c21e8fed1862352c557846716722ee46d04bbf99722aa42c58b9518b628545c68a4d1b160b7467380a118e23cec82f8bbf1426352c7828e20948f34d477690f708662c8c68d8f851b46291c5028a471646346c6d190cf21ee3e148798a93218a272a502ca051efe27541c190c51972363c55389cb1a0a2884567858b1f16388465982e70ac231ec6648ab3164e3f4c5ee82751e6e3f5c60388b113f9433e69a8eed21ee2c8c68d8f851b6a33946c0858b1b46291c6828f2f1972433c54990c513953bb687b8b231a3636d460687251a163602867cbc91f852c8e7c28db51ed22c8c5e68a3321ee10cc86782f31dda31f475f83b7020e151469490c30b161af428a81a51eb636045ea8d0518f6291c64c8e211c462b2c5668bfd0dca1d3c5998f7d05e62f345ed8ba31d0a382c33b83a71d713df666489af1efa3e548248a76a19f43dc2198bcd16463da47c290cf0d7a001c28a8c7b1d7a39f47108acb159a2c0c7f68f0d0a8a3b845ed8ba302523a1473d86830cee00ec7094ee19552433c0038d111f0a43dc2198f690d7a31ec7108b031fda42dc2a28ac71c4633ac7788ee31dc206945918c1d0c7a3edc02f843d1e8e3afc57f8b9f1e2e162c7b6859f0cee2cba60ecdb51eb636047148cc8a19f43dc2198bcd1ed23e146da90cf183a2aa47c28bcd219e43dc5918f6918b636d417385611d7a34446d78fed0a8a42dc84d8d510c7a33942c58d4b20ba31c260ece2116063fb42a28d510c7a3d6c6c08e29199136be73e8dae9e0b0b9c6888f049f8b2f1c3c58f05185f30bc6fb4b239b6a2c8c7ad8ce51b02291c71490c519923f745548bdb1ed23e1462d8bcd16e204a435e800718fa3f145598c1d1a9614cc8414ebf9b6a339475f8cb094f728542448f31147e098453d88851b912c8e7ab863d179a31f431e8f571f0a0a0487b85451aa21af47a38fc498fb3e1487b8fed08662b3c5eb8e2118fa37d275fcd7d189a43dc2198ebf21ee10cc5918d7d189a2b3c5eb8e2110d232bc6fa902516fe2f1c69a900d1a1e35b450b8cb919123c8a75fcfed0a8a354435e800718f63d1c6888ebf1c463b0c57090b7129210f46f94fb79a6a3ad45f486831ada403465c8f991a1d2c8e6be8c4d21ee2f2c69e8fc3160633ac7f686bd164535b66b68fba980338b48078a4f1fb942fe7168bcb174e2f445678b1319e234e473f4c4d9f0a2c0450d8c172106305c7c28b010b6e290c6ec8c4d154e0f345104c4d9f0a2c042db8c17145a28ac5f38dce9a63316c5544fef9fde34c2716cd1b1c5a3e145808a3f154e3e14580885b182e3bdc5108b9118cd437e86f8f21148230725b7d0eb14ed38b668d8e2d1f0a2c0450d8b6f182e216c5ca8a3f1c22375c27c86811e5227bc7dd4e2d993242747a69097217629da525ca430b6e375a5b7cc171f0a2dbc58050ab8d02375a5b7cb6f18cd3e167c28d1b2156292c7dd8b8b182e285c5f38f28949b0b746b74a4b9a6a292c64c8f4d213a425c53b8a4d197222645258abf213a1e147168c7f188e0b9c0098c4d1b6a43dc85f8bfd087a36044ea8a47180129365c682dd1e65292e5548d352156305c6da8c5b1fba292c68d8a4d1f6e2e5c7dd8d4b19ca32c47ab813b054640445548d351b6a42ac62d8c171fba292c5268fb7172e352c6728cb1054604ec7ab8fbb1a362c7458d8c1d20ce2e4c2b081fd1cf2311487b8a45205239a465c8c07116633d475a885917f140468088b13162e43dc86082e718f631fc54f8bb11f8632e45c682dd1e652e5e68d8b8b142e2f9c7944fb79a6a305c8558fdd149629347db8d1b154e36d46798cb319ca33247ab8b971a3620e481b90de972f3eec5cb8b8d1c1a32e47ea8c7f05ce2a1487b4b979a6a20e45cb813b1eae384464782dd218232e41738c7f1ed533ce5548c5b1a962e2c50b8be71e513ede5548d1b18b63c046588cc91a9620e486f9037983a1eb468a4a4d95523f745258d1b154e42ac62d8a4d1396288458990371f6e335c6b890a51a9633cc6da8ce5157e2e9c68d8a4d13962b3c5e88e3b1b6a339455f8d1b157a13142dd89d50d7e0dc467587e121ee0b6c5e48c389c773dac5e48ba30d7e33ac71d8cf1153a39fa679ca0519913ede7ee8a4b1a3629345538a2121563e2a757c76b14b53e2e69a8d711e5e3eec65c4f2f971a285416e8f2ea06f2b3c5258d1b206e42ac60b8bfd0a86)) (q (ReplayFast.packedGroup 6 0x32e2663c63d177235f46008bc7177e145487b86bd198e41e465b82db202642747ee8d2d164e3fbc7e980071a22270c63d8d5715a62a1485b8f1d16023fb46108465147e2b3c5eb901d1a722ff43408ac91b66429a809cbb91afa30045e38bbf21ee1af40038d1118f62ebc64c8d8f150a39ac5809013169541e66be8c01178e2efc0038d11175e41e464c8d8f1b2e39ac5a5507986322ee46be8c01178e2efc28a90f7000e344435e8c7b18da3f746968a85216e3c745808fed184205ac51f8bd720f240743408fd6978334d45d78bc1201930466088baf1b1e2e2450e905f01423e62608cc111ad23f7485d8c111ad231b47ee4c11955e30445f38a171e51304669a8c1116023da47c28baf177236d45c48b8319722d2c682858b19ca0ce458790f710d210cc16d878b1db92abe84e8fdd1ad22a9c50b8aaf14b608ec7284c11975e30447aa84891b1e2abc6cc8fad1a6a3d5487b8db5175e122465c8d050b1633946c78c0d1772425c5a88a95095218f461a4b51982236645578a7718da2d447a84fada13a296c5a8cb51154d3d566088a3f1b323d5255fc45b157d33ce66c8e36957f0fc452d4baf975e2ee46da8abf19e632cc6728fad1f7632644f68fdd154e34b48678a951e9a197c254837118fe311c17380131a7a36cc58080990a5e286c51f8b330c362fb2867cbaf1f5a3eec64c89ed1fba34b45538db519e633946598abf1772433c2dd8abd212e13141b88c7f14ee10c41738d3d1602286c6658a3f17da2ff430d8b33021637f46db8c0517e60a8c66490f71a2a334c5928a4b05da156c0ca8c21182631bc4878e72a19f2ebc7d68fbb19323c2c69589c31b6a33cc6728abf214e3dac1b88a19175e3eb47dd8c9913da3f746968aa71b6a33cc6728cb3157e31fc1738d3d16021a0451f90cf17db332c5f68dd9203a216c36b8c211a36323c599854514953eb66da8cf319ca2afc5dc8a17155e41747d68c9916963f5435f837118fe311c69782e700263e3c69e8b011e1236d46798ce5157e41747d68c9916963f5463f82e71a7a2c045dc8f8f06e2096c65984c5142e196c83a8b330c361b5c51f8dd89e132c9c7e98f0918c23f4c5938bbd04b633144b08b6f145628b434084c71b9d2dbe5b78a7698c32a9c5a88c6112c229bc53b8681098e3c9c0bd80fb184529be5de825b16df294460f8465203639fa7d6caaf1b6a33cc6728bb91f5a31fc1738f8f1a7a2c044f68aa716a2296c7a8909716dd3eb66da8cf319ca2afc7b549ed9b6a33cc6728bb9213a43ac6364d3d97723e144f14f8f982e278c6cc4cf395522ebc5dc8c5b0b16352c6828aaf20ba32646388bbd19e6346c7c78fdd154e35a469e8aa9175e316c6a58f8f1fba35a45538cf31a36162c6828c99155e2ee484b89ed16022d447a88a7703fe3eb269eca5b16a22c045828d3c96a3285c5a8823b16ea3c9c8108a6e9f1f162c6828c99213a3e3c6364cf395522ebc62d8d4b08ce33ca55fcaa9175e316c6da8c0d157e428c5858b0119ca346c2c58d4b1672437c6828aaf1fba326452d8f8f18d93d3632f8c75116643da636d09d1e9a31b25c2cfd30d5e2e12704cb991c1134e65938d38975f2ebc5858bc3174e2a4c6008ad30d7e33ac0058d47216e3a245678bd7156a34e2549cef121ed34e66788d391d012c2e45f90f6975f346c5d78b0b14a62a4c580885b147e3e2477b8c2119c6411c4f74f899a362a4c5808f89147e216c5d78acf14a62c2c87b8bc315a62e9c5b381bf1b7a1afc6788fd31cfe2c9c77b8d3918422f746c08ce2952743dc55f8a9296cf346c51f885b175e294c6da8ce50b16341464c909d154e3bdc5104baf975e3fb487b8b671a362f0c6008ad3174e36d44598fc709ae065c618800b0d5e2afc8518ceb1dc634e45808ce51e2a306473f8a3f1f1229f44e4859f14362824616904716312ebe5548fed21ee346c5ca8bc3180236d45d788b31f8e135c0cb8c3113560d946068abf15e2428c6ce8b011d722d1c7ad8ce5195a162c6388b87107a37e439a8cb50f4e2ccc30d86d718d536066648f5c977336d45dc8d81160634d486e8a471b6a2ee4672858b1a0a32e47768b011b02290c60090c521ee3f7445f8d2d18622c446104b039606346a5dcd0dd18022ee468d8d7d178e3c847d280070c7a2efa790cd351e423f746968a47197234142c58cb121ba2ee468d8d7d18023bb45808c37185e34d47908aa7148e32e4682858b196232cc5dc8d1b1dda2c045eb8bdb139633246659018985f30bc5888c20985f2f1c85b8545185d3c8669a8eed1602291c65c8d050b1632c452190c4977334d45238bb9214643745e18f2121ba2f0c7768b0110b630045698ceb188e002c5918f1d1f8e32c40b584e91c82162c5298acf1c722adc8378a21147e3bda790cfc321ed2ee665c8d050b162c8c65850dd9dda2c0451f8aa91dda2c0462d8db521ba2ee46878f211a362ee46878eed160231346e990c5154d31366da8bb90b1633946be90f7196631347768b0121b22ccc6d0850910b22e6c3c5868317823ad471f8ee9034a37dc75e8bd72136390286ecd811e0232c42c58d4b1a0a326486e8d3515523c8468d8a471a0a32e464c8eed1602374c7de8c710c7a3bb45808f211a36428c7ea8a5706e2096c6e98a1b1f9e323c5fe878b1bb2292c7d34fcf9dda2c046e990a31faa) (ReplayFast.packedGroup 6 0x3522625cc4b14ee35147e08c1714a20264683861b14363762618ccad17862e446a48b2d181a2e1451a8cc311663f0c61886bf19d631fc8048c210fc2002c1738f1d1676333c0868f5b17b62c445604bdb995a2f6c6568cb30b16326c53b8a2717ce2f0c5d38ad3161233c469c8e7f166e2a6c4b08e07180a409c3408df114d637625edcb111e01312e51386811bb142467e083cd0dae30846838b1b149535167808a1b1f55336e656810d19b63d6a623ccad1966162c6238c17205628fc2b18c9b215609d453b4c479a6a32b45c88cb30b16311c6568cb30b162f1c5c28f6d1a8a20fc7ad8be704ea42426a2cfc1195a2e9c5e38ad31a8a312c6568bc71a8a2b4c5ed8bc7170a336a5edcf5b17b62a545d490b71c8a3c725edccad1f8232cc2c58bc7170a326c53b8ba715a62f6c5948da898973c046258bdb1b51311e5968d051972311c7f48ccf198606047ad8a3f1436355262ecb15162634e2855ca2721552b865708e42988f32b45c88bc3170a35245968ad3198630c47e1900918421afc6758c7f188e002c1738f1d1676333c51f8c5d16223c0481684e914b92b06656865f1e0240b42328ac098bb32b4659858b193629dc513868114c542466568cb30b16326c53b8a190fd23e964e68dcc96e332b45e38d45174e32cc2c58b8519362b4c53b8b71178e2e9c7d280072122002c6758f6aa12342dc78e83932122317459b863d1be92dc65b88f5a9c8b2e9c1c984e91c8a3f2a5d4c00b175233ac7788ee696e33f045948bdb1b51391635f8c471d062c247224ba9960e2ea25edcbdb17462dc4742851499b720fc5d38bc715a63dac31e89610d7e33ac66c8cdb0fc22a1c4668cf115221ccc5098b0917262c2458389610386307c55284791d0e3a240c08af915fe3dac1b88c971832135c6f94b938d7e3dac0c0883f08d20afc6618c25165a2e4c6d1898f19ea301c7344b919c6e2e42620c489205538de2b18e37188232b45548cb30b16393c7194dc997b62dc26a8cdf51aa22f5c5ec8e890a8a3b9a719ce6b165d393e60b902b1c9e33da5c8cb91181a38cc69a8cad17223034659858b080637248158d0519722f0c53f837119d6351c55d8b2d1986043461e8f5a9b9332b45c88c0d1966162c6e4800b19d635646084dc99a6a2d0c6828cb89c6732b4659858b1c663db46758d5896ff1e2c0328e1297232e445bf8dc9187e40aa5bfcb7f1721372669a8cad17d632cc2c581211c6e31047358e9896ff2dfc61f902a96ff32b4659858b16fe341464c4b7f942a2dfc6e48fd7139a3cc45f3871f1c292dfe5bf8f329b9332b469a816b17d632cc2c58f1d00160d945198d0d1eb6054474c84030772418c7734b91995a34d4659858b172232b469a8cb30b16372460b902b1a0a32e48078b649b9330446e48cad1f8216ec5e1840302d63c740058d1119ca33ac59690911ab23d6c6618fe90d662bbc6678f83191a32fc6d48ac717022e648368d029b9338cc675907a97232e446278d0519712e466568f011b922e424e4c00b1c662d0e5e18b42972332b469a8cb30b16341465c4dc9995a16ec5e18cb30b16158c7198c9b19d629dc8488a191eb62f9c5ab4b6594362d9451f8dc905ae0f347ac8b9117323a3c4e48f3aa01f182c80785a11d12330c35f88bf1de130466568d351966162c6828cb899cb002c3578ceb1b2132b66568fc187a636d669a8db51f8233942c58d051822346c5d78c3319713f067e090f71602304468d8a1b1e5e2a9c05b8fbb171603bc5f38f28954f43dc5808aa7175e30fc6c78c6c9f8343dc5808baf154e30fc6c78fc103fe43dc5808baf187e363c87b8b0118da2a9e6088d1b10b62a9c51f8ef714422e443458c669e5f34d46088d1b175e3cbc65c50f7a1ee362c7ab8bb9150a15844348cd51406427459382db02a232da84ed0f717722a1463d8baf213a363c7198fc11a6a2ebc84e8d8f19723f7413a8aaf1f753f7669a8fdd1a5a2a9c87b8bb9150a0b9c6888baf213a32e4682858b1966363c7ab8b05182238b468d8f0b1f7639ac5a58b87178a34dc7f68c211ede321c4928ee51991280e87b8bb9150a21a466a85611b163d5c7e982db02a232da84ecc111a360b745c68f329e173c2c69589c31822346c84e90a71fba3fd45014d8b9a6a43dc6028f57182238b468d8baf17722a1421982e703fa34446c58de51822346c5ca90f7171a0b7450a8a4d1c22379c5308be9131e304c5108eb5154e0b6c84e4de5997237947ab8bb9213a36146364de5954e37945c58b8720f137967b78d050b1632cc6028c111a362e547088de5146a316c6088e2d1a3635c4492907898b7288473487ad10e2332283ccfbb1cd62d2a7b7cc111a36263c7b74d8b9822346c5ca8e2d175e32646c78b8d05ba362c7088b4b08ce39ac7dd4c119a6a304483c8fbb175e32e462d8f8514f62c0262dcaa91a6a2ebc60890791f7632e450a90f71b6a316c6a58ce5214a2ee46008569199234546038a2b0f5a2a9c4e58a21159e34042b08a851602122451f8ccb079a3722600cd35182241e47dd8baf1972300455490f71b6a304462d90791a9633946be8d0f17722a144348caf17822efa600ca7b160134566028d14a0f334d45dc907916022c146008bc71ed234dc5d78db5198e33942c590f71fda2f5c7e2900ca0f334d45d78db5198e33942c58d0514f6))) (q (q (ReplayFast.packedGroup 6 0x162c5208f6d1a62352c6188c9d117e330a64ecf01186232747b6858b1862299c5e58f011892197c29784651e2238941b88be715362a7469790db197631c2533cf5b207633ac35e8dc914ce36a264ecccf193a0b9c63f903a9483341464c8a411fd2333c5f38dcc94833db42c58d0519323c045c88d311a96290486d8dcd18e2333c7ea8c571939409e5128be71d8e409c7d58a6d1c123d624f8c1d51cad2f865f088bf19852f865f08c991eda162c6824be197c23db45c88d311a9627c481d86bf1fa6320a4f8c9f11eda162c86d8c711faa33ac35e8dc91b5238d452d884518a127c66678f6d0b162e446988d4b21b631c466b8fd519d61af41b88d2f0d7e28cc4f88dc91d0e36bc84d8e8896eb3db42c590db18e2096c6a94a41a0761afc7e98c829b9b285c6e68f5903aa29047948ff716ea296c4ff8e6895ab3db45c88b991a62352c618858b19362b545968d05193235947f48ccf157e294a6b2cf6d0b162b546828b2d17222e646188d651fde3db42c58d05193235245968b911a62352c64d8a231e022aa47ea86bf18fe3f4c17390cd14a6333c5828e2105022cfc7634a53944637347ac8a5303aa340c7fb89cf14b5340e6818d1b14823ca479381051ea5373607d87ef1e4d2b565cc8ad5186128065118259140209645118dcc9403280452d4c9b9fde3db42c58a7719362c347f14dcd87e2373256acb9115aa3fbc7b68d311a96162c6828c99214e22c47a54ad59fde3db45c8858b15aa20fc45f81d91a0a367c64c8f5b214e273463490f514b52b567f78f6d0b1634145ec8c99155135967f78f6d1a62352c64c90a7155235947ad8fd50d7e31fc7e982e7219a2b546838e2313a2290c0b98f749c47333c2f0805f1c453d2e4e88f4b1e56296a6b2d0a704b227447a58f2b14b52f667808bcb174e3f5435f837119d634bc35e8bd91d0e1e2c84d8d6497b33f4c5ec8b071cda34e45e88e8895533db46988d4b0b16429c6388aa92196296a5cccf6d0b162e645048b9914e629c45798cd91f1a1afc0ff8e8099b33db42c58d05197128266828cb90b762e448528b2d198635245398a711eda2e3c5048b2d198616ec6068a7314e241ec35f837118fe336474082e7080612f47188c3d15f23d6c0868cf894133c0450b89d51dfe41ec50482d70f261afc1b88cd91d02325c20184bd1c6230f420980a315f23d6c6da8d070b3e078c6ba80591fa135d66ba8dda95e72bcc6068a3920c629c45398f910d7e3a0467586bd1b9236a45b08cf713a6391a6b2cd651d11418e2628a7114e63e4435f8e8108060dc45198e871576418a579cf6d0b16341465c4b9997323db42c58af314e629c47b6858b21d641ec35f8eb11d0143ae7b6858b1a0a32e2579cd0515e632e2645cccf1eb6290c38b8a2514c6375c0ea8f5897333db45c88b8f0b162e646458f8d14e229cc35f81ff1d012e666828cb9214a285c5cc8b2d198643ac7cd8f5b199e28fc7338cbe97333c044ea90431dfe2dd40828be71e3d399e7338b991eb1322e7b6858b1a0a32e2579c5bb14e229cc83d86bf1d0233642018e31097a31fc1738371192e22645c890a5165a285c66182db15e6028c57c8f5b1a0e322c4f28cce991728fc3c486d719153ac644c907b19d61f8425e86bd20623d6c35985bb06e2100c7588c7f05ce1afc8588d231e021af45e68a331b9236a45338cd3148a30946678a65198530966128e8717ae2bec6fb49e59c422b1c68f89e4a16312f45e68d051972226483d8ceb0fc21af481890b119ee2f9c71a50b19b5204a48585031979a18f441f903096533d6c5e68b291b522e8c0948e0697233db42c58b911a0a3d747b08a4f13ce32b48788b431c6e32e25a1c9c9168633ac6c886ae97233fbc7b6858b1722311c6828c99178e305c8158c41147e42ac13a90a6978f2f1c5968c4719862fac6068489199e3db42c585631a822cba5f5cbc7165a330c5c88f6d0b16311c5f58a1521a63a646398e6b1776158c3418a0f00161abc4d590091dc6367480d8e7f151e306454684330a122c246678d071ffa3c02546c6af1cfe2a34545836517762b4c5738e831a862eac85c4d419cd6350400586af18f62cea5e3cc4717223fbc7b6858b178e305c8158d051882326451f90ab04ea429a5e3cb91188e2f1c78e8c47172218f46cb4f1d8c4a3d6a6cbcf6d0b16365c5e38c0d1e392f1e13a8f6d0b162f1c5c28c9b14ee287c7928b73139a339c7234f1d978e31cc78e800b0d5e26ac6578d509857286c6154cad995a37bc7ca50a79386429a87accad21e92aa65548cad1af133de6568cf71966162c6828c99154241847ca8c9114ee414c4f48ca89a372aa46818d1b03aa36c274cce991a693e066568f80965f2cbc5544db59b6a38aa852ccad214a2aa2825cfc1209536a67e08da89e0332b47804d7f938635fa7b6ccad196532e665c8d349ebb32b47ae4d079f82341a7adccad1eb531c66388aa898e731cc5544c31995a34d4659858b1a0a32e2623cd35195a32cc2c58c47181a30c469a8cad188e30345c88cb30b162f1c7b68c172056341430585a119722b840868f5b19b6197c7888e890d7d336e6568cb30b16326c53b8cdb1e02328c84190509edb32b45e38cb30b162e147b68275181a2dc2618cb2d1a0a32e45e18c31182e40ac2b18c9b198628d408688b31f863d6c1b88c4b2122) (ReplayFast.packedGroup 5 0x20c63f8e4293ab09d44ea4c2b982a216c6154f1592c243cc78a8d9e93ab3db42c589d51392326c50c8d0519322f9c4588fdb21d2296c3c98a291dfd27265cc89c91a1633ac6068d5896a725842b18b5317862b4c5d38a331b3e22cc0c08dbd0d7e0dc46758c7f1d52325c3f082ef19e22b1c58a8dd5163a2c6c5908a4b206933ce83d856319e539fe13a8f6d0b16341464c8e7f193639ac6148f5a9a5b395c6964c2994321fa46148eaf1f4939ae5cc8f6d0b1639ac6388b1315322e1c7808bc319d631fc00582e71f8e278c6678d2d1842390445e892518b23b946d44a999b7a43cc6cf4b1390b628fc855c83d215539fe4e48ceb20f534e63f08cf199e234e473f8b13153221c46ee4e6b9cd6096c847800a97333db45cc8b9116fe34c46a58b8f1eda162c6828c99203e296c5f389d3140d2dfe5cc8b7f143a3db45c88b8f16c627545c48eff020a2f9c78f4b6396c62e645248d0d1eb529267808a7314e2292435b81ff1d652d8e5cc8b7f1eda162c6828c9917222e3c5b18f9513a62f9c503ca1d1712281c78f80a1020a35bc51a8e8e96c72e2453b89cd16c628d481f4b7f972242925cccb9117322dfc7de8f6d1a62352c60b8f6d0b16341464c8a1717ce3ca47fb8b73200e296a7decf6d17222dfc6988d4b18622e6460b858b142e3ef45de8f6d1a62352c5e58a95182e285c7b6858b1a0a326455f8ff71e4e296c45d89cf1c292a5654a8c9a977b341464c8c71177a2a5464d8abf1fee3ca47938a5b020a03ec4e790171eb2297c7a94a959e022a5460b8fbd142e2e9c7b6858b18e2096c6a986bf06e234bc64b8be71e4e2fbc80d8e7f18322c747448bd1162a3e825bfcb9916fe305c7c88b2d1a9230347f48b65199d35267c88f6d0b16305c5c890a51f7a31c45de8a171a9216ec5398a7114fe1afc1b88e811a5e0cc41dc8e131636308407d8be71e4d2dfe7b6858b1a0a32e27c8cf911a461afc83d4f91982e2e447b690a51f7a29cc538858b1f221afc7408f9106e234bc35f8bcb18e20cc41dc8b7f14663a1a5cccb911eda2e646988c311a962b5452090271eda2e446988d4b17c240ec606883f117e07647ad8d9f1a5a289452187171bae298c4f8503b97c240ec67586bd1b9236a45f38f6d0b16341464c8b911a62352c71a8a5b1ad23fda813cb2d204e30347f489eb1915409e7b6858b1a922cb46189027199e2f6435f83711a5e325c50b8bc917ce41747638c7117de03ec12d901b184239fc1408c1897b340ec6184a4195aa3db45c88b991a62352c6188a41165a2f6469186bf17ce2dd25eccf6d0b162f646388be721b5290656a8f6d17222e646988d4b1862)) (q (ReplayFast.packedGroup 4 0x2e847b6858b1a123c7c6674ead9d5a2e2c5828a970d0e32948528c171a5a38846918b2c994b2f9c7fb4ead979e2e648528845142e3db42c58ccf20ba317c1578a9718e2305c76384e9067a196c6528eac939b3d4453b90a520f633ac3f086bf18fe226450b8f6d0b16273470a90a513e627347b6858b1a0a326486b8f5108623c048258d3310e236a45b081bf1c8d38565f390db1c2a31c445d865b16523b1a6cccd9921492e2e8528be71b323fda78fcf1f17162e0c5968de118e13c7e8528be71e3d333e8528ccf0ef2317a684cd090a6e31d463f8a331c794296852863517312a865508b9893e727cc5cc4aa395462e625e7cbcf17312a965528b99973233cc5c682dd1e65342629b88b31a122a12679cb9919e6119c7948cf29a5b007c0be8d2c9e53285c5cc8b8b17ce3ca2679cc31214a33cc78a89d5173241147ad8bc315a62e9c60a8c4f024230ac6cf8dbd1f3e1afa679c27519e6326c7b6858b1a0a32646148e7f19e63c045e18ad3174e28cc5cc8c1516a633cc64d8b9910b628fc8554b538ac625845a98b0521e61afc6758c7f1a7130a66148f5a9f3f3e7c62e8fb29b3f367c7f38cc29e2b27545cc90451eb62f0c5198c151e2a2e645ca885b20853c5678a8a7114e63d8c35f83711d023a1c2018abb18793c565a98f1502ba) (q (ReplayFast.packedGroup 3 0x296e7b68afd14b535fe7b68afc9f032a8c7c08d7f0b163f7c69549cd93e642944e6905d1eb6285c66b8f6d0b16341464c8cb920f62d5c53b8f5119d61af435f90a5108a285c62f82af182e3b1c6918dc91c5236a25abcbe716ad41764f989cd1eda162c6828c99197241ec67587e10d7a41748528f6d0b162f246388be721b5417653b8f51214a21140a88a171eda162c82e8c5f055e31c460b8ec70cb640c25e4cb9920f633ac3f08bc902a22e8432d8e071f82394a4e6c9f31e023db42c58d05193232e44e68bcf1732429483d8c7f05ce2e9c35f83710b7622647568b99214a211483d8ceb0fc216ec44c8bc9142e) (ReplayFast.packedGroup 2 0x5508b99214a27347b6858b1a0a32645f3907315da33347bc49cd939a0ba45cc49cd939a30c45518aa5173227cc59385610d7e38bc59a8f811eb63dac0c0802315d53d6e7ad8f01154a429459a8f8113a235fc5004f019e02296c8528a2308b621147fb8ec7182e36640ec8b052015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000000000040180060200000000040462000000040400800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000000000040180060200000000040462000000040400800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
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
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [5,8,34,47,58,66,97,101,102,106,114,153,161,162,175,176,186,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b29,b33,b48,b50,b51,b53,b57,b76,b80,b81,b87,b88,b93,b117,b121]) rfl
