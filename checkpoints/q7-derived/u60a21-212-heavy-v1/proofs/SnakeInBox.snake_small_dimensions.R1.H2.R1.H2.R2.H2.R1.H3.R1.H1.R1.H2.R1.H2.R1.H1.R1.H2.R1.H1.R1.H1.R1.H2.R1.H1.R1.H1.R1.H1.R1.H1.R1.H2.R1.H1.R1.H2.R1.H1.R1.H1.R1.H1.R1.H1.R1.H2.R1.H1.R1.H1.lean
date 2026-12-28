import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4440571)) (leaf 4440531)) (.fork (leaf 51407077454) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4506029) (leaf 1262776220732490710621275799678)) (leaf 470758843163)) (.fork (leaf 11545476112387) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 23641312026627)) (leaf 141304224555201)) (.fork (leaf 99516339658901) (leaf 4334095))) (.fork (.fork (leaf 140203773452463) (leaf 58384727)) (.fork (leaf 86322065793051) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 15971647750865510403)) (leaf 639)) (.fork (leaf 4473239) (leaf 58384765))) (.fork (.fork (leaf 4325757) (leaf 812149115899509319876720771140)) (.fork (leaf 95111849844781) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 22541666164741)) (leaf 841863303177095435342177665044)) (.fork (leaf 439213826761) (leaf 4505987))) (.fork (.fork (leaf 96210421899303) (leaf 4424141)) (.fork (leaf 58186665) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 16084304263614980227)) (leaf 123710025179351)) (.fork (leaf 4210971) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 4489665)) (leaf 72018749874179)) (.fork (leaf 4210975) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 106115557138605)) (leaf 53942691)) (.fork (leaf 56187573) (leaf 66527500509225))) (.fork (.fork (leaf 4391269) (leaf 26941189365777)) (.fork (leaf 434515632827) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 56875785)) (leaf 58384685)) (.fork (leaf 464852542219) (leaf 4456929))) (.fork (.fork (leaf 56367819) (leaf 43488321625)) (.fork (leaf 871577492225609516479488393248) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 1158785629363652716749034913876)) (leaf 56138415)) (.fork (leaf 52212482138) (leaf 4972590))) (.fork (.fork (leaf 120407060602907) (leaf 1158778375661147563935220793428)) (.fork (leaf 68725718556749) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 53221707)) (leaf 52822711)) (.fork (leaf 53205321) (leaf 55990941))) (.fork (.fork (.fork (leaf 455724622579) (leaf 473711993635)) (leaf 125909315919971)) (.fork (leaf 112711552868493) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 12644987756547)) (leaf 931005867666333555936184696888)) (.fork (leaf 4571549) (leaf 4456911))) (.fork (.fork (leaf 58384741) (leaf 139103053717709)) (.fork (leaf 940910596906454227163330347068) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 861672762837914890463374573596)) (leaf 4456961)) (.fork (leaf 40133852274697) (leaf 136904298930389))) (.fork (.fork (leaf 67627952005219) (leaf 476799378221)) (.fork (leaf 4325725) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4374849)) (leaf 123709890928845)) (.fork (leaf 29138736029701) (leaf 226))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4276579)) (.fork (leaf 645) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 445120127705)) (leaf 58006419)) (.fork (leaf 4489679) (leaf 4243813))) (.fork (.fork (.fork (leaf 4563499) (leaf 4473257)) (leaf 35736342700049)) (.fork (leaf 935920755438411884356153589818) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 66528037642313)) (leaf 56892171)) (.fork (leaf 4489725) (leaf 4538829))) (.fork (.fork (leaf 112706183635021) (leaf 475322802985)) (.fork (leaf 4424169) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1247920940039705221737177874552)) (leaf 663578176264681548157429039108)) (.fork (leaf 1247920940039705221736103870584) (leaf 55417431))) (.fork (.fork (leaf 43756789853) (leaf 1168690358751333830316596461656)) (.fork (leaf 455456154355) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4260113)) (leaf 4440493)) (.fork (leaf 4538777) (leaf 131404458745903))) (.fork (.fork (leaf 123709085573265) (leaf 18143888236557)) (.fork (leaf 54876693) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 42334217674757)) (leaf 55253571)) (.fork (leaf 42334217707533) (leaf 478410187567))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 871577492225609516479219892256)) (leaf 4227357)) (.fork (leaf 85214097530891) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 53025075)) (leaf 461765157637)) (.fork (leaf 139103322218653) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 55530505183301) (leaf 452771472107)) (.fork (leaf 792339658304644129070137081888) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 30239724216359)) (leaf 4530727)) (.fork (leaf 55528894341157) (leaf 470624609051))) (.fork (.fork (leaf 42334217805837) (leaf 54335955)) (.fork (leaf 55530505150469) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 120406926254107)) (leaf 4571537)) (.fork (leaf 4432411) (leaf 4243755))) (.fork (.fork (leaf 17043571204103) (leaf 4440451)) (.fork (leaf 4227353) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 673482905652448238364382052364)) (leaf 443509318355)) (.fork (leaf 106115691372719) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4456849)) (leaf 4506085)) (.fork (leaf 4227429) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 58039191)) (leaf 99513654485013)) (.fork (leaf 1143928535577249675705230868558) (leaf 4473271))) (.fork (.fork (leaf 4538769) (leaf 460288582399)) (.fork (leaf 66526426767385) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 990414902064898750246649167888)) (leaf 4358525)) (.fork (leaf 127008828317795) (leaf 58384657))) (.fork (.fork (leaf 476933612333) (leaf 40134926016521)) (.fork (leaf 1059748007188411278803332268172) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4292941)) (leaf 69823350956087)) (.fork (leaf 68727597867061) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 7194383321030331514884) (leaf 66528306044981)) (.fork (leaf 1015176725534081272640691126410) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 469148033815)) (leaf 57088803)) (.fork (leaf 1064685864255900868649226977326) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 138003542139035)) (leaf 54680061)) (.fork (leaf 583) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 86322064891931)) (leaf 85214231765019)) (.fork (leaf 35737416622125) (leaf 476665144109))) (.fork (.fork (leaf 95111044505613) (leaf 467805692693)) (.fork (leaf 4522421) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4563499)) (leaf 46843117578)) (.fork (leaf 1168683104938148213610415063128) (leaf 139104127590573))) (.fork (.fork (leaf 119311441764505) (leaf 15976151900248694787)) (.fork (leaf 4432411) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 137997098901595)) (leaf 4424093)) (.fork (leaf 136905641238745) (leaf 116008879808643))) (.fork (.fork (leaf 107211712913411) (leaf 141303956185305)) (.fork (leaf 827006209981051255601953816590) (leaf 66528037642341))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 58219437)) (leaf 69827243532351)) (.fork (leaf 141304358985951) (leaf 451160662759))) (.fork (.fork (leaf 58384681) (leaf 1064700371882249584611865968782)) (.fork (leaf 130) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 53762445)) (leaf 55056939)) (.fork (leaf 53823291506) (leaf 4440499))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 55777923)) (.fork (leaf 54303183) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4342101)) (leaf 67627683438675)) (.fork (leaf 140204578660475) (leaf 84122371432583))) (.fork (.fork (leaf 38790127635) (leaf 48185458718)) (.fork (leaf 68727329169461) (leaf 62129856716879)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 931005867666333557036501762104)) (leaf 5218380)) (.fork (leaf 931005867408065628105368862776) (leaf 62129722662957))) (.fork (.fork (leaf 130303739125805) (leaf 140200551833775)) (.fork (leaf 128104447402121) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 43435608825863)) (leaf 134705812644067)) (.fork (leaf 4473317) (leaf 4522487))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 136904835899561)) (leaf 106114751766697)) (.fork (leaf 53332287348809) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 5021876)) (leaf 66527500640329)) (.fork (leaf 1079557465668652625655670014100) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 742796666782183246296282071052)) (.fork (leaf 4309265) (leaf 4473305))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 649)) (leaf 439079592649)) (.fork (leaf 647) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 4588005) (leaf 56351433)) (.fork (leaf 4555201) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 99509896421429)) (leaf 4325755)) (.fork (leaf 53332555767837) (leaf 47782756376))) (.fork (.fork (leaf 53017886822) (leaf 68725987057741)) (.fork (leaf 105015105904807) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4424089)) (leaf 45501833335)) (.fork (leaf 1010214688548219814063071363096) (leaf 4227421))) (.fork (.fork (.fork (leaf 4424193) (leaf 55531042086981)) (leaf 4309293)) (.fork (leaf 30238247673863) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 69823216607263)) (leaf 861672762837928402911926845468)) (.fork (leaf 45636067449) (leaf 4456855))) (.fork (.fork (leaf 55531042021381) (leaf 62129722466349)) (.fork (leaf 4309361) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 64328745918563)) (leaf 4522491)) (.fork (leaf 64328477483107) (leaf 136905775554793))) (.fork (.fork (leaf 62127843418129) (leaf 440690401997)) (.fork (leaf 35738356211759) (leaf 7147429601283)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 437468783299)) (leaf 871577492225609516479488393296)) (.fork (leaf 631) (leaf 432904823479))) (.fork (.fork (leaf 4374801) (leaf 100615582834823)) (.fork (leaf 99509627953173) (leaf 1138976170440675999679115264076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 130306155323469)) (leaf 911196408632676376074215096368)) (.fork (leaf 4358513) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 103916265447477)) (leaf 792339655980340863884071403552)) (.fork (leaf 4211023) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 53332287234073)) (leaf 58383297)) (.fork (leaf 66526426865689) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 4571561) (leaf 18143888220177)) (.fork (leaf 55401045) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 99509359386645)) (leaf 4292939)) (.fork (leaf 68725718556701) (leaf 62129856700463))) (.fork (.fork (leaf 4407727) (leaf 141304358985919)) (.fork (leaf 121506572230797) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 54843921)) (leaf 18144022437905)) (.fork (leaf 123709085556881) (leaf 124808731320451))) (.fork (.fork (leaf 67626206978075) (leaf 4358465)) (.fork (leaf 29140078370853) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1242968575382764907675556167798)) (leaf 4440573)) (.fork (leaf 100617059377319) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4260137) (leaf 4391281)) (.fork (leaf 4424105) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 643)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4211071) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 57056031) (leaf 4235779)) (.fork (leaf 139100905971885) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 58384737)) (leaf 436126442177)) (.fork (leaf 58384725) (leaf 41743278143))) (.fork (.fork (leaf 53926305) (leaf 4489627)) (.fork (leaf 35737953558581) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1188490447982663666200514658400)) (leaf 135805190037671)) (.fork (leaf 35738356228129) (leaf 136905775325399))) (.fork (.fork (leaf 136905775554777) (leaf 56498907)) (.fork (leaf 137997233119347) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 767577834835439091427274276902)) (leaf 40669405231)) (.fork (leaf 767577834835412069279418597398) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 33538661785629)) (leaf 463241732871)) (.fork (leaf 136901614297269) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4260209)) (leaf 1188499817268446144018875940960)) (.fork (leaf 53330676293663) (leaf 5014111))) (.fork (.fork (leaf 450892194535) (leaf 69825498701855)) (.fork (leaf 54532587) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 40134926082057)) (leaf 106114751766673)) (.fork (leaf 136905641205941) (leaf 97318524526737))) (.fork (.fork (leaf 435992208065) (leaf 62128917192781)) (.fork (leaf 4506001) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 29139004465157)) (leaf 103915996749877)) (.fork (leaf 120406926319643) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 31339772813353) (leaf 56711925)) (.fork (leaf 54494462076) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 2163392811492445440261135065858036871672676356)) (leaf 53331750412361)) (.fork (leaf 42686259806) (leaf 466194883345))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 841863304062557166928214392852)) (leaf 41877512257)) (.fork (leaf 46734143692805) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4555261)) (leaf 52231030431771)) (.fork (leaf 58022805) (leaf 440556167885))) (.fork (.fork (leaf 40132468775) (leaf 681)) (.fork (leaf 35737416605737) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4358443)) (leaf 51944013910)) (.fork (leaf 4292907) (leaf 4243757))) (.fork (.fork (leaf 96214717030447) (leaf 38655893521)) (.fork (leaf 69827243729007) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 51129505521691)) (leaf 473980461859)) (.fork (leaf 76425118900227) (leaf 4538781))) (.fork (.fork (leaf 54663675) (leaf 757673105447744466510940487698)) (.fork (leaf 46732801122309) (leaf 1267728283084220674327277469824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 62126769446957)) (leaf 66526426865737)) (.fork (leaf 62125695672361) (leaf 442032743119))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 56924943)) (leaf 141303956300009)) (.fork (leaf 4522457) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1208304440598833875863278780520)) (leaf 101717107974313)) (.fork (leaf 68727060930605) (leaf 141304358985967))) (.fork (.fork (leaf 4292987) (leaf 66526963769417)) (.fork (leaf 767577834835439090877182820374) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 112706183602251)) (leaf 4588001)) (.fork (leaf 34636696870935) (leaf 4342033))) (.fork (.fork (leaf 16079800114231795843) (leaf 55827081)) (.fork (leaf 48933703852101) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 58384705)) (leaf 53332287332425)) (.fork (leaf 4588027) (leaf 134702322327605))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 58384695)) (.fork (leaf 40134925950981) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 53332287348821)) (leaf 4407783)) (.fork (leaf 4391295) (leaf 4522489))) (.fork (.fork (leaf 4374829) (leaf 35737416605713)) (.fork (leaf 841863304062539150880236142612) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 69827109511223)) (leaf 1049843277800734667185996464168)) (.fork (leaf 641) (leaf 38521659407))) (.fork (.fork (leaf 35738356211743) (leaf 66524279119913)) (.fork (leaf 53331750395977) (leaf 112705378295821))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 68727732084829)) (leaf 469282267927)) (.fork (leaf 4522451) (leaf 53328528777233))) (.fork (.fork (leaf 4571523) (leaf 4309291)) (.fork (leaf 80823433846787) (leaf 99517816152117)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 7129)) (leaf 53582199)) (.fork (leaf 100617059360903) (leaf 4292961))) (.fork (.fork (leaf 4292909) (leaf 54483429)) (.fork (leaf 98) (leaf 141303956299993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(limitC h true)⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4358445)) (leaf 124808194449539)) (.fork (leaf 47834058006599) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 85218258296859)) (leaf 40133315338247)) (.fork (leaf 96218744217647) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4440501)) (leaf 4342043)) (.fork (leaf 14844279480323) (leaf 57252663))) (.fork (.fork (leaf 4538779) (leaf 172)) (.fork (leaf 56531679) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 136904835915945)) (leaf 35737953542169)) (.fork (leaf 4522423) (leaf 437737251523))) (.fork (.fork (leaf 51809779796) (leaf 4506089)) (.fork (leaf 47830836371463) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 53332555702301)) (leaf 95115071070253)) (.fork (leaf 22541129293829) (leaf 4407707))) (.fork (.fork (leaf 4440533) (leaf 40133315338245)) (.fork (leaf 4301323) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 53332287299657)) (leaf 56171187)) (.fork (leaf 4473321) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4276581)) (leaf 4407803)) (.fork (leaf 56908557) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4366867)) (leaf 134705544077493)) (.fork (leaf 4325729) (leaf 54628696190))) (.fork (.fork (leaf 49796268086) (leaf 698225385127853240133640929290)) (.fork (leaf 35736342732817) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1109271653573455062323789299776)) (leaf 130304007577645)) (.fork (leaf 99515801968661) (leaf 4260217))) (.fork (.fork (leaf 54352341) (leaf 85221614641283)) (.fork (leaf 665) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 135805726941411)) (leaf 136901614280857)) (.fork (leaf 95117218521101) (leaf 123709890863261))) (.fork (.fork (leaf 56548065) (leaf 128108608643239)) (.fork (leaf 569) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 53328528744465)) (leaf 35736342749201)) (.fork (leaf 53330676293661) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 44535120011273)) (leaf 46440415236)) (.fork (leaf 53959077) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 1064700371882249584611597336622)) (leaf 62128917192777)) (.fork (leaf 57105189) (leaf 62127843418185))) (.fork (.fork (leaf 122) (leaf 53002939)) (.fork (leaf 4424165) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 577)) (leaf 955748349207967563039883952259)) (.fork (leaf 4473267) (leaf 51129237069837))) (.fork (.fork (leaf 57285435) (leaf 96218744414255)) (.fork (leaf 138003407855771) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 125909316690019)) (leaf 91819355463811)) (.fork (leaf 4325697) (leaf 4243797))) (.fork (.fork (leaf 22541129293831) (leaf 47245819920)) (.fork (leaf 53778831) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53331750395921)) (leaf 4555181)) (.fork (leaf 44535388905489) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 54696447) (leaf 58384767)) (leaf 121510062301261)) (.fork (leaf 4497955) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 119311441272983)) (leaf 30238650343447)) (.fork (leaf 96214716899371) (leaf 66528440148023))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4522493)) (.fork (leaf 1010224360840251973481320841240) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 1049843277800703140339202981928)) (leaf 629)) (.fork (leaf 1049843277800734667185862017064) (leaf 24740957921293))) (.fork (.fork (leaf 94018647187587) (leaf 4538755)) (.fork (leaf 635) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 1105924)) (leaf 4473301)) (.fork (leaf 53331750035473) (leaf 26941189365801))) (.fork (.fork (leaf 4276601) (leaf 4571545)) (.fork (leaf 4210987) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 625)) (leaf 53332690001951)) (.fork (leaf 623) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 657)) (leaf 139104127393965)) (.fork (leaf 16079734143533146123) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 35736342732825)) (leaf 140200686117039)) (.fork (leaf 53008689) (leaf 56335047))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 14844413698051)) (.fork (leaf 4424161) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 827006209981051255601953849414)) (leaf 40134925950983)) (.fork (leaf 4587981) (leaf 13745036271623))) (.fork (.fork (leaf 42145980485) (leaf 4506063)) (.fork (leaf 4473315) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 464584073995)) (leaf 452368769771)) (.fork (leaf 4374813) (leaf 4211027))) (.fork (.fork (leaf 42682916941) (leaf 18144022454295)) (.fork (leaf 62129453998121) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 140200686117047)) (leaf 1143928535060736335292688089166)) (.fork (leaf 124802288099427) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 140204577906811)) (leaf 55433817)) (.fork (leaf 48856629288) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4268551)) (leaf 4596271)) (.fork (leaf 136905775308983) (leaf 43354087511))) (.fork (.fork (leaf 134702591025205) (leaf 4342113)) (.fork (leaf 141304358772929) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 55040553)) (leaf 121510330736837)) (.fork (leaf 990414902064898750246514917392) (leaf 95119232573485))) (.fork (.fork (leaf 140204578889951) (leaf 68725718491165)) (.fork (leaf 4424149) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 99517815234611)) (leaf 140204444672231)) (.fork (leaf 4506031) (leaf 112706183602245))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 141303956119745)) (.fork (leaf 464718308107) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 106115691323567)) (leaf 105015105675311)) (.fork (leaf 141304224751841) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 53598585) (leaf 112705378295877)) (leaf 4301323)) (.fork (leaf 101716972740661) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 68726792429613)) (leaf 55958169)) (.fork (leaf 4407767) (leaf 96218744414351))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 8246941245443)) (.fork (leaf 615) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 34636696870927)) (leaf 4260161)) (.fork (leaf 4530727) (leaf 463107498759))) (.fork (.fork (leaf 4325659) (leaf 4522391)) (.fork (leaf 85214231748619) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 836910939368709853920291733522)) (leaf 96218475782191)) (.fork (leaf 58384693) (leaf 452637237995))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4506023)) (.fork (leaf 57645927) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [87, 88, 95, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 105015105904783)) (leaf 62129454227497)) (.fork (leaf 96214716899367) (leaf 139105066262651))) (.fork (.fork (leaf 4489723) (leaf 141304224751809)) (.fork (leaf 4555177) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4440525)) (leaf 4456953)) (.fork (leaf 1005271995260933923337441165334) (leaf 51132995575837))) (.fork (.fork (leaf 44964896879) (leaf 43085619283)) (.fork (leaf 4407759) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 97318389293101)) (leaf 822024830477183337389646970892)) (.fork (leaf 95115071037453) (leaf 53188935))) (.fork (.fork (leaf 99513654485029) (leaf 55024167)) (.fork (leaf 106114751783085) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 127005338427527)) (leaf 31339772813337)) (.fork (leaf 62127843385361) (leaf 460154348287))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 133)) (.fork (leaf 58384717) (leaf 4325753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 454113813233)) (leaf 98416693764227)) (.fork (leaf 453979579121) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4538837) (leaf 106115288703129)) (leaf 67626341195803)) (.fork (leaf 140204578824383) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 121510330736797)) (leaf 4473241)) (.fork (leaf 53332689936415) (leaf 120406925860891))) (.fork (.fork (leaf 48453926946) (leaf 117110136316053)) (.fork (leaf 80814775779332) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 85221748859011)) (leaf 1138976170883411369896697167948)) (.fork (leaf 53795217) (leaf 64328208916533))) (.fork (.fork (leaf 55450203) (leaf 5218911)) (.fork (leaf 4358501) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4465183)) (leaf 4596271)) (.fork (leaf 136904298930329) (leaf 54893079))) (.fork (.fork (leaf 55614063) (leaf 4555265)) (.fork (leaf 141304358985975) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 461630923525)) (leaf 69823350956063)) (.fork (leaf 461496689413) (leaf 39192829977))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4407779)) (leaf 4268551)) (.fork (leaf 4424129) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 443777786579)) (leaf 579)) (.fork (leaf 443643552467) (leaf 55810695))) (.fork (.fork (leaf 4506083) (leaf 1010224360840251973481186525208)) (.fork (leaf 1064700371365736244199323451438) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 46734412161093)) (leaf 1158785629363639204299945443412)) (.fork (leaf 48051224604) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 100616656707719) (leaf 136905641074869)) (.fork (leaf 473846227747) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 66528305913909)) (leaf 671)) (.fork (leaf 437334549187) (leaf 53328528793617))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 53401953)) (.fork (leaf 52229017165851) (leaf 22541666164743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 67627817787491)) (leaf 4522397)) (.fork (leaf 469013799703) (leaf 44025258081))) (.fork (.fork (.fork (leaf 42817151055) (leaf 585)) (leaf 4522465)) (.fork (leaf 99517816021045) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 62125695688749)) (leaf 105015105904687)) (.fork (leaf 141304358969569) (leaf 125906229502117))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4227441)) (.fork (leaf 24740152582149) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 141303956119769)) (leaf 45631544647683)) (.fork (leaf 575) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 62125695672337) (leaf 61027123585039)) (.fork (leaf 105015105871919) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 737863646672391243276268879882)) (leaf 911196409186092209084383756336)) (.fork (leaf 137997098901619) (leaf 50467438656))) (.fork (.fork (leaf 123709622493337) (leaf 4374825)) (.fork (leaf 4506061) (leaf 69827243663455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 127005338443943)) (leaf 4587989)) (.fork (leaf 58203051) (leaf 4424081))) (.fork (.fork (leaf 4358521) (leaf 57269049)) (.fork (leaf 58384761) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 66524279119897)) (leaf 42336097181701)) (.fork (leaf 693292364427837485998026178580) (leaf 139104933028021))) (.fork (.fork (leaf 136901614280873) (leaf 1005262323854377006304043515926)) (.fork (leaf 5014110) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 72018481422339)) (leaf 53330676293649)) (.fork (leaf 44) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 139104664330421) (leaf 1109271653573446052925511303232)) (.fork (leaf 437603017411) (leaf 30239321546759)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 54499815)) (leaf 455590388467)) (.fork (leaf 1188499817268455153417153937504) (leaf 85218258280459))) (.fork (.fork (leaf 58384665) (leaf 4227345)) (.fork (leaf 1247920940039705215139034103928) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(endC h 59 true (by decide)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 92919001325703)) (leaf 139103322218701)) (.fork (leaf 92918464454791) (leaf 57730333745223))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 53975463)) (leaf 14844816416771)) (.fork (leaf 655) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 112707257475149)) (leaf 445254361817)) (.fork (leaf 911196409186092210184164016208) (leaf 54319569))) (.fork (.fork (leaf 4374827) (leaf 5021748)) (.fork (leaf 72019286728707) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4571571)) (leaf 53332555767885)) (.fork (leaf 57662313) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 53330676293657) (leaf 96218610196615)) (.fork (leaf 101716973494325) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 47380054034)) (leaf 599)) (.fork (leaf 464449839883) (leaf 58384719))) (.fork (.fork (leaf 53565813) (leaf 46732801155093)) (.fork (leaf 4407703) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 4260159)) (leaf 136905775440087)) (.fork (leaf 444985893593) (leaf 4456897))) (.fork (.fork (.fork (leaf 4227393) (leaf 4555257)) (leaf 435857973953)) (.fork (leaf 55073325) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 61027123585063)) (leaf 4571547)) (.fork (leaf 4235779) (leaf 29140078338053))) (.fork (.fork (leaf 138003407790235) (leaf 62128917192783)) (.fork (leaf 68726792233005) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 137996964618331)) (leaf 454248047345)) (.fork (leaf 137997233119323) (leaf 4440549))) (.fork (.fork (leaf 106115288719541) (leaf 99513654550581)) (.fork (leaf 52883652708) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 56515293)) (leaf 74225826193411)) (.fork (leaf 18143888236565) (leaf 467671458581))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 80823165411331)) (.fork (leaf 4391267) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 136903762043093)) (leaf 4588031)) (.fork (leaf 123709622509781) (leaf 57826173))) (.fork (.fork (.fork (leaf 470893077275) (leaf 47832447000599)) (leaf 58384669)) (.fork (leaf 83022322917507) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1010224360840251973481320742936)) (leaf 653)) (.fork (leaf 1208302022488926717672722595944) (leaf 4260121))) (.fork (.fork (leaf 4571585) (leaf 141304358969537)) (.fork (leaf 139103053652125) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4522395)) (leaf 4276521)) (.fork (leaf 4440475) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4456857) (leaf 53332555735073)) (.fork (leaf 101716973658265) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 141304224768237)) (leaf 85218258313243)) (.fork (leaf 1158785629363652716749034520660) (leaf 69825498701903))) (.fork (.fork (leaf 130307497500845) (leaf 141304224768245)) (.fork (leaf 4407731) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 96211495673871)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4276505) (leaf 4456873))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4243739)) (.fork (leaf 140204713140347) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 57629541)) (leaf 250)) (.fork (leaf 31339638497305) (leaf 99513654517813))) (.fork (.fork (leaf 44535523156041) (leaf 53746059)) (.fork (leaf 99517413531813) (leaf 4440477))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 117110136348821)) (leaf 4456879)) (.fork (leaf 50601672770) (leaf 130306960662733))) (.fork (.fork (leaf 52228882915343) (leaf 1247920940039705221737177612408)) (.fork (leaf 69826572574767) (leaf 861672761804897222335639683100)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 105015105872015)) (leaf 1138976170883411369896696709196)) (.fork (leaf 58399683) (leaf 679))) (.fork (.fork (leaf 4243837) (leaf 114912858316945)) (.fork (leaf 95111849811981) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x92413b4b1395721abc13b499993322ae2588cab904c62aea587c3ed15712c360638ab89617233455c4b098b9e2ae2583c2d115712c163978ab896072aec55c85ad07ca12a415286b30c012c0638b827e95ff0e441e64afd95761d241af87990b4e2bee00a8af98666121a556caad155223f401e84ed055a0ae411b81690c122ac255ecab9138626fc55e4af595b22b4c2508775117202cc27e88e515692bde3ed85cd09622bc45398a710a020f6c57b8aa911fa2ab4539823702d22bb430482e115620fac15c832309da1064127811f15e92bde156803d06ce093c15c811f139a2b2e1b78acb03892bd623e81c495e31f045398af095e71f04578c81903892bb655488fd13e627bc11b81690c122aba577cad312f225dc4b88aef12ee25c45708267146e2bb42bc4aef919e28d413385790c3a02ca576cadd0c3a0844575c8b915d313f44724ae7954e1edc479897b12f201841c387f508b2233c372837710220e82572c97707a600ec2bc4ae392a207ba570cad3016618742bc4adf90a615b41354add91122b7449a89370fea116403f841095bb2a9c3db80e90dca01fc3fa893b08b12b6e56c8ad315b6128445c84fd0eea02cc55a88e5042201fc56e845912d628dc1334add8b7e1dd42bc4adb95b21dd44ba857895b316fc569c1cf15af1d2c108888915aa2b5c49b893b15a52b5e56b828b0cf61d2c1738211119e01fc507845895af03a420887b7154e24d43fa8a0914161164467859305ce19ea56ac939127a2b4e4798aa70fea2b4637287b6959f266c46b4acd855a0d9c1ed4acb88fa1bba563c3d314722b1a564c7c10a6e20643778abe958f243c01d8565158b15e44b5826695870e8422c4ac182a610642cc847d157f0dbc53781c4957b084c0314abb910a2ada55cc58f156f1a341db4ab58af225ac4b98267146a233a559c3cd13d61a8a558c9ed13e22abe1e68a890d452ab64548aab90722aa647e82fe954f17ec2894aa58c1a12fa551c307097d2a863b384be953f05ac25f4a9d8aaa12fa54dc239097d2a6634e84be952f0f1c25f4a95808212fa549c8df097d2a462ef84be951f07ec25f4a8d897e09e40c94a8b897e1e9c0c94a89897e0cfc0c94a878a16160a542c1df0b052a0e32c8582950313d43684a7f91c61b4253ec5e30da129ee3a286d094f310143684a7781b61b4253ac6350da129ce368826907f929c636888d307f929be368873507f929b625f81af01a529ae25f835301a529a625f801d01a5299e25f891901a5299636886d50671298e36884030671298636880d90671297e36887a906712976450858294b711342c14a598fd2160a52bc5050b052956326858294a70dec2c14a5180a6160a527c3690b0529362c1803f04ed292e2c1846304ed29262c181f904ed291e2c1866b04ed29162c1806d04ed290e1aa80d2948300840694a3f87d2034a51ec0d311921e8a51dc0d3059a1e8a51cc0d303c21e8a51bc0d307021e8a51ac0d300ba1e8a519c0d30db20ce2518c0d3080e0ce2517c0d301ba0ce2516c0d30f5e0ce2515c61b0b0528a61888582944f1dcc2c14a25867205cc0694a238672211c0694a218672158c0694a1f8f6a0ce250ec4d30671286e00f8338943318ac19c4a17863e0ce250ac7870671284e19c87ef0001284619c81d90001283e19c837d0001283619c80590001282e19c85ef0001282619c82ed0001281e21c8192940b04240c94a038fae064a500c36d032527fe039819293fb21f40c949fb832624ac25f49f9832618ec25f49f78662064a4fac19310de12fa4f9c19304de12fa4f8c19307ea12fa4f7c19311b212fa4f6c19305ae12fa4f5c1930e7612fa4f4c1930e9a0ff24f3c19308f20ff24f2c19302a20ff24f1c193102e0ff24f0c3af04ed277e046827693bb226c13b49db8b4a09da4ecc29d04ed275e37c827693ab21941fe49d384ca0ff24e8c3fd0a221b424e7c1e707f927361fe822b0da1272e0c981230f4527260c987eb0f45271e0c985070f4527160c981d50f45270e48682769383055c13b49bf903a09da4dec53d04ed26ee10e827693730eb413b49b7912e09da4dac5a104ed26ce14c827693631bcc13b49af84ee01c42c149ad84ee21ec2c149ab8b0a09da4d4c27704f6160a4d3c27707fe160a4d2c27701aa160a4d1c2770986160a4d0c2770332160a4cfc2770682160a4cec2770012160a4cdc277019a160a4ccc3d504ed265e25687a2932b05fc3d1499390b61e8a4c8c25d0f45263e1f387a2931b030c3d1498b8b961e8a4c4c6530f45261e47687a2930b17c43d1498385de1e8a4c0c7a30d0e034a4bfc7a31132034a4bec5a30f4525ee3d186f701a525e63d180f701a525de3d184df01a525d63d1835b01a525ce3d1802d01a525c63d1890301a525be3d1830901a525b63d1876901a525ae3d1849901a525a63d184570001259e3d1812b000125963d1850f0001258e13b82e30b0525860a4827692bf202413b495d841209da4adc67304ed25661cb827692af000444087a292ab00042c587a292a7000414187a292a3021c000494f912200024a6c59b0001252e01280009293182c0004947860200024a2c7650001250e00087d10671250600084ef067124fe000873d067124f600087ff067124ee0008521067124e6000838f067124de000806b067124d600088770671) (q (ReplayFast.packedGroup 6 0x315c153867109fa13dc13f8c0d17c62b82654c27f194f13dc3384ca5866613ca651c755194311240014c9f9786185264ec2b90fb6326e1b38c7899330dfc0764c9795160f3415c87db0aa219242188c95922222fa634c38318d1324e24486fa9923278c4f38004991f04c419d4a33976e28ca60acc1515b132362068547039531f64f88a8b151a0f343518c7d0fb532263968861139a2afc4f88c890962232c1708a8b151a0f3435187db0ec61924645c699117e1f3c3bd4abf836a1a0c10b80f1157d322655884310c3e0f6c4e68ac90a021f6a558c495078215443b18ab0990f10c4557c3c10aa21d8c5574c8584b616ca641cbb10cad2f5e5eb82b899030a9c30e4c4f989e0ae263fc4890845305e388866098472b646118ad7182e1b1263ecbd10a0215441ed84310c3d31ee324868298f30f6c2804c13982621aa63bcb8b0fa5305e56a8c1706552b565ad8ad498eb0d6414d4c73854e04cc032854898e304cc032883095732e9c55c4c6f9776040a55dc8cb11dd2ae61ce86771572049c55d4c6d923a31ae1498aad82a631166228aad049d31a62a281110846319e30886a698cb0f4c18982a718ab31542a44c638c220e0c630c54508452bce579878f00852aae1b38aab0149317e5be827298bb12ac2f94c5b91c22dc42f04c598d8e1cda62bc8b9094210a44188c5580ca1eac09986db09720fc2629c3f102660192628c35902a9313e54583cd159b1f6c5548acd0a01305660a822e946728cc5328a6b033531360788860989721ac624c68f0196146447b4c478dde12c2622c11f0fb5310e2bc8c3b0f5531062bd8c3f91aa07b42fe83b915b130f647987f498772f3c214868f11ee1464065886b01be19c40e384f70a56102436d832f09721b1c1f8873702660e3403281630a92229c153803b0c3a0f4c45c811b09fa2ad44088ac3119e23941088c0d04fd30e63e2876c986f276c27c4c3589560652619c22918631eac0d186db0f35309e61389350fea104456d84290d1e23dc28c80cb10d6037c3d54c2f93f20e424d1c7bb13460a3a616cb5d14e20c9c31782c9118e1ca42788b53144228945274c2b95a618742bc4c29897a28641394c27954e1edc0748adb08521a3c47b8519019621ac06f87aa984b2f8c4674c23917212842148c218d1e1eac47b80df0a3221ac0654bfd97562974494834d118e096c278800d17f9307e49b89350f56037c43580cb0a3223dc347842915b62bd4208852f0fea30762c98c1b9412116260cc4fd0d5a099a60bc22f182b23dc28c80cb10d6304e06f87aa97db2fb44984ad597061e7a561c93f15862b52608cb43051a0e2255ac3130bce0ddc27e88b90d5a187455a4c0f8a9e1e7a606ca0d14222b72605ca29150e103c16a872298130ccc4984c0794aa28a45318a5f10d22fdc3f24c058e2222ea601c1b30f7e231c330848c980318dc5ffc35907752ff63c98497149d2fee27c8ab697f321641a24bf791761c444944bf5895613225f9c6e1156d2fc638881c297df19843fb88c710b21efc1a281b316d215da5f6c33300292fae498833312412b865098a11119e24fc4b98ad508b22b841d08ab5102218745f385e697d323944674aeb92d625b42bc88cf0c3a2baa5f3c8b909f92f9656984a10852061a5f1c8e504212b660c387c902ea2b625f0ca7114e62f7e1b781c5103203c25eec3cd05722aa45edc2ad06cd2f665e886a2959729c45398aca97af08dc156836707b614043ed4bd5886215441e64bd3838e02ac3b687c50d1623bc46584b10a6e2bc420c832307d60e0c2a284230c221a9c088827e97a323f43044aa9955205a2555caab01392f3e3ba8ad895a702cc5694ad78fc62b5a5e6c5fb10592ade1168ab6979716b41524bc98dfe10925e3c4e703752f161b180369787242c30b4bc1861e1dc25dfc49f02e12ef64228560977709143554bb987a202c25dbc8b50b752ed615e871c9767110408b4bb186e6012a5d7c2e50e8d2eb6239814a9757202c2964ba9841619d25d3c39b00f52e9607287b09747133c0d64ba1922e189a5cfc3190f012e7625381789737214c2b64b9984ae1af25cbc3e301792e562518aba972705dc55d4b918ace2aea5c7c24d15752e3635b8aba97172aec1da858297132aec049858294bb297455d4b8789c62aea5c2c1b715752e0e1af8aba970300cc55d4b7f920e2aea5bec61315752dee1868aba96f31dbc55d4b77893a2aea5bac16f15752dce1428aba96e32aec36e8ab896df2aec0708ab896db2aec2668ab896d72aec0d58ab896d32aec1a78ab896cf2aec00b8ab896cb2aec48a8ab896c72aec3118ab896c32aec18b8ab896bf2aec3be8ab896bb2aec34b858296b72aec1df858296b321fc55d4b578b0e2aea5aac28115752d4e2fd845306712d463238ab8969f0de455c4b4d80a22ae25a5c8e715712d262f48ab8968f0ba455c4b45957200e413b49c393862ae25a1cab90c3209da5a0c8b715712cfe2de8ab8967b0afc55c4b3b8e3e2ae259cc44315712cde08c8ab8966b1f7c55c4b3389f62ae2598c1cd15712cbe1ba8ab8965b2aec3148ab896572aec18d8ab896531e0c55c4b27957212a455d4b25957205ec55d4b239572215455d4b21957215bc55d4b1f95721afc55d4b1d95760f9455c4b1b957202fc55d4b199572231455d4b17957223ac55d4b159572) (ReplayFast.packedGroup 6 0x34bc5728c9b0862046c2148be1192a09fc25885cd12820e0c57385450846184435381111a3a14ac5048a0b0db6116446784b90b260fc409980650a9220c4153832b1a3213f4472852f0586174a55fccd101561db43e2868b11de32244fd8cc7157e2a3417088cb096232542188aaf0f562f4c29586db09720fc40998065156a23cc0c38549054e30ac5288a5515ea3344055876d0f8a1a2c4778c89157e27ec6638a8d05c2232c2588c9508622abc3d58bd30a561b6c25c83f10266019455a88f314aa061c5298acf0dae201c60f82c30ba52bd6195883108522bd42e185d2959f3344055876d0f8a1a2c4778c8913f6331c54682e1119612c455f843b030e2f4c29587ab0db612e41f8813300ca15241538c9508622abc55a88f318562d345a289d7162a274452989ad166e2b3a55ac1870a920a9c6158bd30a56319408d8ab510222d345a289d7119612c45788b1513a2294c52889ad1a46349456d86d7085220c41958b3708762b3c564893d00c22b0a564cb3714a226b45648ae300c20e1c5e64acf928a25243ca83290c62248c15788ab07860fcc22d81fd159d2b2652989ad0ff204d422f8aef055e22ac1e183f30cda1ccc567c9ab159e04140f54c8993ea322255fccd101561db43e2868b11de2a346638abf05c2232c56484b0985724dc49f894312ea23cc68c8add185613f41088a3517d130ae4b789751856099a60ec8ab0cda26aa57acadb15ea348c2978c1c95df1fe422f82af0786088439981eb00c626344c2897c986f146c22f4abf99a202ac3b687c50d1623bc39688610fb60ae46978431122222fc3248abe959f1b845678ab7186e26aa668c7ab038e14ac36d84b907e204cc0328549030e0a9c6208a5314a229544d689fb19a2305457786d7065610c45578cdf141a23cc13f84f70ce2307c16185d299bf337c66e81c70a56319408d8ab510222b0c4678c1506562cdc4cc8b4315ba084469488e50ba613f469989d900c6116c455866d1a5a116416188f315ba319408d8d290ba62a9c3db83a10dca074c3fa4aef8f56071c29586db09720fc409980650a922a341538aef14a230541958a55141a23cc13f84f70ce2307c16185d295df309c577867105c2011c27b85b904fe126c27080910bea0b3c5f088609a731cb44774d378d161f1269ac99903dd34ce2098d1895572aac15c4d3197122d5451586e3036530e6055868b1871347657787ab054e1524032813307e212e436d852b022209fa4a0c5cd0706151421186110d4e2a344a0827f0222061c2958c270ce213dc055876d0f8a1a2c47788cb05c22bbc68e87aa9a5f27bc4f98aae9a0f2e946834d2d92a6255c4d54d2b92ea346407e868f11ee1464065886b01be1eaa694c04d08ea05345618377119d349e29b8419064603140f18161054200c42ae87dd0e2e1a9c13f861115e2108c25885450b9a0e0a692cbd3100e309c0c34d2381d210443db87f5126a2a9a690c9cd17af2f5c558cacd17b131165588c449a3f13dc1034d1d8db60a9c68dc4b918a7314c2a44c8b879a1a8c3b18c8a9a3322e430e857899372f3c2bc4acb9596326c5784d1793b203b268aca5d17561e4a5edca6314be2a1c2c8872295db27d45768bdb0571344e0e3852a95d32834613818695d728f451d8a3906262ad4575881104ce2b0c3568ae9119d34460338b1f0eb52ace5468a8b155308dc5548bd11565312e06f8c4a9a1f31043d54d0d98a218da685c449069934265f6879e9a0f1d2456a4d0587ee2dac4384d03974a1d2467e4cff97562d0c67f4d0195c623040f44cff8f722ce428a4cfd96b61e7c5f68ade99f72e844a782b699f32ee45328a5f18b623d460bcc17038533de40386d699eb08dc2d84cf394ba15dc096879299e32e2c2078a870fa533be164892714e933b60b188a699d72eac52e879298c70ccc3ce4b0185c231b40f18161054200c42ae87dd16021a9c57b8c62959b2a241e68acd057133a61c28ce78d020b4a565cacb057133962148bcf0af12b064e68ac098fb1f6c2808c7d07b532264f68c8898e30fc4638832a99c70d640574c7d951a31f44f589ed0d460ae45e88c4f86ce08dc1564c7d98fa313a64ac7c10d061f6c15c8c950c9133865a7892c99b3125466c4cdd9412284466e4cdf9416284c66ecca9184d336e21883c119b315443b18ab297c31f6c53981b50c3e0f6c2808be097632ec40ee4be197c20ae448881c5117e335e324821699ab10ac1004cd38d1603e2668c1c7100e081c61384f7141a09fa667cac909613336157800b13ed332e3e084b097e713e45f94cc997561e4a663cc4507b614043ed4cc597720cf2661c9cd15820c8c2e683eb09620b8463e8ac899832ee44964cbf939e27dc2e8851b033932f6255819e997711bc36b4cb995e212c2634cc6904fd32de5e48694996b151437d820098f331e43ed4cb38f561b6c25c4cb1814a0f3455485b0995f2ffc2e04cad88621a8c3b183c0988b125411b82ad06ce0ae264ec419193a14da64bcbd70a6e106419185cd07d612c417087c1192e1a0a526c447149a0472648cbb9192131062658c40987f063461f4c6b98d6008a56cc22f15b12b066228ac098db31b41304aad955a1662655cc4508f92abe24a8aae97c327345f04acb988a27345654c57917e244415c4c15838e14ac204832f0d8e1cdc1c6848f182a))) (q (q (ReplayFast.packedGroup 6 0x19c402385b90936138404885f514722ad417082cf10c22f842188cd90c8223743ed8aa9055a2b2c25888cb11de1a2c3e2876d0156071c403878f142628440218acf177e2bd451c87db15d219c402385b90936138404885f5156a0b84167886117c210c455482ad159612c446588ef0d161f143b680ab038e33642958c0d142628445648d29023631940c34ac9971228e4547852305920c9c3ed8ae90ce2011c2dc849b09c202442fa8ab505c20b3c4308be108622aa42d882ad159612c446588ef0d161f143b680ab0f1e010c5648acf1426284443a864119360f342a88bd10d46061c6218bbf0156071c2958c0d0422284c4b988cf11ca16346328bdf088a1b9c60f8a5b0ba52f7e5df8361104600d257ac6d716862bd457481c7100e1b5c5098a110f5626fc0c38c3b0af2109c6084af58d462f442a883cd0f5627644df8187185e30ec58f8579051a018a66cccd90781326e5d58bbf171227ac3518bd10aa2276464d80a5170230ac40d818497f70a344de83890f8e265c3708af517f5307e2c68c1f18562dfc5c086c5014a03ac0448360983f163457480ab038e201c36b828d06c2208c01a4c2b975615da567cae90ce2011c2dc849b09c202442fa8a39156a0b8416787db15520ab4565878f008612c446588ef0d161f143b680ab044e21845f08431151e148c164836b0b8213645318a5f159e2ba433880470b72126c27080910bea28e455a82e1059e1f6c55482ad15961e3c02184b1119623bc113886117c216c421883c114e629c4547852305920dac2e08a6314be30ac27c8a4d156e28ac5da86e103a226bc60f8551079a27ac4f687270d460ae457f89b70ec60d9c05287a107b634bc2808bde959f2bc435189eb159e0f3427c8a4d0aa22adc5158bb50dc207444d78c1e95e32f44578855113b20f32564cae90ce2011c2dc849b09c202442fa8a39156a0b8416787db15520ab4565878f008612c446588ef044e21845f08431151e148c164812506d617045318a5f0fda2b245df8c2b09f2293455b8a2b176a1b840e889af15fe1c9c1e68c1f0aa12b265748671008e16e424d84e1012217d451c8ab505c20b3c3ed8aa9055a21845f08431078229cc5388ac91a4a29045218a39151e148c16481250c9e1fb45c08ae90ce2011c2dc849b09c202442fa8ab505c20b3c3ed8aa9055a2b2c3c780430962232c477868b0f8a1db405581c70a5603e4113886117c210c45398a711002231c348836b0b820c9c6068211142628444f589f1079a0ae43d5855106ce1b6c24a83db097221d43d0850107e204cc0c3806518ca30ec2a48579054e163457088e5088a33542a684e5006a02843628bd309ba050a66ac1c5103203c41b789d719aa298c52f84f90fca2adc5da8c990dc12b263518bd10ec6154432083cd13da2d1415c836707b614044ec8c2f169a0dbc07888190389307e24a8bd10f4232643514aff94ca297c0a18b591722119a66aca6314c2292c68a804f0cfe13e455b86e1136e0dfc378841b01da16bc66a4d2595d219c402385b914722ad417087db15520ab456584b1119623bc24d84e1044e02442fa82cf10c22f842188a8f0a460b241b585c114c6297c6928ae90ce2011c2dc849b09c202442fa8a39156a0b8416787db15520ab4565878f008612c446588ef0d161f143b680ab044e21845f0843107822a3c29182c906d613645328a5f159e1a8c5e887630aa219041e68b4513c2307c57f4d2589f2293455b8a2b176a1b840e889af15e21a8c4f583cd0aa212543d08c99936e3262578c3c114ca297c5e887630aa219041e68b45185e307e5968b4f02862d642334acf838e14ac5f08431171225fc6068211142628444f583cd0f56154436d8495097221d41f8854d0266061c0328c651876152408d8579054e34a42c68ae115ea139401a88e50ba602842228a2703662d543624af58dce20cc01a4c2b95d219c402385b90936138404885f514722ad417082cf0fb62aa41568acb0f1e010c25888cb11de1a2c3e2876d0156071c295822710c22f842188a8f0a460b241b584d9171225fc6068a6514be284c50885c50e9e113c1e681430aa2316c5ac849517a22ef443a86a30f56061c6328c3b023615e4694858d12121b9c0d98a270ba52ad64f783cd15d219c402385b90936138404885f513e61eac3518ab517a221842a8843117c12ad651c8a37146a1cb416788ef05c21a2c4bb81870f8a15e43b680ab18752f4e5dc8a6514be04a45c88740955f289c51c8b5b173634741e288ff0f3218dc49482c9118e148c2788a4f15262a3a68ecba516b633f43cf8d090c7e20ec20d88c70dc213c455b8a4f102a13e264ec7030a9e3422560cac1193934265d28b5b173634243cc49418b120cba5ebc9f513e627bc5eb4ac5974e2032569cad304cd2f3e5d0822498472d0c07d89b303d53056506827f09ee19c45d08187182a308c407832a97cb061c51c842917ca2f3c5624ce793662d0c1bf86e903d6339c1d24c3f81be30fa64ac97f03b5326e5a289f9168e2bfa572c68916d2227a697c9d90fb2135a55fc68f11ee1464065886b01be14ac40386db0dae12e459b8c70998f272c4e289db096e11ea644c8e50a5d33465288a550f563344055876d0f8a1a2c477872d10c232246638d27030e051c2c4832f0d8e1cdc1c68163114e2afc4bb897912f6) (ReplayFast.packedGroup 6 0x4da6efc8a30ba93776263870d149d28fe26384af147d376e263817d16a52f461ac802917a137661ac8523151d375e1ac843d021937561ac86c3147d374e1ac83ce95ff16d415a8afe9ba316d439889ce9b9f16d419087889b9b16d4110897c9b9716d418a4dc98b6a1fca6e3c5b50d952ca6293801b16513716293853f12f9370e29381ff185d370629387f1192936fe29386d29b7b1b1412382c09b771b141e984449b731b1445c8ad69a47233c2e983770299322646785d31912348a6dbc71110022a3a6dac711002629d26d9c71111062dca6d8c71109e2293a6d7c71104be28fa6d6c7110b922d4a6d5c711080136a611e8afe9b4f24cc57f4da58e8630ba6d1c141185d36863208c2e93ef035c4fb4d9f898a27da6cec3ef139d366e16d8b289b3307f44d54d9788c226aa6cac72b1929364e2848c949b23147c64a4d8f82b625f26c6c48312f9362e20f8bd09b1304ec5474d8785ba2a3a6c2c465151d360e053810c9b031eb453a4d7f87322dca6bec183147d35ee2ba8a3e9af3217c51f4d778ae62d4a6bac1b510c135ce3b680aa9ae30f4c08d4ad991ee2b625e5c475179535be4088bcb87422b425feca5317f934065d28d0099f32f0c67c4c079736301a64dcbcb19352ee65e188f499c32ee46704bbb97761c3a6b6cbb9000935ae5e182f697672ecc1544d69976610aa6b3cbb30e0d35965de82589ac72e6c4344d6197361e624b1c96308e1357e5e2829e974f2e9c08a4d5d977600aa6adcbcb092135665dc84669aaf2e240d94d5597961b326a9cbb90e8135465dc813e9a9f2ee416f4d4d97861d5a6a5cba1076535265d0808e9a8f2f0c2464d45978623d26a1cbbb01e935065d085a69a7f2f2c47c4d3d974e083269dcbcb0afd34b65e580ce9a672ef42b84cdd9786242266fcba1056d2fa65e181b899332f0c2724cd597860d82521cbb9032d29065e582f89a4b2ecc1ec4c1f9786185255fcbc300692f7e4e887949a532e6c4144aff93f61c4a55bcbb3109527f65d986b495e32d7403b4af59736062a5e8c9fb120131ce5a18c72985729746154c239756308a64ac9c3192934d65d28d3499e72eac6794ad5974a2b5255ecbab1579316e5dc8c5a9a0b2f2c6824ae597422b92617cb45185d34465e58d109a632ee43d28b270981341e52c8d06992f330c64b4ab5956a0e1a59eca5d16fe30aa680c999167a3402642c143104e1f12678c9f914c6297c6058cf1190a0f5a68dc4490a9531ce5d5806295d72fdc5264bd396ae2f4a68ccac309fa34641538186958f2e9c38d4ca7974e10fa625cc4b0ce21eac0e384f70a56329c56386db0422046c25c8aeb07e231cc0c34c0f96b62e941078c0e958f1eac56386db1a361c1262fc3330d512b263e389b319fd30ee3718a4c9837086c14b8aa8987b11b43e2865b0d1524ee5a983590e51348e2c9828b0822348c49d89371879348e60d8d2299db1b1c39b838d19d92ace0b08ac183c631b663680c506462b041568ab3083230ec29b4c4198821eaa632c32307d5312e3d58c4b17c92b862fa8b018122343e2708aa7893616e455383951a1d349e0a38acf959e349c5eb8b0098772f5c1704acf98fa349a553c0470ce20dc45534c27984e19c427b8a1304fd2b6e0c38a0b15b5309e0c38a0b184d2a9e574827e988b187c6228430994f303413f49439286329c5534943942209fa5f1c18714122b6e691842915b52a9e0c38a09184d2b465688aa6998727b44fa8cc29a57336469584fc99b333645f18943126e2f8266cc93f156a233a5f0c8f315b92ad655a8be101a6208419c4be197c21e8c3b580d297c300044208338956b2ad45f080010ab20ce25f0c7a30616034a55ac0d302ba0ce2565cbcb04e12b0e6068211142628442f388e510222b0c4674aa98fb62aa41568acb09622ba433880470b72126c27080910bea30341088a39151e148c1648ab505c20b3c4308be1086216c446588ef0d16089c3e2876d0156071c2958cd9159e30ec3d586db09720fc409980650a92061c1538ae111ca319422283370f56310c5d5832717122b245c085eb1856206c0c24ac9864e071c29586db09720fc4099806510621a3c47b851901961e6c56483b106d60cd40528c5f09b225fc6984c5f8d8a317c5328a5f17a22d2c14a80a309212f460a180e718b62d642338bbd165a1a842484c5f86562d6c52b8b9718be29cc5388bc5113930ee5678ae90ce2011c2dc849b09c202442fa8a39156a0b84167886117c210c466c8641066e1e8446e87db15520ab456584b1119623bc34587c50eda02ac0e388070a5603e411385b1151e148c164836b0b8213644128a0d1a462b6c60682111426284436b8b4318762ba40e388070dae2f842188bd10aa20f345a18a6514be27644df8af515e227f455b83e102862bfc62d80a5177a2cec4588490956f298c52f84f9149a2adc5da87590dc203b432a820098771a8c3d586db09720fc4099818700ca10a46328c3b0a92046c2bc82a71a52109c57088e5088a2f7c5958abf16722cec36280a516aa0b1c2d389bf0e920e2420985d297bf109c5a1897f0cbe1ee469886c4988728346918adb0852061a64dcb4b052a1242664cbc511392b265c48b2b159217ac0528b3f166a0cac0d18a5704523322564cb2b17562e24615881b03092bd65df80e7185e2d3c0a14acf95d2)) (q (ReplayFast.packedGroup 6 0x1a6c6b04f1399f63c4605b81e89e1f35d45398cd69e1b1e846b98cb5021606244d18e5b00b62d346904f0b846a25a2578ca8500ea2bc26a1ca6514c2350a784ca6f188d3c1e748897912ee25c470a8ada9e0b330c56685369e072f5c29b4f01937626fc7768c709dff23cc0308ab51bb53bf62e28da09df731e45438bdc9df3122c7184ef7946e28d45a94adb9b762b6c56b4ef5906e25a2779ca6f19553bc64b8897719022b4a777c3651c713bb665d8cb295432a645508d6a954b2a9454e8d6a9dd72c5c199825301713ba65458d789dcf083c4078dbb19113b965aa86e314562f3c57c8e4e9dbf32045694bed95be2fb47144d2b928632a46958edf1d8e309c61285c317c13b8e62b8c7a99ab102c66a4ee18b1a335276fcbe71826312470d4edd97e639a40428c1c9db728ac72f4ed99c3a306276bc9db1b2d3b5670a8c189d9b38747664ed394a23b465c28c289d9f339470d896b15a53b3656b8ec31b713b2e52a8b85181d3b266b8890f1c2a25ac70b4ec7927224f4762c8f31c4d3b0e4b58c8095c334e45708d371d8335cc6254ebf8fb2396a75ecb511cb52f465e8838b1a993aee04c8d6299b7125466d4eb9939a3ade7088c4c9d6b32ac7074eb398263122758cd731d413abe46e84951bd62f5467a8b471b493ab600a8af90c6e374c755cb551d532f3c7428e9e9d4f013c5f94c87990e27d462b4ea5990236e2751c97719c93a860e38ca90a5631547404e9f96aa350274ec97115a63a444bb8e1518322b0c6338c810a56315274dce9112ee38546dc8dbb19022b0c747cc5318ce3a3a74cca2d145e2f3a74bc9f313de3a5667a8cb115122f62507ccbb1966314c4bb8c8117cd32266448a0f0ba6179c0a64a0f9416283c56e4e939c2a2b5a748c94119d93a3e2958cb29d1b38546dd4e8b96aa29645158ad51a0618fc2998e5e9d132df47164e879c2a36ec5aa8bcf1a823a164598e4a9d072df45288235045238b45f58d149d0325dc68c4e7f92f625e455a8bcd83d22f32643c9f313de12546434cfd99fa25dc6404cfd92f225c45f38ad315b728dc51a8c2517c12f8e52b8a5b18e22f8c56d8d2317c1300e4bf8b8918052f2e03084590fea233c2e982470e42190c5e54bfb97562f0c5fd4bef975629745f74bcd91e601845e64afd94b22e8457e4ba594b22e9467e4d6f80c211643fa88cf06ee35ba73ec06108b21fd42e9804d1795340e52c8b831a0539ee5a18bab06ca14525efcb150d02003c5ef4e7993361a042be88d692c7254c340804912c539de58a851b12462f7a63bc9f9026222b463b4e75933603240c788d69ce72c54451834717bd39c64cd88a310da235a737c4c7109e02e26abc97f098e0a446ab4e6d86b20f7c05c4e6b962e16d402a85ec9cd3266c2da83f311ad399e58a85270c622f7a732c99b0a4e1b2446b4e6393f21c4421a8c769cc31c4435c80b89cbf25fc38887bf1aad397658a81a117bd396e58a819117bd39664cd826d11ad395e4fc82b118ed39564fc809f18ed394e4fc85b318ed39464bf86ed1aad393e4bf80ef1aad39364bf84171aad326e5a08c9a998f1a4c4af8cc6973f28bc5cf82ba9c9728bc5cf810e9c9328bc5cf85b695c726645d28ae2982326fc5d58c109907272c6414bb193962ec2723c9c5177e1dfa722c9c5177e1292721c9c5177e2142720cba9012d38fe5a18bab0cbd38f65a18bab00c538ee5a18bab071138e65a18bab03d538de5a18bab0a2938d65e488349c672e8c3334e319756297425a4e2f975629744314e2d96b62e943cf4e2b96b62e944394c29974a2d6c6144e29974a2d6c1394969974a2d6c25e4bb7976e25a446d4e2780c211643fa85e71add2b4647987f511122b42578c9d1089214a45784e2593a20ccc1028af09c472744388866f15e138864e8839315e1387e4e8814515e1349e3d581a31a4e162431c4c3f8f5630fc0d149418f56349c4a04c59865631641c6848e95b30cac56c80cb0a3132060c38c810af13396672818699db33b40c34e1d830e0a9c1894e1b830e10a42504e1984ce1b142b2844495af099c36286ad15ad385e13385650235313e62782b8955b0dbc02186ef0f1d31961b782e1155a319268fc36f00862ab43164c47988e0dba626cc4d06dd2c06170846d1602232c02f4c6b85c2010c63583ea99270b8420c8c6495772aec1704ae195c20b3c1704ac1828608045608c92954f050c1008aa7104e03e2687cd0f044e050a63fc143158231fa559cab30b520802669c20119a62a9a620c27f0dae347c6204c6784fe319c0884e15807615e267accf5014931b6636850d08d9384e32d846c99af1f6c66b81c498f731ec3ed4e1190320712655ccab0389383e02184190c592b3e02187c10f1d32ee5678cba93571a0429289aa9c1b1a041d24e0b8d021ce24e7c51b0ba2273a704c51b03e5381e28d823e951f04c439f8a8e949f04c42198a4e9c0b04c42e34e03826224ba53ac449034e29d2700c4490202293a5a9c4490d822d4a6ffc4490a8537f622482ea9bf711242ed4df988920f5a6fbc333069629d25b9c33300f22dca6fac33301822d4a6f9c333044537c619987849bdf0ccc1204ded819204f44d5497d81921d4c4be4c9581920b2c64a4deb819223426f4c0c90bad379e06481e49bcb228c40189aa985f228c2348c2e9bc7228c10a4de19146) (ReplayFast.packedGroup 6 0x3c727c6ceed137e3e3471e8e3b15562c7c2138bd317b23f0c6424fdd981a27040b284d71956042c6234fdf9c2e30344ed816513823f2a7f1cbf31fc63f7c7ee8fcf197232cc29581c70dc628ac5f98d7318f2311446e8a6314be3ccc7768f7b14a63f5c1258fd89fbb09446064fdf9ef2243c7e78dbd181a2b0c6dd8f2f1c293f8e70b8c0d1fc63f347ef8eec9fc73de44878ac31fc632e45fd8cb30a56071c5f98fdd136a31e45318a5f05f63f7c7768b7f14a630ac0068df9149a103c5ee89d91f953f8e1288e189f9b3f346274fe1997231f45098a11147d3f7e17d89b5197231e462288dd0cd23f2c71d89a9107e34a27eec9b51ae632e463e8af7070631e462287a114e629c45da8759196a19547e98fdb9956311a7eccfd518753f5e65e8d5716d230aa7eac9b7197231e462287a118fa2bdc1c18a7314e22ed43ac8cb50caa3f4c6558c469fa7275c08584149fa3294c6154fcf8dc628ac5f98a6314be2d547268df9136e30ec0e88bb5135e3f2a7e6c3ab09023d6a7c9cf79181a35c47c98e149f6326fc7d84fcb997231e462287a114e629c426b8fc982163c9a7e3c9db197231e46228c7d15ee0e0c5398a711e1a3c9a7e2c9bf1f193f0e56683e11b413f066228bbf0512039c5ee8c8513c23dc27dfc43b1e4d3ef66fc8e4c9f772b0c5f38e1d190235c47978c0c9f7338bc144848b15513dee1d5848115513c8e6298ac317ce32044ba89731c3a35c46068f2318a638746b88f7b18193e0e7c18d469dcb2df46154f7b9586314c76c8e1d1b762d545f38c811ae2310c5068b971ef631c451586e314a22e0c7278ee51bde2be46048e9f15aa08d47424fb7996614ac0e38d731a6e2aec5458a8d1e993ed65da85ff19ba1b7c65a4fb3817627646d04fb1967238f2760ccd3196a3b02558cefd15613ebe2b58acc9f5b153466e8c1f0b1a17147a64fab92ea25cc7b64fa992ea25cc09080b703d13d9e7b38f889f4f25d44b98121016e07a2758ce1d1b75334e2e6838315d2334c65a8eb09f4b2a1c5544d019a023162600cc011ad13e8e4d98b391c793e861438cdc9f1f337460f858d1f1d3e7e7cd8c0d18a63e2c68c4caf976632bc5264f61961a1aec6c84f9994723e62674c9c7138a2fa26f3c95d1a32379c7908ce91e9d283e5748ac3197633dc50781c71ae634dc55d8a391ec13e7679c8f8719653e6e7bc890f1ae2385c70e8a3918a638547ccc9771f113e5e7188beb1e153e5611a8d269f2725d44b98f79121e284c5068121016e2f2a7c8ca8717b93c965618e1d1a323c946dd4f23942628347914f8f97b217145664f8d967638f2799cf79121e35c47998dbc9f1725cc4ba8d429f132aec6598f879a6e14ac6b981c69e6f35c46598f369ed723744de895b1ed638f27c2cbbf09a236445868c849acf17045ff8d669f0730143304d139d722fec79c8d371a253e0652786b09eff1f845544f7d94c6297c5264f7b92ea25cc5098a0d03a60b0c6b74f3997ae31f455d4f3d937a3cf479c4f79928233b26a1c5030b8607a2791c7251e45392e6a18e4a9eef3c6c7878c45190e31e46598cb90a56071c6b98d3715762a2c5468cda9e63256c4b7896d1426283469485c31e613dd607d8e3a9ee715ac7b74f71969e36827b7cb0512c236427b6c7e7118207a27b5cb1d1b213da671e89b9196631c27b3ca8d15163d966278f5b9eb62f727b1cac31ebe2f9a7b0cac317ce32cc6298f5f990225ac76c4f5d996233d47adc9eb17b13d664878e191b763d5e4b58e149a0326c46804f559376135a7a9c961118636427a8c0bb1b2226a46d04f4f93661f1c71d4f4d97b22f527a5cc11132e2afa7a4cacf18f2311446e89bf1c792fee5398a711e513d1e32a84149bbf170c2818d6e9bcf25d44ae89bd1686379c4ba897312ba26f45a18993132a072471d81e9025e0b4c6ef8b131cd226ac2d58f469bcf34a42fb865d11e2379c6ef80951c7a2fec58d888f1db93d1e4478abe9e8b32cc29581c71ae634dc55d8f43938e271455f4f419e363c3c6438c389e7f31e46278c450f4223744de8bf31c7603ec0b68bd91a2e2b3279ec8dd137a1f1c71d4f3b9cc612ec6964f39997221d446e8bf314e629c471d8427132e2afc2e28d211956311a799cac91c2a25046764c399472311463c8cb3197214ac55d8c39038d3a4678d8f0f158625dc7488a0f1d36321c70a86691ae230344de894d12b2192c573494d9a521c944a68ae69e6b3cd47998cb31ae23cde6298e1c9e6b2b0c5f38c811966314a799c9bd158632cc6298e1d1b762ce4799865d1bbe38f2799c97512e6284c5068f2517e6257469487251e6325346b74f2f92ea25cc5098a0d0b86140c6b74c0d942630345068e7d9a4624e449e893f1cf933fe574852b19fe33da796ce1d1966314a67fcac31426303463c8cb3188a314c33488dd1c3a34646b88dbb12e62b246918bf3137a257467f89931a513cae4e68cab15593ca64e68f279956311a75aca731d69344e6b98d131965343e57b838315d2343c6428eb19d622aea792c97512e6284c5068f2112b23c8e3258d6e9e4326d40898d289d733c6c5398a711d713c7e29d8aa8959f3c6c5398e11159d3c764dd83cb09ad3c6e5748d3915c234dc7584f1994ca297c5c98d589cdb2c5c7364f179cbe24a46b04f1596b62e2451487491cbe393474589291c02)))) (q (q (ReplayFast.packedGroup 6 0x2aac7e28eed18a63d8a7f5cfeb189d3c4e5a38da09f5f3c8c4bf8eb5197231f457b838318f231147d78f1317e63d8467d8f85197231e46228bfb0ca22aac7d88bdd172633c27c2cc851ae6071c2958cb318a63d8a67dcf1317e632e47918c79188a19a467d8cb918f231147918f1317e63d844b08faf12fe3ad463e8af707062fec7c28c850ca22aac7f08fb117ba2a1c7c64fb193b615ac7f2cb471b413c4e7d78cb91e4625fc75a8c79188a23745fd8ae915863c4c51482d514aa3f947d88f131e4625fc75a82d5145229547f28cb9136e31e462288dd17f6313c5508c531dda364467c4aa19e4625fc7b14fb19ae6071c2958cf719663ec47e28c53155638741638dba9e2732e47918c79188a19a47898cb91d6a3c8c5508c1712fe31e45fd8a6314be3f0465c8eb51e462a8460b897f18fa2bdc1c18c79188a298c52f89d91fc2092c5268bbf09a232145a78da09f832f742078a4d1fc2092a789cd73038e14ac79b8c0d05f63f9a6c8ccb913b23ebc7918eb518f2311446e8c7d15ee0e0c5fd8fc5155638f43288b1f190a09546d04aa19f5e32e47918eb518fa2bdc1c18bfb18f2313c6228ac314c6297c7b08aa11b223c4c52d8fc115562e0432882c7185632140068d731bf2071c605852b17ba32cc7b98bcb98a63ac27d7cf2312fe3ebc75a8bcb05aa28a465c8f2312fe31e462288dd17f6313c63e8a1314e628445388a3f1e4625fc7dd8d73038e14ac6598c531ec528fe7c18a55081e3f945ee89eb17b23d8c6bc8d7d147e314c6858dff1c0611747768adf1a9a3f147468749153e2aac6af8d049f5f2fcc7dd8d73038e14ac6598c531ec536464b089b711ba38f471d8b1d01f636447d78bd8979732e47918c79188a19a45e58cb91e463ad463c8c450cd22fec7808dfb1e0232e47918eb518fa2bdc1c18bfb18f2311460b8f83177e3e14268840f135232145ee8b4f1b4137ee6b981c70a563cdc6068fe712b62ed47c18bbf081e36445ee8b2713b236825e5cbf31f7633ee6b981c70a563cdc798cc0d138205947984fbb997231e46228f231ec225844bf8eb518fa2bdc1c18a1314ca284452f8f85190a316c51f84369f07298c52f8f831499305e65c89b71d6a31f457b838318f231143d08a7314e22ed43ac8cb50caa3f4c6558c469e0332e44db8f231d6a31f457b838318f231143d0866914e629c47808f370a56071c6b98c17176a1d6465a86551fa63c9a550ccb918f231147918f610cd231f457b838315422ef4791896f12da3ad465c8c79188a07dc3348bfb1ef2243c5098a0d0ca2075c5558fbb1b7a2c145a08cfb04a22f2a550cc851ae6071c2958f371f7730341198fe6982f31e46228f6112c231f457b838314ca297c7c28c1719093fae14b821b1eb533e65668e3b01f62f627c6cb931ca93c4e5de8f2312de25b475a8cb918fa2bdc1c18c79188a07dc5fd8ae915863bb467b8c53038e38746b98c850ca2075c5558dbb16822c147894c179a8e305c62d4f01981a05947f34bcb816e2f2a7b0c9611ec13f9e60689b51fd33cc46064f239d6a2fec65c8c7915863c8c7f48f231d6a3f9c7918eb5197231e462288dd17f63c0460d8f7b15563f147768f7b15d232e45fd8c79188a237460d8aab1f8a33dc0e38d730dc60b5463e8af707062b0c5f38a6314be314c70e8c8114aa3e341258c0b15522f7467c8fe3190a075c7d48dba99f332e463e8af7070631e46228bfb159a2a6c7f18cf919093c067918a271d6a32e463e8af7070631e46228bfb14e6298c52f8a0d1e0232cc29581c71ae60b543718feb1f763bb452d8bef1fae35ac12580070842302c3918aa917ba29245528aa1153e38bc006862f1242342c6fd8dfd1cbe37bc62f8adf16d22dc45b08b5916aa2e7c6428ba7191a3f8c3428aab1fba38ca7f5ceb50dc60b544ed8cb917f632cc29581c71ae6289c63e8af7070631e46228c0316e22d646788c8517ba2d3c1f08da09fcf29545138a6314be0b5461d824b17ea2e5c56f4fe99db2314c7f48fcd1dda28a416a8fe69fd30b545148cb915863b646298c7d142628445318a5f14aa3f9c7768fe10496302c6c3848b1c5e36bc3174fe795863b646298cb918f2311446e89411ef2243c7d889bf1c7a38645958b2f166e349c62c8749046a2e927f2ccb918fa284c5088d791afa342c5fc8d63083638ba799c6e318763f0e7eb824a9f1b289c5fa8b9715bd3f064ed8cb918f231143d08a7314e226dc6558c470fb22d2472d84d70dd21e2c1bf8da11a413f761fc8d3a9f77276c4df8f938d263f2a7efc7d91e4d3f8e5a589db07c23682746ccb918f2311446e8f7915863ec47a78e8c9e033c8c5618c531c3a3c046dd8be71f523202780ccb913b6289c75a8c79188a1e845fd8c4314c6297c5aa82d50dc6300c72f8d57058e24a4317824b1556302c3918bdd14962d1c56f8b3d1b421d240d88c711e02028c26b4eeb9dd62dca791ceb5197231e45fd8f79121e3c8c7f18fdf04a23e4a7efcf79121e3f7c75a8f23197231e462288dd17f63eec60d8aab1ef63f147764fbb997231e475a8f23188a1e845398a711f76276c7ee89db14562fec65c8c7918fa2bdc1c18cb30a56071c6b98fc1188a23746278f79121e35c46de8e1516aa397c7268d570c5e37e421b8f8d197231e462287a11282298c52f8b3d1496295c3918c59176a) (q (ReplayFast.packedGroup 6 0x2a1c7eb8fb504961c8a7fbcab11c663fe452d8a2917e63c8c65c8c79188a21d463e8af707062fec6278ac317ce298c52f8e1d19023fdc7198bf31e4632e463c8c4510ea2fec627859d1f1d3fde5558b81185600343178d0b1bf2276c7c78bbd19f63fdc6b180991e6e2efc2e28f909e6f21d455f858d050e2f645538f3715993e467c887229e6f2d3c6d04ff794522fcc2998e5f16aa22546dd4ff9997231e462288dd17f63fe45558ff718a63f147764ff7997231e45fd8c451e462fcc7fc8aab189e21d45618be7190216747c74ff997e63fe46298fb11dd93fe65f98f23197231e4622887518fa2bdc1c18bfb189e2b0c5f38ae919023ec47c78cf71fda071a558ce3317e63c8c65c8c79188a21d43348c7d15ee0e0c5fd8ab11ff2314c6598fe10a56071c6b98ff7197231e462286691c662fcc5588ff918a632cc29581c71ae63ec479b8a531fc210dc7918c7d15ee0e0c7bc890f170230ac0068ca1153e276c65c8c79188a1e844a08a7314e2270426b8b97178a38a46558c590876311a54fcc0d1c2e230c7b08f6f153d3fde5558f130b3a2f7460f8a87177e113c7fb4ff99586387476c8d711e613cde65c8c79188a19a45618cbb1dda3cdc6298f311db12ac67198bf31972276c5fd8c79188a1e845398a7115623fe45588e33145632e47918c7917e6311443a8c7d15ee0e0c5c08ffb18a632cc529852b1856071c3178d731ee637ec60f4ffb95862f9c70e8c811ae23cbc6064ff9955632ac62387d916923afc26b86eb135a305a558ce3317e632e47d88bfb1e4631e46278c4510ea2b0c5f38f3d1dda071c6298d73190226547c7859d15553ec64ed8cb917f63c8c63c8c4f188a1e8446e89bf1f6238f40768b1f140a2ac24caca2b19722fec7918c79189e2fcc62288750cd231f457b838315862f9c70e8c811ae23e3c6068bbd12ba270467d8d29190a26542278abe9fef39545c98c849feb164478c4ff19c2e303251fccb918f231147918e3317e621d45618ed91186167460f4f3d9e4632e463c8c4515862f9c574852b19ee32cc6298e1d190235c479e8c0c9fe733ec6424f259452295465c8c7d14c2298c04c8c071ac62a1c31b8bf51b0e2e9e5ff878d1ad138ce71984931e453fbe3018c0d1ae2387470a8c531e9e3bb2719ccb918f231143d08bfb14e629c44db8e331fde2e9c7f08cb9136e2fec7918c79188a21d45c08f25177a307c5df8bdb159a27647e54f25936e32e45fd8f25159a27647e54e339c662aaa5edc9b7197231e462287a117f6313c63e8bd91b0e0dfc5c680ed135e39525d3cfef174e32e46c58bfb1e4631e45618d4d1dda071c6298d731db22f6c7f98c531c3a35cc4db8cb917f631e463e8af707063f2c26e8a3f135e27646428ca517ba2e447f84ff38b3a2aaa5edca291e4632e463c8c4510ea31f457b838317f6313c60f82c5017632145668bdd17b22a1c7da8bda9fe3164472b4fef997226dc5fd8c79188a1e845398a711fde323465c8ba71ace289c52a89b71e4631e4622887514c6297c5c08c2b001a32f46fc8ff1136e32e45fd8bbd1e4a2b344ec8fca9fe3307c5df81d1135e3f2a7f7ce331555359e6c58f23197231f457b838317f631e46a68eed038e314c6b98d191ace3fb42ce8aaa9acf32e47918c79188a21d463e8af7070629845318a5f183e33747d08bbf178232d42ff80991ace29327f6cd73144e2ef467d84dd19092e9e65c89b717f631e462287a114e629c45d38fed1d1a32e46c58cbb14a631f45098a11170230ac6d7862e974f38cc5554f25800e32e463c8c450f422fec6278c7d17b2361c1bf8b8d13462f146964d8b936e32e463c8c450f422fec6278fb101f605b45ec8d1715993fb665c89b717f631e462287a114e629c47f68c8d197228ac79f8f0114a626dc7918c79178631143d0887514c6297c5c08c2b001a18bc4908cbd1bf22be46f88c631b162e0465c8c79188a19a45de8dfb1ae6071c2958cb318a638746b88c0d174e3c926c5cc1f19ba2efc5e081d11cbe26bc5438b7116b22d5407684d715522f1c5e2848b1b1634b43e68d649fdb2aac719ccab188e275c3ec84d69fbb2be474f4ba796aa2e5c6a04dfb94562ef467d8f23197231f457b838309ba3212780ceed18a6387468c8d711e5e303251fcac3112a137451f8dba9abf1c9c6424a9f947e36f2746ccb918f231143348ac31e6e32cc7f38c531db13cfe65c8c79188a23745fd8f791e9e38546b88f3f1819353665c8c79188a2374574852b19ee32cc7a78c531a312f6e5c98bdb0b2237e47294fbb971a398a60bcf2317f632e463c8c4f188a3c4c5668bd910ea31f457b83831ef22b0c64f8abf01121f0c2c68d191c2a314c6dd8cb316aa2cf4295862f038e2fc46b98c17190928fe5e98c849ee72efc2278e5f16b232127e0c24b16b2355a67dcb59110e33ec6ab8436982f3c8c65c8c79188a21d45fd8a6514be2f4c5558f1317ba2e4c6a98bbd077a327a6c8ccb918f231143d08bfb189e29cc538854d136e276c07684d706fe32ac5ec8c47159a274c2e28da099f32fe47284aa1873e2aa27c6c28717d13ec665c8c79188a237471d4f859c2a35c2789c5c513c23c4a67dca6514be2d645c88d529f5f3c8c65c8c79188a19a470e8d71181a34644ae88331e413c8e65c8c79188a23745fd8eb51e4625fc7d78fcd1fd6) (ReplayFast.packedGroup 6 0x2aac46e8fc49eff1f646e849939e46283c4ed897f1f3630344ae81651326311463c8acf1d0e3a4267fcb3b1c793fe651c8f23141e2b0c5f38ff913da27c475c8d1318f2314c30f8c451c3a320446e8875137e33fc2a68f4b1c7a113c5158b3b1672343c74a8dbb025233ea67fcff91d7231e4622827514e632ac4e68f2312fe3e6c51c8f1b14e22ab467f87cb02ca334c60681b112363dfc5888b591922343a67fcff9139a29cc6558f1b14e22ab475c8c79188a23746898c531e46283c67f8a4b1b2133fe7918ff91d7228e44fa8abb1a6e35cc0e3897f1f3630347438cfe9ff33c8c4bf8f9b141e276c4df8ff90a9a379c6068efd1e8604bc1698e0d09ae042c6e84ff99e46283c7fc8693137e276c78d8f0f18ae2b0c5f38fa71f5e3c8c6218c4914962b3c7a48f391f3a2cbc59b8d37172e31c46b98cae9f4f12546228c87187231e46298acf1c3a32047d38c4518f22b3c16a86e3092a28ac4df89db14723c8c5318a5f16aa369c7268c0319ea37e40eb8b3b1816343c71e8eaf07c22f527d3cdbb1672362c09782d31c1a135c6e887d91f4e33d27fccf2312fe3e6c60681651ff231e45678e871d213d0e51c8f231e363c3c6438abb1a6e35cc0e3852b158630e46298e1d188631246c58b2f166e2ce46188c711b7608d4740c7491d153bf62a689bf13b63c6c7878c571e46237443a87a11c7a38ec0768b1f140a3bf47408c531e863eda740c9db137e237471e8b1f1dfa15343d080ed1c76281458d887516862b0c5f38e81190227dc4ba8f4f1e9639d40428d969bcf15344ed8f1b1e1e25744c98c871872314c6f34993937e2d0c33488dd0f4234a471e8e3b01da255458d8b2f132628142ab8d971c8239944174bcb9e462f2c5614d8b937e38f25e5cacf1e923e7459c8bca9f5f23744df8f231ef22b0c6c88c531f3238546dd8b391c7934c64338d309b2326fc5618e1d1b762ce471e4f7f85aa1b8c5158a6314be397c72686611bf235ac6058f7e995f3a2c0e3852b1f8308d46184a4b96aa28ac5318a5f0dc60b5472f8e4d125237e43918a4b172e2b7a748cf2312fe3e6c6068a39141e17341c18c611d213a1e5cb86e314563c8c4bf8f9b12823de45618a0d17422d5472f86a502be18fc79785691a3231645c18a5115aa08d47434aa795862f9c7a78c809e6b3e646404e919d222aec7c38f349bbb2b0c5f38e1d19022b246dd4fa78dc60b545138ac31b4e3e9c6dd4da796aa0b1c6014fb193722cdc6394ff995862f9c5768f231ece314c640897f1f363e2c6064e338dc628ac6014f2399722fec63e8c7915ee0e0c7918e331ff23d6c5558fb117e6369c7ef8bb50c0616bc6ee8c0d1e4a32d46b981c70a5632cc6298f629bbb3de44878d711c2e25ac70a4da79ff23ec45298bf3197231e45fd8e331eb62aac52e8f2318fa2bdc1c18c4514c6297c7ef8bb50c0616bc6d38d71181a289c7928ddd14c6297c4ec8b471b422efc3938a4d1f822a9a6eecbdd152a2a4c5268c0704960c0c6ab8b6f1bb92a6e5b48e5e9b4f294c5f98c791eb62aac63e8af70706313c6228f7914c6297c70e8e1518a632cc29581c71ae632d45158da714c2298c52f89f913b22d1c5548da115322a6c5df8cae9b4f2b345ee8bd9152a0dfc2c688a5149a369c12588bd197a355c6938b691a9b08a468a4fdf94e629c47ef89d71956311a7efc9b7197231e462287a114e629c47ef84d69f6332e463c8bfb1c663fe47ad8aab1e4631143d08875189e29cc53889db0a9a3c4c5668bd91956311c3ec8b491d7e268c3758a03157d3d6e627859f0a763d6a798cac31ae23cc460c4f1f8b3e3c7a7f9cbbd1456167426e8ff315553fe67918cb918fa2bdc1c18ff91f622fcc6a681c71ae636447d88bf31f5e362c7768c531ec53a364db8d73197231f457b838318f231143d08a7314e217fc65a86551fa63c9a7d8cf23077a3ec47d78eed18a63d8a7fccf2309263fe45f98faf1d1a362c65d4ff99e460ef47fc8c531f623bb27fccf631f5f3c8c65c8c7d15ee0e0c7d78ff917e635340e38d731ace36465da85af1e4a32d27fccf23077a3ebc7918d911ff13ebe7918cb918f2311446e8f791f5e2fcc7f78faf17e63cfc7804faf9e4615347d78c531f623bb27d7cf23197231e462287a117f629cc5388e1d1f5e35c460688331e7a071c6b989db132a27045558fdf09ad38ce7918e3317e60ef47198bf31e4632e463c8c4510ea31f457b838317f6313c5318a5f156228a47fb8f6115563c4c5668bdd17b22a1c51f8c5319663f84295824b038e35cc2ce8c1f1f6a2efc3914a3f9fee3d8a7b0cab11ec2296c7fb8cb918fa284c5088b81185636bc3174f619c662fcc7918cb918f2311443a88dd17f6313c7b08aab1e262b345ec8a3f18a63bb459d8e3f0b3a281c66e4a3f99722fec63c8f6115563fdc51f4f619fee38cc5f98f23197231f457b838317f631e46228ae915863ec467b8eed038e314c6b98e1d1db23d4c4618f611ede2c9c6428dbb1f662e445e98bdd020e2a1c2c88c769fef38cc5588a2917e63c8c65c8c79188a21d463e8af707062fec6278a6314be3fe452d8ff718a632cc29581c71ae6305c65c8f2318f23fdc6298cb30a56071c6b98e3315623fe452d8a2917e6311443a8c7d15ee0e0c5c08c2b0c5e3dcc7f68c1e982f2aac789859d182e2b345ee8bbf17b2))) (q (q (ReplayFast.packedGroup 6 0x316a4aece871e4625746298f9d159e3fe47bd8a2712fe296c5318a5f05aa1b8c7eb8bef0496302c5548aa51c5e00346858b9715bd25765618be71c3a32047438ac312ba00343178d0b1e5e289c7fc8a5b16aa397c2998b9715bd3cbe7d48dba92bb3fe47438a5b12ba3c8c7cc87a11586310c7978ff91d0e296c6218b5516fe2cf46798f1f15522aac5498a951e2a276c7aa8c709e5f36ec7978ff91d0e296c52e8b7d1a2a30ac6798b97155d3cbe7d58c7092bb31e45678f7b1c5e30ac2458b6b19e22aa27aac0a31ea92a9e7fc8a5b18863f9c1e58c709fcf1d2468384db1ac13a1e7438fe71e463d5c3ae8c0c9f17370c6664fe79e363c3c62b8f231ef22b0c7ab8c0d1fce3c8c7ab8c0d1e363c3c62b8ac317ce3e2c7918f571ef22b0c5538f231eae25746064aa7954e3c8c7ab8f2f18192a9e70a8aa718313e2e7bb8c531f1632027f3cbf31fce3c6c7878c5719362fcc7918ac317ce19a47c58c8118a625e44a64c9b9eee3d427f3cfe712b630647c58e149ea32b0c5f38c531f1632024a6c9b5129a254c6a149559c1a0a8a553c96f12da350c6064ec18b9a0e0c760495d8cd225747918aa718a625e44e08d2912aa350a553cac317ce32044ba89731a853f9e7918f57181a3de45618f6318a63ddc3348fe71e423b527a2c4dd1a1d3cc62ce8cdc92f328e44bc4e879d0e3cc27f4cbbf073e221c5ee8d0f13b23dc2799cff91ef63cca7cdc3ab1f87120466d4f319e462b0c5f38f57181a3cc47e18bf31e363c3c62b8ac317ce3e6c7918f57181a3fe47bc8ac30cd23fa47f38f7b18323cbc70a4f9b9eee314c7cd8c809e632b3c7ce8c531f1632027cacde30cb93f0e7918f57181a2b0c5f38fc31e363c3c62b8ac317ce3e547918f57181a3fe47bc86691fd23dec7988f8b1c293e567bb8c531f3632027e1cacf1f3a314c7e18c80929b34a44aa8d429e673fe45298a2b14c6297c7994e879e463d5c4898c0c9f8725d44b98d429a3333e459e4fe99e463d5c6068f79158619a47f487a10cd23c8c7ab8c0d1ef22b0c51c8a2b0dc63e6c70a8d1918a63e744e08fc312ba3a1c6dd894d1f113fa64e08fe918323e2c70a4fc39ff23c8c4cb8a531f853e6e7918f571f1630327abcf791ae23d5c7cd4f8596362c646cb4fe79ef225ac7c28fe69ff33fe47ca8d1318a63d8a7cacff91f2a314c7b14f759eea33327cacf951e8a25c478d8f0f18ae3c8c5078aa717e626cc7bb88dd1c7a38ec58f8b1d01f63d447db4c1b969e370a7b8cc451ee22f727cacf4512d625c478d8f0f18ae3c8c5078aa717e626cc7fc8b431ef23d8c70a8c531ae23e747bb8acf11ba3e54606895b1c7a38ec7b58b1b01f604146cb89ff1f6d3e5678d8f0f18ae314c7bb88dd1e4625045538a0f17e626cc5618a2905aa3e8c71e8dbb16562cbc59b8c590e923e545d24f459e363c3c62b8aa717e63fe45618ed918a63ddc46e8f449f071d246844bff94ce29a46b549fd8e3219544fe4aa7954e3fe46898c531ec530e664a80949f3f27846d24f4595863fe460c8f23141e3de47a78e14954f1a4c78d8f0f18ae3fe45538f231e8a3e743d08f23141e26fc4ed8f1b14e629c426b8e11021631327a2cff918a63d8a553cf7718a63d8a77ec43b1d6d25e64bc8f889ff33c8c5078ff91dfa3ae46898c79154e311277ecf23141e3fe451c8a2b12fe3e6c5308a631dfa3d145da86030b5e30346698a55174d3d167918a3914562fcc4d98f1b1e1e2b0c5f38a6114c63d147cf8c87187229546298c8112ea3d3c09782d31b92372c7068bb119f6334c2ff8099180e358c4d7863701da2ffc5e38d689dfb3c6c7878c571e46283c7fc8a3914562fcc5618be714c6297c77e8bb51f062ed47918a2b17e63de45618a6314be237460d8f2315862f9c5768f6718a63d3c6404c1b98f22b3c3718c3b0496355c5aa8ddd18a63e6470a8fa31b753e0e24a8c45190e30e463c8c53159e387464086e318763d3c1258c05025e1ccc6ab86611c0e38245888b5916aa343c6dd8b391f06306c67a8f7f19353e0e7918f831ad62ef42108b0119bd3bf678d8f0f1e46283c7fc8a2b17e626cc5618be71dfa3c8c5078ff914562fcc4d987a11bce31e456786e3132e092c5fa8d5716aa3a4452a82d5172e2b7a77ecc45190e30e463c8c53159e32043718f4f05a638344cb824b17ea355c5aa8e9114aa0b545cb8ade974f02646038d63150e18dc5d38aa899f70a1c32a80ad13f92c063c88b00932f28e45f98f1b14e6298c52f8a7118761d6466986551fa63ada553c8dd17e6314c5534de791ba3c8c5768f6718a62a9a7cfcbf31e363c3c51c897f1e8a321c61c8f231f3d3d1679188dd10ea3d3c68c8f4518a53fe651c8f23141e2b0c5f38ff9137e15346f389ed13e23ae46898c7918a6187c6228c8111ba21d471e8e3b1e9628ac59d8997089e3a5466e8d0f177a33ea6f3c54d137e276c791897f1f36379c6068efd1e8604bc1698e0d09ae042c6e84ff99ff23c8c50789bf132633fc3498f4899ff3c6c5398a71139a27b44f88eb9195631e4556861f188a306c46e8cff1d293d267918c4318923d2478d8f0f18ae26fc4ed8c1b1f8a324424a8f4319ea04bc1698e0d1efe135a7a4cacf1e922f2c79c8f9d165e2cdc69b8c711ae61d246574c91937e276c78d8a7314e21e8426b8e11021631327e2cc79188a) (ReplayFast.packedGroup 6 0x3fd45f98e871e363c3c62b8bb50bfe3b047d089cf1e463de45618be7164e3cc45938f2312e625d47cc8ab69e6338546408dbb18a625e47c48f10939f3d8c6298f770f42195475b89a2964f3e847918e871fea3c6c5f985ff1d8219544db8bb515862f9c5398a71164e2d547fa8bf31e463a1c2ff8ec11e363c3c32a89b714722ed46b48a2918ae273c24a8f310c5e397c5df839f110e2f5468789d91bc6345a593cc8118a63d043d08fd31c2231326f1cb4f1bc5273e5f989750caa26dc36787a119f63f4c5d889cf08a93e867918e871fea17fc7608bb51ad22fcc5618be718f23e746228c530caa1b3c43a87a11902268c14380ad1f42183c6924d699d0e3c8c7fa8bf31e363c3c62b8b6b1ad23c8c7438ff517e62dac5618be71e662b3c63c8f9d18a632044ba897318a6387462287a11d0e2b0c5538f111b7535a67b18c531f3a3ddc3d08aeb92823d8c7fc8f791586284c5088eb71a363ba45758b7d16fe31644268f5895d700345148bf31ff2296c5318a5f19e6345420d8d851ac6299c5754d1b97e626dc7918a291ff2296c5318a5f1a1637e468d8d630fca35a45934aa797e626dc7918a291ff2296c5318a5f1f7a00346858df91942346c6b187e51ad22a9c593c099135e3b04384841496d73c6c5398a71176a0b542ff8acf1d8231e432a8c45136e1e847e98cab15593fd63498ff49f1328e44bd8f889feb3c6c7878c5715862f9c7fa8f7718a63d8c6408b6b164e3c6c7878c571fea3ddc6298ac317ce320470e8aa516d63c6c7878c571fea3ddc6298f6315862f9c6408b551d0e289c798862f0a66397a552cdbb12ea25cc7884b2795863c6c7878c571eee314c70e8b271b7625d44b98f109edf34546798aae9c6b3fe452d8b7d1c6a30aa593c9db188a3c6c7878b551d0e289c51c8c7918ae3ddc24a8ff914b63c8c6218f311d6e00343178d0b1bf2397c56f8bbf0e9231c44dd8f15110e2f546878b4f09ae378e7068da29d6f3c6c5398a7102163ada6f0cb7f144e296c20d82291d5a3582798cff916fe12547438a5b1e363c3c62b8b3d19e63c7c6568cf50b1a3cc4458859d0b5637846f1895d9a2228044d14b6b9e363c3c62b8ff51eee314c7b18c4518f22b3c5b582d51d0d2dae5b58ff918f22b3c7bd8e87144e296c59e800d1a162e5c56f4b6b9e363c3c62b8f7718a62b0c5f38c8112ea25cc55bcac318a638747888dba9feb3fe47438a5b1ef22b0c7fa8ab714522dac7438f231e363c3c62b895d15863de47fa85cd0706318474e8f6318a628a44a089db156e1e8443a8ff914b6230c7a98b271ede307c5888ec11eb22ef404c8b7f154a350457d8d6296d7306470a8b6b001a342c5cb8ade96d72b0c7bc8ff516d63a1c4ae8ff51ec628a44a089db156e1e847fc8a5b142628445bf8aa51a2a33cc56f89291a1636bc7748c4b1ae63fe43d089db1e3a31645be88751d0e296c5cd8f1b1e1e315c52e8f230b9a0e0c7bc890f158625ac7d48fad1c322ef426e8aa5190a34745ab88ff15f92dae7d48f58956f3c8c7fa8f6318a617341c18c611d3a2b0c7bc895d0f4221d43678e871e363c3c62b85ff1d822c9c60c8e15050e337455f85c510ba3edc02d89a30c1e2ada593c9db10ea230c7a98abf164e1b7c6d08fb699d332146b94c0b968a365a7a2cf451f5218bc6dd8b551cbd3d1651c88751ff23c8c5618be71c3a32041438fa91b762d545bf8d5719e610dc7a24ff59d0e289c4ae87a110ea3fe452d8f231ef22b0c5f38ff51f3a3e6470a8c8118163a1c3d088750a6620546744c0b981600346858b9715bd302e4ed89411e3629cc5388c0b1ff2296c5be8c2b19e62aa45498a9519d1302e62c89bb18153fd67438a2712ba3fe452d8ac317ce314c6408ff516d600346858b9715bd3c565318a5f073e2a1c3914c0b9dfa135a7decff91f7a2cf2674cf2314723fe45618ce913b6250452d8b551e2a302a674cdbb112a33a455d8d371ae6071c2958cb29a9b2dd46a64b6b98a638745138ff914b62b0c6218b6b18e22fbc7de8fab1b752fbe7fc8ac3167a3eac6dd4fbd9ff2298c52f8b5516fe33cc5548a93152a3ef43914b6b9ff2296c52e8ac316fa30ac68a8cf3155e1d245b54e35944e3fe452d8b5b16fa3454679841b1552358c5498bfc9feb314c70e8e87144e28e443a8ff914b63c8c56185330bfe3b041438fa91b762d545bf8e5f1aae18bc21b8cf31e8b2aa466e8ff51e892dae7d48dba9e230484788495d9e4625747b18c531f3a2b3c7fc8e8714b628a416a89db16d600346858b9715bd2dae7918f631e363c3c74382d5145217341c18c611d3a25043d08ff914b6315c5b585eb075612047ae8e3518a63c8c4a083370f423fe452d8b7f1a2a08a46598d270a562cd40e38d731a6e2aec5338a69154a2b7c4948bf517e211745f78bb916962ef44588d5a9c6b38d47fc8a5b1a162e5c56f4e359c6a34545be8f5496d725047fc8e8714b63c6c7878c571c5e30ac2458b6b16fa2e046788c591eba26ec05184d69eab3d5462c4e358c0a145c045855b15863de47ac8b411ec6314c19b81f71ff23c8c2e68a61142629cc5328a11141a08a46bc8d271c9238d45338a69189635745dc8d73177a34dc709891f1606337a552c74918173c7462c4d6994c2298c5e386551d8202646b44bef8b9a0e0c5328a5f1a6e321455d81d714ce)) (q (ReplayFast.packedGroup 6 0x2e7e6228c789c3f24146148c351c3d2a6e56f8ba5153624a2563cca7158e02a45cf4fa5841e2df464e4d1994562d644438e5e97b72f6c6b04f4594520b5456f4bdb9a162dfc0068d149adf112c1ee8d6e95d332a45748db8942f285c6a54fd992d632a47ec4fdf94560e7c5438fcb949e39427eaca2b16aa294c5bf854f1ff218fc6048ca11cbe24841cf8cf31b09398658b8e609d673acc7434fcf97ce2ba67598e1a9fe729447f8c80f0a9e2b527fcc80f15a93f666108ce49fb7304c56c4f7991e635ba4cbc5911ca939ee5978e7a9e8317ac6644d9b93c627a46cd4e879c362b4a7c1cb831f053ab633c8a5517063272763cec7184932267638c889c8730847514f1f9ea2298c52f8f1f17e6390c7568e8718a63d043d089971c863a1c51c8af707063ab46298f410f423c7c5f98f511ef229cc5318a5f14e232cc29581c71ae628ac7ed8cb30a56071c5158d7317e63d445318a5f0f7203ac7768eb51f72092c7ec4fdb9c2a35c460688130a6226d475a8eed1f72092c61d8bb50eb232d432a8fd31fb5265e7ab8f9d181a28ac4098531136a2b3c5078fb90496265c5da8c3a9c873c7c7bc8e431ea23de45618a13142232e45fd8c7d18f23fe465c8bfb18f23c7c5f98f511ef22b0c5f38ff11e3e2fcc7a88f79121e263c7f98a2b197231e45fd8f1f17e63d445618a6314be1b8c5748f79121e3f3c6de4ae9981a104c5748fcd14a63ee41258c3b03a22a1c554848b1c5e18bc72f8b551b7638746298cb30a56071c7ea8d7295d31b8c5158bf315d22b0c7768cf718a6071c70e8d731b762d547268df91faa3df27f9ceb50dce0a346068d711b7a38745aa8c5319663bb429581c71ae62fec65c8c79136e28ac622887518fa2bdc1c184931fe63f2c7ef8c9913b22aac5df8acd1eb6355c5ed4ff19c2a32046b88dbb18a630345aa8fcf136a3ad417984771dda294c5158fdf15563d6c7e58b3d13b218bc7f88bdc9ff33d8c7ac8d7d18a62fe47fc8bfb197231e47a88f79121e25ac70b8c0d08261b9c7a24ff99c2a35c460c8c0d0cfa0e8c7a24e439eae30347218ac317ce3fe451c8f5115863e6420986e718a6283c70e8a531b762d545bf8d19159e31e47d28f1b1fd13fe66408ff918a5390e7b18c531c8625d44b98d429c8738547214f1b9e3629cc5388f2a9f4b294c5158a6314be397c726862f1bf233cc7d281d09a332d5451586e31ef634627a2ceed1d6a3f345298b3c9fe30e7c72f4f1f9e3e3d447bc8ff112e625d47884ff19c2a35c43108c0c9d0f3d447bc8ac31d0e3d447bc890f12d613547f84e879c2a35c460c859518193c7e7bc8ac317ce3c7c7ab8c0d1d0e38546408e4318a53c7e78f89db02ca27047e54f1f997231f457b838317f631e47a88f79121e30346b88dbd1c3a3854629896b131e32cc70b852b16aa071c6b98f1f19722fec6068d711c3a314c659852b038e35cc7bc890f1c2a25ac70b8a2b16aa31f457b838318f231145e186e31c9e355c652824b1e8a32147f18c0d1ae238746298cb30a56071c5da87591f8d3f8e78a8bdd1fc62aac7f58da69e3f3ad41468eed16fe276c5298f1f177e0e7c4438f7119093c7e5fd8cb918f215346b98a2b188a21d463e8af70706397c727862f194a30ac6798f1f15522aac556859d19313ee67bd8a53197a3ee47eb4ead9ea22b0c5f38e1d190235c426a8c0c939f30244908c2a9c872b0c7fc8c1912da25bc6a14ff99f1225e46a14aad977e113c78c8c849e471c54799c9df1cb53d165328a5f01ce075c62d4e8792ea25cc6a14f519ea23a1c75c8c79188a21d46898c5314e632ac4e68f1b15862f9c5388f6319023d147998f231e8a2fcc7438d1318a62b0c5f38c8112ea25cc7b1897f1ea23ae463c8c4510ea09d43678a73195627b44e689e713c63c6c5388bb505aa17fc5568ec1050e19540568cfb1a4a2ec44028dc903d218947fc8895160e2fa47418e429ff33d147438d1318a62b0c5f38c8112ea2fcc75c8bb518f231143678a731956273478d8a711ea23c8c16a8aad0bfe3b044b98287015a1954692880503d23d8c70e8ff9188628346dd8de107ba31c2799cf33139e2ab2741c32d198937865bf8a2714b61d246f08e831a2a3ab40068ca11fcd3d165618e871a26314c70e8f631e8a3ef46dd8be71f5232027decf51144e3fe452d8e871d7231e4622827518fa29cc65589cd13ce3c8c78d8a7116aa3ef43178e5f177e1b8c4438aad1a62343a7a2cf511d0e344c6298f63144e2b0c5f38c811ff2296c70e8eb918f231145398cab139a3c8c78d8a71176a0b542ff8533155a3d147604f519e463d5c6068e871a263d42698c4dd1a61346e15986e895d719544db8f1b14e629c45678c79188a1e847e98cab15593d9e3a48e289f4332f472a4ff593be3af2743ce871e363c3c62b8f231fea3e847b38f6318a63e747bb87a115d53d9e7d08e871fea3de45618be71ece31e468d8f231f3225d44b98ff51d0e3e846b48ab71e463e6455389551f19346e70a8c8118a63d043d081391e463e244bc894114522fcc7fc8a5b15863adc68d800d1f7a38d46808dba9ecf3a1c7918fa11ad22b0c5f38c4515da3d9c43a8c531902273e4ba897318a638745618f8d1e2236ea7c6ca3914523fe452d8f2316aa3ef4006862f1a16397c6b18bbf110e02646878ec109ba10b47c64fa19e46) (ReplayFast.packedGroup 6 0x1944094881f169a383c6368bd509262f644d1854101c62f1c02d8baf19ba2acc7498bb31bea08c260bcb831c513d8663e8937199e31f449b8f3d1ec214dc60b8bb505aa17fc7078f0f15162a3462b8c8b0f42312c6b98981021632fc4d18bf31e662d445a68ac117aa016c5ec4c1798fa24dc6658e111452305c5f28a3d14763dec4eb8f61191628f451d8c7f021638fc75e4f7b98ce14ac6598c531e7e24fc6128add17c20f746388b850ec2083c5d24e3f834a38fc4798df5016938fe5368a67175a24945264c179e1e2a345458c7d126e3cf462b8f5d1ec2322c51e8a3b182e3c3c5468a8b18fa24dc79e8c571eba333c4798c8b0c663afa60bcadd1d8e3cfc6298cb30a56319c63f8ccf0f2e3afa7dac37f0dd13d867878c7d126e3cf462b8c8b0f422a345458a6d14d6299c7b08fb511e6305c7ae89d71d7e1f645d6834918b62fcc3ea89b71bf229345da84d6982f3ed44798c17170a2e1c71f4c17982e2fc45358b9114ce353c5ab8fb511e63dec71f4c1798fa24dc5c88ccb1c222a3454586610976114460b8a5b17a63ecc3274c178cc23d8463e893713ae3ed44798ccb1c2214dc5348a67182e210c7b9815f1fc13dce78e8e0f05aa351260bc63f02be3ed44798c291fc238fa63bcc7114b230a2749c9d711e628e474980b71d9a314c7768fa51e393a4e0a78e92942b358c50a8ade97a72b2c53d8d2c9f6729a453382d51a89281e5f283dd18e13c764a08c8b0f4228e42498f1d18b202dc7664e3f87ba250451c8c59016e3b327dacced1e1e250463e893719963d847088f3d18ae2a345458a6b14ce28f451d8a391b5a2b745a9863f09763b1c3ea8f3f18b62eb47da8f5d1722353c5b48b571eb2213462c8a59108625a45408d549f6b3afc6454fe196ae19e46a04f3383123cca51fcb491e453d8663e8ccf126d3a4e6768a3904263a4a7fbc14f1f453a4e1468e92956328e47768c53016e3b324caca6d14ce28a43914f3d939a333a79fcbe714723d7a645cd391e1e2a345458cdb1916315a53fca7f0a713afe4eb8b491d7d3c065c085eb18553fbe5c7865115e2359e31e8d2c9df3294c77c4c8999b23222732cbe71f4e312470d4e41992631e429b49f79fb232a47594e279286309c56e8ec719523f3a669ca5716fa2ed475a8acf1f3a31f46298f1f1ec6289c349870919a602646b18c070c6e06a45fc8a8719e63762721ca5716fa397c3178cf298f7273478d8d1f126d313669c8ccb126e29c46264f0f9a723c3c49b8c7b19953a866768a391d912b864878ced928233b269ccd391a6e35cc5708ea11c8524fe49e893911e624fc7134eaf99b232247578cd90e4a3222757c64b1d8933fe4a18c2719fd389671280b499f333e46754ee3939a3b8a601cb5d150a38027d7c9751d1f3a3c7f14fa79826319c67b4ab7956e32046598c529a3f347c7078a4b94de32aa6c8c7e11ad52db65b68bce9dab0a341098ed4995f365c0e08d3498732d3c7cf4c9f960a25841de8895118630e464f4d0d9a1a086279cca2905aa358a798c7b91e612b1e2fc8ac69ddf2cbc7774bcb967638f270cce19112534065978d009f8b294c6ae4e9b98262b62553caa71b7137465138eac9f7b2be468e4f49944e19e478b4f2f944e3e92553cc211c3524de49b8aa71a6e35cc4a18c2717c23cbc7634e7b936639ea49bc5cd07063184633852b126e3d247de8dd11d36170c6448a291f8a2f946598ead07ba31c2648c4dd19813f1649b8fbd1ba22aec7518cb31f8a0f746384e9b9e9217341c18c6118ce14ac74d8a391966314c05b8ecc9d3717341c18c61157602dc74d4fc59706296433c85cd0706318455d8e9d144e32727edc905108636d27a4cd371ae63f646548943184e2c0c7638add1d6602dc5748f49144e3ab41ee8fda9e9334dc6b98b03126e170c6444cff9d8e2f824c9c9db0d263c726e8c5cd070631845568e9d157628ec51e8f439d8e2b72748c70314aa28a45ad820f0a9e086423f8c511b6218dc40a8af49bcf2dc472f4b019cee020a6e7c0ad050e373a7bfcc09002a1c0c57a4a1b943a286c10c4be9881620f45f4494d94a238b2593c12f05a639a44d54d898c7e2c9c6c44c9b882638da797cca91f9d36266048d88960732a47e74e1396aa296c6788d5c9a3b2de468e4d5d96fe33ca678ca2b001a18bc6858e5f1eab14cc56f4bb9973e23746118bd89f57286c5e74bef982a28745e74afd910e04a47ee4d1d8bca2f3a70ccc5106692bee5be8c28997f26dc66d87a1092632fa7a3cf47196932fe26b89a313b2275c1bf8cbe954b2cc45524fcb97122d545158fca9c672d547194aa5909234d27e3c213051a3b7a66bc41307463b7a6bac6e70cfa3712645c9ed13e2322c6ba89cd19ae31ec7e34f819f0213fa563cdd319c62b1a7a0cf4117fd378e07580811da93cc670a888b18312c9e5438db09a030d9471c4e359466353a4aaca2b0dc63f727c6c54f1c593f765aa8fdd1c9d2a9e2e6838318c235a455d8a3b147a2f847638fbd18ce14aa55bcc670a553b1e763893f184935a667e8c531966319c2954fbd97ce3ef44b58cb318a63202698ca8500ea19127d2ca551f493ef67de8abb12ee32cc7d4cc531fc53ef651c8c551db13bc67788aad946e28d47638adc9f8f29bc6264fe399022f9a4fec09b13f93dee1078a2914aa3272795c1051839))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7c5138f629e0b29cc53883cb02163c9c79a4cbf9ea232fc5614f659efa3edc0f44e41999e27347b28e409927333c6498e411e0a302c6224ed5999e3902676cced1da9378e6768de29b13333c6c44ec999da3b2269ccaf31a71330e6678c93198614dc4d78c79188a3bcc63281891df62d340858e5a9a1f333c6874f5999da3d62635cccf0b9a31ac7818e0e990f333c6324f0f990e3c3a570cae11b7935e66678d789bab333c6ea4e1599da385262cc94118b135ee6678d7a951f333c5474d85999e36126c3cccf1b0d37666678dd89b6f333c6db4d7d999e35f270bcae11c2d36be6678dae9917333c6494c5798ae3c3a55dcccf15752bde6678af69f6f2b0c4b98fe29efb2b0c4ba8fe2997f0a347f14f9393b63e4a533c70919692a2e65589d7188d3ac651c8eb0951b276c374498193da27c474a4a399ea22b0c0758fe298fb3d4456187b91fc53ea65618f51029e03ac7768fa89e6b25045618be7188631c462c8f351ec53cc66768f511e622b0a667cf0f199e31f451c8bf31d72315c4c08a8d1516299c75b8cbe94cf333c78f8c7d197228e45148a5517e6299c5b58f7d04962fd45cb8ade94731a4c51c4ff5924a3fd251cc9411a72333c5398a7118fa28e47b18fb718b2322c3d089bb13b63bf426b4fb798fa333c65c8f1f19161e847db89db159e33b463e8ccf1f6e3c7c52c8b5b14723d4465c8ac31bc63b547ac8a0f1a0e2e0c3a48a5d145218fc6508f83174a003440a8a691a292b3e56782d517da333c78f8a5914e629c45be8df3001a2fe46508dff0fee3d044b44df39e1e33b45be8ccf1e3e296451c8f6318a631f475c8c57158629cc6458337151a2a2c7808d4d1eba349c59a8a29174a1d247ac8eb70752356c7088b4918992fb650789bf1d6e135a534c83b1b613ede7db8c7d199e32e45be8a0f199e31f464587a1137e276c75b84d69f6f3edc6678c7d14d22b3c5f68ccf1e3e28a452c8a7314e20fe456f80151a1637cc28b8fb317fe215c6644bed9e3e28a45cb8ccf1e3e29645f64dd39c223132534cced18fa333c7db8f1f14b228e47a88cb9158628345468a8b14d22f0c6f18ed51eb2283c5c18749145208d456f8637002a06a46e98c7515f230245fc8e051c522cf43f685d90a3a392c5724fb79e1e28e46678f6318a631f475c8c5719723c7c5398c8b0f4226042ff8ec11d6e268c708805b189a3edc5a68f32999f333c2958cb318a628f479f893f147630945f08f610b863222667cc7d126e333c6768f0f151a2a2c63e89371e7a315c51f8f5d194a28e47b08fad19123dec05b8f5917062e5c51e8ea1147624e46918add18ce332c70888430ec238ac31f8bf114d631fc5a88c7d1f8e322c49b8e931e6529ae5358a6716ae2e440948d4e947f3d847d68f7b12923f1c6458a3f18fa333c49b4af1972a2bc27e3cf0f19da31f429b89371ec23eb47bd8a8d15163cf462b8bf31f8e3d744c08e93197e383c6448a391f4a3c3c51e8ea114763d847bd89391a462b7449b89b718fa3a4c6fb8bb5194a2a345458f3d18ae3f1c7ae8b850a6e260465f8e0f0a9e29445348a6710ae2e5c7168ca10a2e35127d2cfa5058e02dc7ac4fa59e1e2a345458c7d126e3cf462b8f611f5a3dec7e38f5d194a2e1463e89371d2629446658c8b199e38444eb86331cb6210c77a8b2d1acf32846b34fc798fa322c5f28cce9c3f2e145c78e1e9f5b270463e89371d260bec6fbcc8b0f42135c6fb89db17e532964a08a3d194a316479f893f147630945f08f610b8632227f2c9d91fc932967b083dd0ad23dea503c2291c6126c64d88aa49ef73a8451e8a3b11e639f45f04f619ec228f47bd8c531e7e24fc51d8c25140e2f827b0c93718fa14dc7b08e0f147a3dec6298f3f127e28ec6128add041e29645f08a3914520b54381854f15ea00546048ad5016e3b327b0cf0f147a3dec6298f3f127e28ec6128add17c23d845de8c7d126e3cf462b8a39194a3eb47e38a291f4a3ab45584ca59e1e2a2c5468c7d126e3cf462b8ca5130232fc5f94df7936e322c3d08c7d09ae275c6674ca598fa3a4c49b4fad8a9a2a2c5468c8b10ea28e460f8fad11863b7a4cac5c51b413a4e0858cce9ef731f449b8ccf196614ac6338f7b1d2631fc6458c4b96a2275c3cb8a6d8216396a7bdcf0f18fa24dc79e8cb30a56319c62b8c8b0f4214dc4c08a8d15162ed42ff82d51566383c667810b197e268c5f9805b1e662f645a68bd49d273c3c63e89371e7a3d8462b8c8b0a6e2a345458a3d14763a4c7bd8f0f1d2631f449b8f3d1ec22ef462b8c8b066e1e8429b8a8d151629b45338a3d1476312c63e89371d2632cc2958c6718c23d845de8a6b14ce04a440f8b9118da124c4ca8ca51ab22da46678a3b147a37d44798c0913a2275c6fb8f1d14b2210c614499599161e840688c7d0a6e29b45348a67016a08c44ca8a4d150a311c0c4810b134615045e38baf04062ecc5594c4b9eba312c6fa80b5132a2934542854d1e26311c5ea87d912ba2f627bdce0f0ca23d747bd824b1bb623cc5f28cce9ef7322c63e853714da299c4ca8a4d150a311c0c48ebe97cb18cc75f4c4b991623cc62586331d7d312e63e8ccf126d3a4e7878a2918fa24dc79e8cb30a56319c6308f61177a315c64587a110ea034429b8a8d151629b45348a3d14762eb403a8c4713ae3afc0858f5d1cb6) (q (ReplayFast.packedGroup 6 0x12547bb8c531d6232fc5aa8749141e284c5df839f15522f5470989d9169e370c4468dd394e62fcc4db84d713ae374a728cac31d6236ec6298f991c293f5e7eb8e5494273cd45be8f1f14b23e245c48b5b142639447278e4317f22aa47728d15152208a47754a6594e633c47ce8d391f1232e462b8a6514be221c5ac8f191aae283c21b8cbf18b635646298bbd165a2e447bb8f87066e2cec6ad4f9d972e3e7478f82d50dc63cd452c8f8919e232e462b8a7314c6297c56f8929002a06a46028d191cbe30245fc8c3b1e2a343c5b48e2915522f146798a0f18fa314c7bb8ff51c2231327cec6e31e6a3c7c52c8f8916aa3e72678cf3514a233c45eb8f571f121b8c5aa8f9d1e3d3d5e7ab8c531ec53e7672f874912523d127abcf5717e63e747c98cf11e6a294463c8a1314223f347728daf0c5d3e4e77689bf1f252f5e6788f3514a22b0c63c8a1314222f5c6298f5917ae314c659852b038e35cc7b78f5717e62e7c57b838314e629c47e48b6b17ae314c7b78f5717e63c6477689bf1f252dae6428ff51956311a7accd7d1eb22fe47988b6a97af2b0c70e8dbb1f6e3df47884f6f9eae2fcc7ce8c531ec631f45078b971edd33c66788bd71d6a378c6788bd71d6a3d8c6298f3514a22b0c7a88a1314222e0c78f8d7b1afa36bc6768a290e9230245fc89291dda358468388ff1a29378e7a88ac31bc63d625ebccf11f3a314c7b14cf19eae2fcc5618fcf19e23c7c7ab8bf317ae2bdc1c18d731a6e2aec75a8c010bfe32d47e48d20980315345eb8d731a6e2aec78f8f891e6a29445cf87a115ee0e0c5308a631f92268c5e38d21196a02646008eba99e3071c2958cb318a633c475a8b971ea22b0c6598c531fc6263478f8f5717e62e7c46e8f35188631247b78a0f137e31f471c8e8b165e3f0278ccf891e6a221c5ac8d571c8610dc78c8aa89edf3c7c7c48b891e6a29445ad8b7d1ede00345fc8d0b194232ec6b08e2d102a1a6c7004f6f9e6a2df478f8b8914a23dbc7724cf19e3e2e2479a8a511d6232fc5c1874916aa33dc7098cf11dca2abc68a4d218a9a2e7c3d089a313b629cc5388cab00b6311c6908b4d13293d5e79a8a5118f22e7c3d08b5b15ee0e0c53189b7191a3d5c7f48b891f123c7c54d8fe91e3e3e246468f3514a22b0c7e78b9f11ba298c52f8fb91fd23c7c7c48b891eae32344db8f3514a22e7c3d08b5b15ee0e0c5318a5f1e4a0b543718cb51876195412586b1186a2fd46ab8d6316d2136c1818969149e2f144d7870908293ee66b981c705aa14ac61d8cb30496314c61a8bf51f723f9c6ee8cf695373ad454d81c71ae63c9465a86550b5e345c0768e8d17ba26bc1cf8c0706063e0254dcf1f15863f3c79a8a0d0a5632cc6298eb1197e378467b4fe99e3e3d5c79a8a51158631e47a88a1314223d8c6bd8d7d1b5e314c6048bf9125228a47f38f591bc63cc475a8b6b9dda3f347724f47936e2ed40f88f469d633ac45614f579f3a314c7b18f351f3a314c7ab8a0f1e3e31f43a48a29197e31e45288b6b199e3fa25b5cb5516d62a6c26d8f169eaf3e746298fb71eae3df46a18f9d18a63d8c79a8b7d17ae2aec69b8d73038e14ac7ce8c531c3a32345288c79189e2e7c19b8c4318922b0c5068de11b7628e47938b6b14523cd45288a6314be342c6fc8ebb18763b046698aea9e4f00347938d4d19e62aac6188bd911623c326a1cd4318193c361d488bd1a213c1659d8e389e4f3cd47ad8ee49f13289c78f4fc994e629c47e44f7d9efa314c5618f891e3e25bc4ba8e151832289c7938f3514b23c147868f93137e3bb45be80991ac624a40d48c0517f23c546798aa89e1b3c34782caf707063df46298ac31f1232cc29581c71e3e35cc5f98f25136e32d432a8f049e4f3c7c7be8c5315863e24659852b038e2ed42ff8f0d1d1a2fca786c9db15ee0e0c7be8c531a262b0c7c48cb9196614ac0e38d73196a06fc62b8f7714e629c47868f269e0b2b0c7be8c531f12344c62b8f770f4229cc53887091fa63c9a792c5ff1e493e264ba896f1f123efa7c3ce9719662aec7c34a8f82ca135a79acf1f1e6a32e45cf87a1151e2ed45398a711e0a2a2c79a8cb9151e3c142ff8b9f0f422ed457b8383188629cc53889db09ae26ec6388cb30a56071c7868cab188d2a2e5f989b71516135a79acf651e6931f65618e1d18fa36ea547ca8f1eca3cd27dfce1518312a3e7828c43151e3efc6388cb30a56071c4df8a7314e22ee46558c46977335cc65c8b9f0f422bdc1c189d70dd2135c3bc8cb51f263c927dfccb917f631e462789bf173e1e8446e813914e629c459b8e391f7e34d45dc8acd13b21ba426b88af17e632ac0d88c47169a36827dfca7314e23efa5dcc9bf173e237471c87a117b22ee45028a8d17e5255e4ab89531b2d32ee5098a1103522b7c5138d7c951f2e5c6218ac3151e295465d8b971eda314c5528f5707ba112c5738abb1a6e35cc0e3852b196532ee5098a0d197632cc6298e1d1efa3edc6b88d6e951f31c462c8e1d1efa3edc7768a5b181606a46858a8f1e2236ea547cbf914b62a3a7b2cf5707ba112c5738f651576314c69b8d73038e14ac6594aa5945232e45cf87a1027226ec5cb8adf03523c145fc8d4d1a4e2a944c98bf29edb2b0c70e8f7d1f6e3db46dd8c0b0352342c5fc8a8f967a3f147b18a8f144e2d5454a8e4c9817) (ReplayFast.packedGroup 6 0x285c60c8d131ece322250bcf3516aa3bdc50b8e9e98ef314c70e8dbb1b722b5c6448e1b18ee2ab2705c139188a39bc78787f9199a382c4ff8bf7136630dc399813516863cac79a893717ee30dc3998139188a39bc78787f9199a382c77789ff141a30ec76a838318c2319c2958cb3179630544d98c57195a314c70e8ccf010625ac3e38f4f1822104c7078da51e6a0a5c5df8c670a560b1c61c8bc509ae2ed463c88431c66344a6d2cdbb1b722b5c6448e1b155a289c64e8c709e573e7c4c389891c76362c58d8f2a987330e46448da51d0e2ab451386791fb936966598c4918e230c47b380ff194218f46824c399e6a32cc6298be71db2386c6248c71186203fc682863d000e3bdc62e880f1d3d382e5fb89b3027231147378f0f0ff2333461b87331c1630e47cf87c7165227646d14c39827231147378f0f0ff2333461c8e6b1b4930e661b87331bd2276461c8d8a934b36ec6444da5986e1ccc09c8c451cde3c3c3fc8ccd17ee26cc5948de913b23692594cb1f1c7139ae09c8c451cde260c7878bf70ff233346f48b4305ea0d947358b29169a3672594cde9165204d25e5cbf7136604e46228e6f1e1e1fe46668c57186e1ccc24a8de9026a2d0c67a8eef16762d1c5e58e6b1c7226347cf8983130e2ca659489a51b493e7e79a8139188a3c3c76a838318c2319c2958cb318a62edc3fc89671b992fde09c8c451cde3c3c3fc8ccd18ae12546f48bf313c22fdc67a8b3b168e3e7c3758d99090a39746ce4d99827231147378e0b0ff637a46ad87151b392fde79a8139188a283461d8e6f1e1e3b541c18c6118ce14ac6598c150ff233345f989e118a62edc6f48bab17ee2f9c70d8c711b3202144b389a697ef3cd409c8c451cde3c3c3fc8ccd17e6278476a838318c2319c2958cb3176e37a45d5893f17ee02144d34bf7941a30ec60a8d9917ed269e4d38c39963e36926ccc9371b3235cc09c8c451cde3c3c3fc8ccd17e6278461b8bb71cb2315c6568ccf1daa0e0c6f48135168626fc60e8c39164a2c546428e11188e383c48282971fdd2fde09c8c451cde3c3c3fc8ccd17e6278461b8bb71cb2283409a8b4318e226fc60e8b13181723cc5568ece982b2e1c5c28db918e2386a6cccf35027231147378f0f0ff233345f989e1186e2edc72c8c3b141a2d0c4a18c2719523f3c5538e9b19fe3b1c5288b1312be2b746cc854f137a3054644863f1ba236ba61dce8f186e1ccc59c8d8a9d1f3cd409c8bb7188a3c3c76a838318c2382c3dc888b1b1e3a3c49f496792e6259a708c9e11bd217146d24a0d986e1ccc59b8d8b027231147378c57141a04e46228e6f1c22261c6f48d9d18ae12547058a8917aa27745a68da2941b32b409c8c451cde37a46ce8b37137230dc041873313ae10ec71c8a050dd138467088139176e3c3c49f8b37137230dc39987f91b9a263471c4e119e6a04e46228f0f1daa0e0c6308c670a5632cc6298e109ec731145378c789c232cdc61b87331fc6362c59b89b9186e1ccc4c68e38976f3cd46228f0f1daa0e0c6308faf19b1259e7f1893e9cdf24dc4e68f09999e3c2463c4ef1951232b462b4da7938a272c23d4aef9c823b8e4f789f31e99332e6658c871dc627345558e971da9321e49b8a6f188e321c5768cce9f7f25c44bb8fbe95a3322476382c303a62b424d3c9a713422bba5e1cbc31b4d339e5d58ce69c672f0c7194c9d841e295464e4f23969206247914d01936634027b3cb8314b23d9a7bccab51ef125ee4bd8ef0962f2c5c7374e6b92ce39aa730ca311cc127264e489e7176d31e66658c791c21333e63c85369fcf29647f34e919d222fca7efcb8b1fbd3c5e5138f169e970a347a54d0994b2342275dca551d753d265aa8f4897b7296c5ed4fd5999e3f5267dc5af19f53c7e52d8c2a9ed70e8c7b54ef594a23bd256dc9d91b41303e52c8c0e9ddf26cc7774c3987c230e2772ca571dc935365298d4c9ea33d4456d4e8994ae3a227a8cf51127d3b1666c8ec4955b33645564f5f9ebe2f9a76dcb55073e3b6a525cc8b1496321a52fcc8b0a6e2f7463c4a63892a3c3c64b4d1397f63a1c6598c7097f725ac6598c7119c9332e66589379e6a24da539cb3b18453d466dd89731c293c2e5288b771e153cd65cb8f351ea229445398bfb17e6344c6298a6314be3c7c7b18a0d18f60b5461d8bf718153d4678f8a731a26314c5fd8f351ea23c6c7588cbf0e92283c7b18b551426384c5504f5194e60b547a88ac317ce344c6298c81131626347b18f8917f627d455d8d371ae6071c2958eb9173e17744f28f35188631247db8d03174608d455c4fb79586344c6298fb71c3a3df47888dba95732ae46184cf19dca3f0e6798fc294e729cc6788cb915ee0e0c6308f631d3a314c55d8d371ae6071c2958cb2941b3c7c79a8a0d1d6232fc6f08a0e94e733c465c8a731f3a34e475b8f351e3e29647c48a6114c62ed42a685af174e3b0275bceb719e232e45328d0f14e63e7469c8f1f18ae3cd47bb8cf1197229cc7ce8d391e3e3cd43d08fa9073e2aa47288cb91efa28e462989791e21394672887491ba6384c4ed8a0f137e135a7d4c7a119e232e45398f9d1a722b0c7d48a1316aa3ac462989791f3238546dd8f7d1e213ea679a8f1f14b23e245ad8f5115863ea450789bf051a385426b8dbb135e276c5aa87491f962fcc1818f169eef))) (q (q (ReplayFast.packedGroup 6 0x2974529800d16a6289463c8a230c5e2dfc7378c5719b62a1c6d88b5f14fe248457c8de9124237bc57c8f2b1d0a3922795cb97179d37a65cb8d4094ff248462f800d1bfa294c114860714fe329a49dcf35141a0e0c6308c670a5632cc49d8f51146a314c49e8e1d1ae22edc6b74ea996fe2d546a68ea892773cd4506838318c2285c5568e65146e28d449d83351bd2311441b8c789bd32e5c7444ddf8fb231a268dc43b18d1261679a8a0d07063184633852b1966314c7664d8b9e6a28341c18c6118ce14ac6598c531c3a35c45db87e71b15339e4eb8ce69bb73cd46ed4a739c363b3c4d5cbe7155926a61d18c18942f3cd4506838318c2319c2958cb318a624f450b89a91f163dd679a8a0d07063184633852b1966314c70e8d71176e140c2e18f789f173cd4506838318c2319c2958cb318a631ca611ce7d15b926a679a8937142e28341c18c6117e631147378c670a5632cc6678c57092a3a3c4d48e0f05aa308c7478b9b17e626cc5a182d31c1a3e2c7ba89d90dd20acc6348b15169a2f7c4d5863312c53dd65f98c451cde26cc74782d31c1a04bc7878ccd06fe1ba44eb8c689847308c63489d91eea31145f989b316862c545a68c7914e6261c4c28dc31b4626ac4468d1a94e73cd45f98eef141a0e0c6308a291366319c2958cb318a6306474387c7189238e46188b2b166e2e5c3038ba51ea1308e5ea8ef1150e103c6118a7316562cdc67a8f5118f2086c4218fbb0c7e3bd27c5cc4517e626cc7378e8f05a638340978f0f1f1633341bf86e913ae31a27c5c2d31c1a116c5f989b31686276437482b318d22c545a689ab1312370a7bacf35188a39bc62b8bf313662d0c506838318c2319c2958cb318a6125471e8f4f1c762c7c58d8c19020a05b407d8ef117aa2764374888d1b86262460e49a99e6a3a3c6228e6f136628341c18c6118ce14ac6598c531e1e124c5e48597111a14d47068deb054626a45fb8c19042602ec7ba49a99e6a37ac6228e6f136628341c18c6118ce14ac6598c531e1e3d2c60c8abd04262c7c58e8e3b192a03ec4d48f8a97ef0a347a74e9f969231a26facf351286309c5818f42942f3cd4506838318c2319c2958cb318a628dc56e8a351c3a35c450b8f351d1e28341c18e27145635cc51b8a351bea00545f989b31d3e0b4c5fb8f35126e28341c18c61188a389c6b98c670a5632cc629897f183228dc56e8a3517e638746b88ccf176e04bc6e48dcb1762377c73e82d50bfe37a47074bf79c1a2f243848ebb19693a7e79a8a0d070631845158bf318ce14ac6598c5312fe30643e38a37146a36b431f8df5002a26cc70e8e3915922cdc6f28fe71ea1285e6ef8e7c9793135c4eb8c689d1f042c6344de999f632d26efcf35141a0e0c6308c670a5632cc6298a35127a38746b88bb71bbd376e51b8a351bb5292e7778c309ea72c2c1098f529f3f3e7c5254f099e1224da7cfc93715da3c22634c937188a3d8c6678c4693eb3cd44fa89cd1966292c6344d8b91823de2506cc451e1e3b5272cce6918393d466388e1b17ce2fec5568e869d8738746dc8ec31ea1379656b8b9d9b762ab249ec96d12e63062634cc690a55365630f8e6f18ad39c679a8fa69e533ca449b4e799e6a319a639cf5f191137066558aed19152c9e51a8c5598aa3d7a531cf3519523f3c67f4fb193e227ec66d8c56940b38ec79a8a05084e27ac5f98b431f622374169845b176e298c706838313b603b463081b10f7a319c593852b16262c8c6598dc118a63b7a7d8ca0509d2109c5a18fb118e62c6c73c8e7112de3652738cf350f4227cc5f98e7117e626a43de80ec9ce3276c3748d9712ae2f147388d8d127224f45ce88f300c23b7c6bb8c5318b2323c7858d269cf33cd458d89eb13e62fcc5db8a630706276c6308c670a5632cc6298d9512ce25f46c78d8d0a6a39e407687bd1bc930667f18aad19022b4a6c9cc711d0d3b7e4798fe3155a3b7a6cacbf313b62c744b08d951cd2165c60c8d929b2b2fcc4b089db163a2c6c6f28ded1b2a14d460cc1b101d9382e5a18139026a30dc3998bb71c1630645f98e59141a26fc4ed8d8b1c762c6c2138c1d12c23e7a506ca0d178a30dc09c8bb7183239645f98c451cde020c6f48135168626fc4ed84d70f7a3a3a506cc1917e628344b08c3702722edc60c8e5917e631147378de9026a2d0c4df89db1d1f367458a8c1c941b24dc79a8139092a31147378c57141a3c3c76a838318c2319c2958cb31c1627ec66d8e8f199e2f247078da919ea2cec61b87331f3e26344df8e3897930a341098f9e9b5330545c68a870436103c7dd863f0ebe12ec69d8d2d058e1d446dc8e1b18e23bd47858cb6983324dc79a8139092a31147378c571c1630dc3998a7319ea03ec4d98f0f1daa0e0c6308c670a5628346678083184638ec5958b3918323cd449b89b31c1603ec61b87331c76308c59c8b2b027231147378c5713f6336c24a8a7319ea2e347878ed507063184633852b1966283466780831bd225ac146898f0826383c10d837f1b522f2450b8bc50dd2275c6ce4c199f3e30645e2837f0dd2275c623890517f5306679a8937027231147378c571c1627ec66d8ccf1f3e084c707821b07462e347878ed507063184633852b1966314c506897f17f63d7c7668c89058e359c7b34a1798a6387469d863d000e328462e8c77058e) (ReplayFast.packedGroup 6 0x315c24a8c2b1a2a33cc5b08ba9186632b467a8b33096616341bf88bd01122bfc66f4d5d9b722d546ae862f1a323b6c72f8c8517aa2efc5a78c9110f227646174d5d9e6a24dc5aa893b16fe294c5f98a0d07063184633852b188a39bc6678c57092a353459e8d5d1a2a30c45b08cdb195a125c67a89b71bbe0dfc45e8fdf166a2dbc5ae8c4699f32f9c515893b14a6285c6228e6f18ae1b8c67c8db91d5e1c0c16a8d63125206a472f8bf916d23f0c6154cf99276294c6228e6f18ae2dfc5aa8cf91cbe122c3178cdb090230aa5e4cf9517912bfe57f83c899e324ec5be8a53188a39bc6788c569b17304c6248d8b1d9d3c5e5ac80e71e2d39867308db292773cd449d8ab71952285c4798b0307ba3a6c6958c891ba202dc5744ab79e6a24dc49d8a0d070631846338c45199e362c67b8ab71c1e3d8c49b8bf3136625fc50b88f3127231146678e6f18ae2edc7878495188e18cc7a38cf519d62cec5a489d71b8a39cc71c87c71b193d1e49b8c45199e311c3718a2b142e23cc3198bf313663a3c4eb8f4706fe339c3748b1f16013d1e79a8bf31366285c47986331d1e31147378c571b8a0f744eb897f127228341c18c6118ce14ac6598c531c3a2edc78784951de232b45ea8297169a39cc73b8d8d0106170c7a38ac91792386c60a8bb516be32745e189a49b8b275c6228e6f1e1e04bc1698e0d17be1ba45a6837f19993d1e3e38be7136638e45648f4f165636e420982c71fba19e46444ab79e6a25fc5f98a0d070631846b98a1711e624e45db8f0f156e2fcc1468f4f1d1e0b4c7068bf313663d1a55bcce5156e37144be8b5f08b601bc5288ff719223dd47a4cbe719121c0c7a44f4789262f225afcf35141a0e0c6308c670a5632cc1ee8c709e932f9c6dc8f49191132465068383188a39bc62b8495177e0e7c4438bd5190a2d3c1968b0f1921362e50b88f312723f3c6c58f751911362e50b88f31b16285c1ee88f29b173a6c6e880b7154d3f165148eac99cf03ec6734ceb8e2a31a274fce9f1ab524ee79a8a171412282c6bc8ca1141a0e0c6308c670a5632cc62988f31276344c2a78a511ff202dc766493b87ba23ca50bcf35141a0e0c6308a17127633ac79a893b1f8a2614506838318c2319c2958cb318a624f46c5893716be31146678f471c1e39bc62b8d7f19b612545ea8e8f12763f144c28b7d1baa34c467a8b410112356c70489dc9b17362c7a84ceb9f4e31247674b5f9e6a24dc6228ccf1e8e383c24a8e6f18ae35fc5ea8cdb141a0e0c6308df51ae6319c2958cb316be3d445be89d91a6233ac2cb888d1abe3cd449b8e8f092a31147378c571afe2f546678f471c1e28341c18c611bea319c2958cb313ba2edc6e48bb11b96276449d8fc5130a35cc629893d17e6370c5df80bb18323b6467d8eaf196a28a42ff8e25188e3cd4506838318c2319c2958cb318a638746b88bb71cee18cc0908f789abf357c6e14ceb926e12546228e6f18ae35fc5ea8ccf1e8e383c4ec8bf3136e3a3c24984d69a6324dc5298a5d188a333c7378c57092a2cb45a38b4d19ea311c5b08a85185a3be2712ca8500ea2e547128d3093bb2fcc4db89dd18d12d7e79a893b1f8a2614506838318c2319c2958cb318a624f46c549dd93ba020c24984d69e8f3cd449d8fc5130a28341c18c6118ce14ac6598c53127a3d1c5af8c451cde315c6bf8cdb0916294c5be8ceb001a328477a8c789e8f362c7a84b5f96be3d1c79a8c451cde315c6bf849517aa3a3c49d8fc5130a28341c18c6118ce14ac6598c53127a38246c58f511baa33d45a08b470752356a7a3c0831e6a31147378c571afe336c245849517aa3a3c49d8fc5130a294c506838318c237d46b98bf318ce14ac6598c531e8e31147378c571afe336c1d5848b1f8a294c5378a2905aa38bc0068d0b172e2b7a7a3cf5116fa33ac0068d0b1ebe3abc4ec8f471452135c75d8a6696bf26dc5f94d7f9e6a24ec7e28985141a0e0c6308c670a5632cc629893d1afe362c7a84c2d96ba30b2537cf3512762614506838318c2319c2958cb318a624f470e8d71176e3e2c39287e71ef135fe747893b1f8a26146228d7f18f224dc5be8c451cde3bc45f98ccf14de3bd462389b706fe275c6228e6f18ae12546ea8cf516822d241d48b5f1ab535fe79a8b7d16b628341c18c61150e24ec7e2898514a629745f98c670a5632cc629863f194200347af8eaf145236c451284971af238c45168a31152235fa5afcb5f0dd12d866228e6f18ae167c29d8cda9bab31144218c78985b18bc6168c03945a28c46d94fc59e6a31145398c4914a628341c18c6117e639bc633852b18ae12547e28b7f127624841938af9180628846ea8a2d145e2e5c5e74c0392422be45bf8c03145a28bc5cb8bce9f8b3f146a68b3d19b632b4618853b06fe26dc67a88bd166a377c6348b6f93ae2d243748d3f16bf38240414c039e6a24dc0068dfd0c5e31145398c4916fe294c52e8a0d070631846fa8d7317e639bc633852b1966333c62b8b53144a288c6018c79188e2d7c5b78b6116ae36c453f8c85135e2a1c6188b5119b6122c0c08539106e3d4468d89b1026a1e5c7334b5f9e6a3114506838318c2294c0068b53144a31e45118dfd18ce14ac6598b5f0916060429c88371ea23cd4506838318c2319c2958cb318a624f470e8d71176e35ba5afcf35188a)) (q (ReplayFast.packedGroup 6 0x329c5258c491d9d377e6ef8d2d1aaa2a5c49b8db717162a4c5128cd70e160aac7948c3d175a388a66bce61145a35e2710cf671fe23c2c77a89691e520d5c5c78a851c4232247678c491862335c7388a5d179230b47184cd793ea314c66b8e7a9c4327d46298f5e975b20f45d68cc4949727347cf838318c2319c2958c6911ba292c7d34b57994218f431f8d8916b62e1c5c88b571c4135466c48b5b170e35746b989cd1f3e0e0c6a88b711c063b146c48b871e422734634827513ce278c22784dd14853c8663d8f211b1227c44f68d95171a2e3c5ea8f2917b213ac14b8d050c7a32845ef4f219bbe3d9c2818c889aa332145c88b571aa218fc650863d1c4334b46aa8a971b6e2e2c54a8e61055638d26a8cb911b122e1c77a8f29150a2bc403a8d511c4218f42c88a971bb1380e4fa8c531ebd2dc65cb8d89170e2dc46ae8b971b122e1c6b989cd1f3e0e0c6b68c8516ae29447148ca10eaa35025b8cc7b16e2377c5288c1696e32e1c6ca89f113da2dc45c68b8f1a822f5479482f117b2380c5f7c4eb052e34126efc63f194218f46968a97043636da6c4c843120a3ca26b6c9cd18d209d44f389e30022113c6b64d5d99523f3c6ae8c4119fe2c4c4e68c691686366c59c8d89154d35766ae8bc919523f3c67f8b131bbe304c6248bef19c935766548c131892386c7e78cff1b7235746548c1318923c8470d8db91f9e33fc4a18c271d8e2b746a68c13189225ac7978e869a9b230474d4d5d8e4a32225e4cd9513e227b42cf853b1e993c866548c13189233925f7cca9182631244a18c271f9e3b1c56e896b1d0e3eac6548fcf19fe32245f78a5705863a6a5f7cca91f9e304c624896b1d0e2d544a18c271d8e2b74615800d1242328457c8b9715a22fba7d5c67916aa289c52d8c2b001a24846858af91f5635826efc9cd18d22cac5c08d9b168631026c4cca91606250c6138ec715ba0f742e18e9b1f8a32224acc93b11ba2b2258bccab191528c65bd80ff1a7528965128a211b6138be2458a531c5d2dce5048a0b1af12e4e6e08c78930b2d645ab8ad6939f28347cf89cd1e46332c6558c571d2e322a49ac9351c362f9c6054df58926268a73dc93b11ba39ea64dcb2f037a326a60dc3e118352de65a38dc29c8b03ac44a8cdc97d732a46094f8b941a0e0c6308c670a5632cc62988f31d8629cc7a88f8b16c237547728beb1ecd263e60f898f1931336e52d8c2a952f34b454b8d5492cf28341c18c6118ce14ac6598c5312cd346e6858e7794aa39da5ceca0d07063184633852b1966314c70e8b9c9c17382c59b8d1b15c539be6228e6f18ae0a5c10d8cda9907380c3fb4e778cf21c0c5138d6097bf2e1477a4ceb97023be271acdab17e238d24f0cc45142e12dc24a8e6f18ae27ac7788bd5168e27846758bdf18d13a7e24a8c451cde315c4f58ef117aa2d1c50b89e119d617146d18bdf18d127ae67589eb1d3e285c675866319e231a274fce9f163e27ac50b869313b633ac6888c6914020624733888d134527ae50b869313b63ec454389eb19d631146678bb7177a16741d4841d004e383c6348c79169206247338e770cc62234474801908aa264c26b89a3134226b44df89c100b628046418d3f08f62cac722897f16f22d6c6fa8b970ec2395c7168f9b139d37d66fa8a73130a35cc7cd8b9296f328341c18c6115b22de42408fa69caf28341c18c6118ce33dc7328aa719122e0c5148c9c9f6b26dc7da4b79941a0e0c6308c670a5632cc59f8b3518e22b6470d8c13186236e46548b791ae533c64ef8cf094e728341c18c611f4e29ca5c9cb8b141a0e0c6428c3d17261ecc4da8b571caa395c0af8b7314622c5c0228d4a96f32de41c18c85187a26d45ab804502be352a4dacb930f66398a678cb490312399a79acbb71e1e03ac79a493b991a285a67cca0d070631845c08b851a3f3e9c56c4f35810237327d7cf351f5d27de79a89f69c4f3cd471349379a3e24da732cf351cc93e9e79a8fa69fb73cd47ed4b039e6a2c0a6b4cf351ad13f6679a8fd89dff3cd477f4ef79e6a3bda707ce0f126d319e79a8c669b033cd46c04cef9e6a33ba6dacf351b6929d679a8a749aef3cd46bb4c47988e24da5a9cf3516a536b679a8dac99533cd46544c419e6a31026a8cb5715e201d43ea8d5094e731245394b9d973a26126c5cc131892339250bca171b160f744794f9b988a39bc7cd8c569b173cd449b8a1711e631147378a0d07063184633852b1966333c62b84951b1632a46b98cf91276294c50b8b7d0a9e33c46508b971c5933c679a8937141a0e0c630893b142e23cc5058a0917e631147378c670a5632cc6298e1d199e315c24a800d1af23cbc7ea8cf11c1e26d450b80b711e526d67528dbb191226d44ac86e71b122d8467a86031bbe2f247904d89942e0034515854f12762df45ad8a5314ba2fcc77c8e31092e36245cb8e2c99f3344c6388ad91456386c6728be719f2383c6ae8f35141a0e0c6308a2b1ae624ec5298a1711e62fcc633852b188a39bc62b8495160e3abc07587031a9a285c381893b1456294c0068d0b172e35826a6cd4d15fe30c45b48b2b170212cc3808cf50112337c1e4869f1c0e371c6e78dbf0dfa32d42ff8d631252346472f8c85177e2d2c5218cd513912bfe79a80eb142e23cc583893b14a62fcc506838318c2319c2958c451cde) (ReplayFast.packedGroup 6 0x3da262ecc5d198a2dec6968d05171e3ca2785c9471b133de47d78ec4931b263471c4ce99a9633a46628b7b133a2c744fa8c53139a31a446e8d891e1632845ab8e2118ee2c345e489371832354414689bf1c793c2e6c48f0a95e3348c56e4b1198ba33145bd899d16222e445788d2d152e355413e87d51b0a0aac5198a951a9d352e4ce894711e5346e4e68f9f070631847d38e65189232247438fdd1a361d5262ecce9198a2dec4ce8b11000e31746a58b971a91352e4ce8d4b0c7a32840038ce9139a3e7c1c18c6118ce14ac4fa85e51c4e35cc6428b0f1dfe36ac71a8007133a27347cf83831a9633a42f28e271ae632145878eff163a31a409c89bb07962b8a71acf0b1ea136ae4ce8b1d139a3e7c1c18c6118ce14ac4fa8c6902722f146c48f5113762b8a6a5c99d162233140038c5d19d22dec25d8b9117e201146a54bf197e236ac71a8a3308d6354a674c9f518a633a4761899d160a3b7c4b28e1d1ae225d40908f7895e32e446628b7b1aaa2bc4794c70b1e5133a64a3899c998b26744e68f9f070633145868ce9139a0b1c49b8057198a2ef44ce896513ea314c70e8d711f3e0e0c634858113ca279c67f8c3d190a2c3c6378ede99ff26746b98ca91f9e251c67f4ce999d22c1c58488f3190a35cc7134ce993ea314c4e68f9f07063b0c5538b0f19d12c364b289f518a638746b889cd1f3e0e0c4b78b0b161a3de464289351ae62fac6244ce999d232a2662c99d198a251c4794cc5825226744b289f518a63e5c5838b05198a30624cec99d11e63d7c62f8d1f170a329a68fcc5f1a3e26744798b13139a3e7c1c18c6115063b4c5d18e6512a23fda769ca8318be347c4ce8f5f1b72386c7698b3092a323cc6148a590e4a3222541ca8318be25444ce8f5f1aba35cc4e68f9f070618fc6508c77126e35b468c8c849fef317c7af899d194e23ca6b6c8f3139a3e7c1c18c611ada2fcc7fb8fa7189223cc70d8db901e63a0a7fbc9f518a6273463488dd1fee2fdc7524c77852e086c6c24a839506317c68f8d5d1ae627347cf83831b2a27c44f68b91171a2e3c6428bd51e522f6463b84eb133a23cc650863d1a0a2ef47414a839ebe26744798c5f1506329c5ad8d1f12a22e2463b863f1942398418e863d16b234b469d8bfb0dea35926c1c1811b05329e58989cd1f3e0e0c6308b311c3636e45d18fa711822b6263bcc5f1a3e25444bf899d11e63d7c63b4a8398be347c5418ca112a225fc4ce88f31ebe31de4fa83dd016e170c63b4a83933a090c5418b63171a2e3c6c28f2901fe01a42fc8ca6950718f462f8d1f12a235746b989cd1f3e0e0c634827513ce278c6968d3b14622ef43858d851e522a0c7298bbf00fa290c6424d1f933a23cc5898f5f139a3e7c1c18c611b122cc470d8db91746213468f4c5f933a2f2462f8b33194200347724c5f98be39c44ce4c5f9ebe27d46388e1b1b72267405b88f29ce30f744794951933a23cc5898f5f139a3e7c1c18c6113ea314c7668ecf16e62e8c6248ca11f4e2ccc4608c7096672e046c48a57185126767af8f97016e26724aace1b17ce2ab47674f9793ea314c70e8dbb155a3b32503ca53140d2e8e4e68c6916862ce46cd4d51939a3e7c1c18c6118ce33dc7328aad1d653a0e4e68c6904ea279c4f18e8297f72ef46ae8d73139a3e7c1c18c6904ea279c4f186511d0632124cec9f518a624f470e8d71133a30644ba8f791ebe0484761499d9ebe27d46298ec3127a38746b889cd1f3e0e0c6308c6911ba270c4b78f79126a31244ce89f518a63d7c7618bc9170227d4629893d1c3a35c44b78f79126a31244bf89cd1f3e0e0c6308c670a5631a42ee89e913ca1f9c3258bfb17c635446c48f1f001a32844b48ba31f2e30c45998954933b3e9c59c888b1b36267471e4d3d92a234f27cbc2291f2d35464fa8c5318e525561928d3c9c43328461a8e20998b27d46298e1d1ae225d40908f789ebf35746b989f518a638746b889cd1f3e0e0c634858104ea27944f389e31ebe2ef402b82c7025230f449b8c8514863314162832d11e63b7c49e8c6e9ebf2e5c5c38f5f12aa2d546a04c6f92ea102c7bc834318dd3f765aa86791a8125565cb89cd1f3e0e0c6ae8b871ebe255449b815f145635cc634827513ce278c68c8fdd190a2efc26e8a429c4318f47104f5f93ea314c7af8d50966327d44e68f9f070631846248c7116623e9a6a8cd51170e27347cf838318c2319c2958ecf1a2631245988e711792317c5048a0b1b5e18bc66d8ad098bf35444e68f9f07063184633852b1a263b3c6248c5f1bbe3222598c999139a31a45a18b371b35377e56881d305862ad262fcbc9170e27347cf838318c2319c2958a5b1856248465e8c5f18c6377c4cc8cd9127e27d46298e1d1ae2273463485dd13d227945988d9b1386306456289911a7a1ddc1ee8f78958b2cc466c893f13ea314c70e8d71139a31a42ee89e913ca2b143bb83dd1ef1377e6188e211bbe2e34671882b1b0d377e4908c63179229745e98f2914ef29dc6164ce396c62e3c3328f2914fa329a710cd2d1a0a2e3407f8d869aa32e1c4e68f9f07063184633852b1b1235445f98a511c4227347cf83831aba35cc5ab8c85194218f419a8ce30c7e35445288bf31b122d6c5c38c6904ea279c4f18ddf0c7a36245c38b63171a2e3c6c28f2909d620dc6828bc9153a)))) (q (q (ReplayFast.packedGroup 6 0x306c6e18deb05462c7c5928b4d188e3f3c4b38bb71e1e2af47a58dcc9f9f2a1467b8a1713b628341c18fcf18263a6c62489551816387c4af8075183a32144df8be09c33285c3498e8f13b628341c18c6118ce24ec26b8a8f137e33dc7328a7319f23a6c644854f18521c0c70c49a9942e1a4c506838318c2319c4b38bb71e1e165c29a8e0d1bd60a8c70589a9118637342c68e451d6624ec4df828d14093ace67b8e6514e63a6c7598aa711e637442e18c88935312544f58cf5141a0e0c63089a9133e27044df8e591cca29cc67c8c89145232724d4ce0d054614d46f58a170d2628341c18c6118ce14ac6598c53127626a45db893b0b2e39a44468a1713b628341c18c6118ce259c589895f183a3dd45a189c319ee3e9c7328a7318922b646448e811d0d26a64798a73140a3d2c1098c189c1728341c18c6118ce14ac6598c531c3a35c44b38bb713760f744798f791c1629ca72cca170d263a3c4ed8a0d07063184633852b196624ec5db8f5115b223cc7d38b1312be26fc26b85971cb2223274fca17188a3a7c0c48f089d03153c50b88f31d0202dc5534de7873e28ac6158fd71bce18ba7ebca8714560e7c7eb4e9f892a3a7c67a4aef95de3e7a64dc59f1df126f64de8c9a97c335cc6204cdb96fe336a547c9c113b62a3a593c8f319122c9c6398e7d146e2f824c0cb3b137a26044c689a8944328845118d6099bb33744c38c989b2b00347e84d79941628245c48d789dc7319c2954d0595122f72641cc831a09315e7718c5695df2bbc62b4ef19b2a3bc27b8cd951ee13d767ae8c569fd736547f54f5b9b2a3d6a7e6cd951f992f766ca8bdc996332c462b4bd597aa315a6cecd951b39313e6ca8c4e995b32b462b4d9f9b2a367a666cd9519993a5674a8c5699eb33d462b4aab9b2a2aaa6d9cb551b652dd65ba8a0693032cec4de8e3c9dc31634770874f19b92c761d48d5a99973bb46298fe29d2f315c74b8ccb1956322a52fcd9514bd315e62b8d959b2a2c744c089cd1f3e0e0c6308c670a5627d46298c6902723d0c62e8b6913ca31ec4f88d3f128e296c5048a0b11e6309c59e8daf0c5d317649e8f51167e26ec0518ae307ba3172613cc2716d23d0c6ca8b1d130227d45a088c11616364a613cb691e86365458e898113ea314c70e8db915ae309c70d4b69972e2da44f68947144e34fc52d8d95163a26047a68f9716822b425b4c947144e279463d89f11a7e296c49481a917f230ac5b48e5f051238bc6db4f4d8e0635824f6c9e518f627c469f894714b62dfc59e800d1f563bda4f8cd3f1b2a27c44f683ab1e99251e7a1894713ea32246118be711e6386c1ee8c709e87365458e89811e86279463d8cf3001a342c60b8d3f14ae3fc461187491e893d0e7a18b4115a133ce69f8a5716fa36544f889ed1dca33cc7a6c4811e99305e19a8ca1001a34fc52b8b7d1dca33cc2408dd89847308c4a389f518a628dc6394c23939a3e7c1c18c6118ce14ac4a38c89164e27d46298e1d1ae2308a7a1c94713ea314c70e8dbb19123e5c69f8f2f1d99279658e8d9513022734634833713ca3d0c4588d109e87365458e859d1301309e5858b3f18e1251e4fa8c53128e24f42e1850318b939364438e4c9287250c6138b031e852c2e58989cd161631a24a3c5c311e534fe4e68f9f0706318469f8fa71cca31246058947139a3e7c1c18c611a7e3e9c6248c1712d6339260bcd95139a3e7c1c18c6118ce34fc67b8b1d1302305c59a8c3f16822a9c7d38b3f15b22cac6248e1b12ca3544569880f0bca059c7fc8b5519421d545e74c17939a3e7c1c18c611a7e39947d38c491816319c67b8c17139a31a46a58bc51f3e0e0c6308d3f1f4e31247328c0b1626366c4e18d95163a26044f289cd18d20cdc4f18a41177a34fc6a88f9f070631847328fa71892302c1ee85c31a35305e05b8aa69a9727347cf838318c234fc7d38c491c3639946058b1318d2366c4e18ad31aa2319c67b89651a962a9c60b8d3f188227347cf838318c2319c67b8d4b154e36547d38c491cca302c6348ce51ae62c744c083370b0227944f389e3177a29047418c8503ae056449b8c3d081600bc5dd4c17972e0f742e18ad919122e0c60b8ca31fb9352e4e68f9f0706318469f8fa71892399405b8c0a95a3365458e8981139a31a419b89e513c60ea44588a409a372b645c18d1a9a7f365458e8981139a31a419b89e513c62cec4588d3e9357222c76f493f9fe237446508b7292cb259449f89651b2a2c744c08b3b135a27d462989cd18d223744c68fe2927f24fc5288d95163a260459d89ad139a3e7c1c18c6118ce14ac4fa8c69027226ac6ca8b1d13022cec5a189cd18d22c4c4a38d9a935723cc62e8f5101462b8a4b2c9cd1f3e0e0c6308fa71cca25946248ce5189225ac4d58a0b14aa2b424b2ca5115b12c2e4e18b0b1b3526364c68e3c933b2e1c0948d2c963b2c744a3899c9357386c4d58e86963b267458e896518ba352c4e68f9f07063184633852b126a312461889cd18d217744f489e5129e34f262ec9f518a638746b889cd1f3e0e0c6308d889a9726744b289f518a638746b889cd1f3e0e0c6308d4b18ba36ac7854c5d98ba2c446a589f518a626745868c1912ea259470e8d71139a3e7c1c18e271ae632145878f79126a3184633852b19d23d4458e8c6911ba2f246a889b9131a) (q (ReplayFast.packedGroup 6 0x2c0c6668e2717e63d4c65489431d222e247438c1318913a4654c8bf31ea61c0c52a8e911d3626e46058c13189233947438c41037a2a9c61f8e7705fa343249fca5516722cdc553893f1d35302e5d58e3898832eac5648e9111823a6a666cccd18812d1e33c8bda999b27dc7138ca91606250c79783dd1d352c0e7138b030b8632226c5c7c71b15389e4798e2693fb3dfc70749cb9d1e318455983831916271c4e589fc9eff2aac6674b4b9f6233846608b4b1d293c3e78784b70a812d664bb8fe2962f2a6458b8ebf190d39067208f9e9c9b28ac5ac8e4c9cb3313c5eacd0517b1268667a810b0a9a277c4d084d69b5b28dc51a8dac9b4f267c6d34a6d9532275c3198a6c9bab2e3410d8d2c9de323cc4aa8cb318e129ce67e8f071cfe1f9c62c4af594521c0c16a8af499f30cdc54c4cf58f422a624f5c87515313ec613a8a989d1f1b3c54c499f87f62a62787c0d115312eae46e8a98942f04e454c4a0d8cd22a6654c8a0d0706318450b849517563c3c4cf89ad138226ec7478fb113d62a1c67a8cf914e62eac78789bb092a3a3c4f58cf519f23ec45c68a87171627044d68a991de237545ea8fd1001a32f46168ca117be3602539ce6514e639646448a29041e303c7bf863f0a663eea5eacdd51da232840068ee49de32a1c506838318c2319c2958cb3142e3d446388e1b17ce32245148fd1001a18bc6858fbb0a662852747cf0f13762eac7478a0d07063184633852b196612547788bd5199a2cac67c8cf5168e302c5bf8b7d1ea231c44798e1b13c236e43fd8b1c98172eac78789bb1382267c506838318c23e9c7328a731cb2312460580b71cad333678789bb1382267c5d58a0d070631846668cad188a3c3c4dd89c1135a2a64506838318c2319c2958cb312763be40068dfd193e2a647878cad1df200346fe8cbd092a3bc45ea8c45135a285c3498e8f13b624ec667896714922a146238d8103122d34733888d13462f1c24588370d09259e5ad8a5d1e1e27044d68a0d07063184633852b1966314c70e8d7112ce2edc006862f124232845128af9173a27044d68a0d07063184633852b1966314c70e896711e63e3405b8ee6973b2e7409080b71ef12e76506838318c2319c2958cb318a63bdc5a98b9d18e628b45178749179d327e7a88c711c36122c5f38c890e06327c63c4ccd9cca29cc72c8c891452327264fc18111f6224a734ce1b12aa2f9c50a8c889e1f2eac54c8a17188a1a4c74789db141a0e0c6308c670a5632cc49d8ccf176e3c3c26b8597111a39a464f8ccd142e31144ed8e8f0d26135c64f8bab153228341c18c6118ce14ac6598ccf092a3ec44f58a8719ea306c05b8f3511e6383c7a88a73081e3eec3178f9b1dc9306e5d5849513d633d46228c9f19f23ec454389fb153228341c18c6118ce14ac6598ccf183612544f58cf5142e276c747869309ae26a45c08bb71276165c734888d153228341c18c6118ce14ac65989671c1a37547a88c7111e6386c7ba8c1d17ce36e44e18c891f563a1a706c49513d633d450b89db1d1e1a4c26b89a9170224ec7d88a871c1a0a8c5db85971cd214d454c89671e1e2afc24a89eb19ea285c62289db1d1e1a4c26b89a91f6224ec5db85971cd222345d58a9912ce3c3c6ba8f8b096e30745908e671e113e2e5c68a0d07063184633852b1966314c70e8d7112ce3e2c5f18fd6957f2afc6e689c312c2230c64a8b231bd9306e707840f1b523eec6ea862f15b23f447d34ccd995a33345a28c1b183a23cc5318f5114e635cc52b8b7d14ba32146988ef91b861bac7338c47150a2e546164c9f976e28341c18c6118ce14ac6598c531c3a35c44b383dd08963de279ace0d0546165c4b38a17176e3c3c44a8f350102327a79acf351dc2363a55fcb8d0b1a3b8455f8bbd177e3cea60eca1713b62c4c4af8c1c9757285c62286931d1e276c506838318c2319c2958cb3199e24ec787849517562d0c4df84d70b2e223429a8e0d1c1637ac72c8d9f142e31144ed8e8f0d2626fc26b888d19e23c226cfccf51baa367c6f58bb7127639a44df8b43142e276c4b38f0f1636285c4ed89610ad637b45928dc29637363c4c68b1f16363b726cfcbd51b3e2a245028e6f141a0e0c6308c670a5632cc62980b70f7226aa737c9a91b52383a76ecedd1b852a6650b8c450d263a3c4ed8ccf12ce2edc78784951532383c7378cf513d63bc45ea8da3137e2cec26b888d0a6a38345bc8deb0ad626346c74da3892a31146678a991c1e39bc67a89eb1de22f545a38b451f36285c4ed893b176e29cc4798b1313c2368c6688597111a382c76e80b71cb2270472b4cd1941a0e0c6228ccf1532383c7cd8c411ae612547378cf513d63bc45ea8a1713b62d1c53988f313c2368c1f08c8518c23e9c624856b1d0e32b46688e65168a3a3c4c98a8f1cb23224381820f1e2d2a6650b86931d1e276c506838318c2125454c89eb19ea2d844d4899309ae2a3c4d1899f135a26fc02d8e59188239945398dd51ae632247688cb51452083c2ff8f7e9533285c24a8cad1de22a6454e8bd5168a171474f8b611c323a3c50b89db141a0e0c6308c670a5632cc6298e1d1ae2259c5db89bb132622340418dc3186e2c7c57183dd1ef1386672c8dd514a23a7c50b85c5168a311434989db141a0e0c6308c671276333c5db8e190b2e223429a8e0d1cd2) (ReplayFast.packedGroup 6 0x3c7c635869313b63e7c0c489a11b4d25c65f989b712e23b544c48b811eb6258c6358f01001a24846858c631f3e37046258bd314520b5475d8ac10caa1c247e94bd3972219445e94963956a124c4b189d71f3d258e4db8da093132fcc4db8ab51d2e3e7c4eb8fe51927124c6d04fe59daa313c6458bf3136e2ad458a8be513ae312c7da8e5917b23f944ea82b3192626244b183511c8d25c655a89c712e225dc4e28aed12f63a5c5148c9918d60b547cf8c7917ca2d244798ec519fa112c5568e1518b22df441b8ba50e922b5c5a083a919f132662498c98981f282c5048b7d1e5e303c6478d7c92f73a8c615800d194225ec615892118c600346858ff517022fcc4db8ab518ce28a47cf8b9313ae312c63f8b9117a619446358493141a195455985ff1d7525ee2958cb318a633f44bd8ecb07ba31c2615cff51702296c6154fa19ad23fd45c08c9b1242318c7cf8b93189613ac63f8b9117a634ec094884314e53fd62cf853b18ad32f674b8f231f3d32662ce8c989e3f2e0455a8f1f124232f46318ff50c5e2a1c4da8fa11f3d3fd66c38f9f17263ccc7fa84eb165a31fc3288aca9f433fd463f4a9999863d5454c8b811f422ad466e8f9e9f43297c5c68fa11532297c5c68c8b1cb22e047aa8cc30d26296c55a8df5140632ac615862f12423eec6318ce09f4331ac2078fa11e3d33865df8cc797a62ef464c4a999d2e3c8c7cf4f559daa3d6c4e74d73933e12dc76a8d731eb62c5c74b4d73896e267c6b98b81133e330c52d8c2b001a18bc6858f55156a33747cf4f5594be3eec5cb8f549ae72c5c74b4cdd969a3cca7aaca291ea930b65c78c2c9d4725544798ea31d2e2f947cf4ea39d463b547ad8b811c362f9c4aa88f30b8602dc6448db91f563b3a55ac10b1f3d36ce2958cb318a535e65058a091b5e35e46d94dd5994218f461a8dd51b0e2fbc5c94adb8b8a2b6a6b3cb911acd2d4e4798061156a2d4a67ace1d1b7625647f149bd9dda3bbc6934bab975626f2547ccf5151d26065d5898093d727ac66e498f93d6263a4c6cbab131937d667a8df49f6b33d47da4eef97563bba61ecc3d1ae53f967f28a989ea73d4c54c495792ae2a627facff515312f965f28a989e473c8c54c4ebf9d7e2a62625cc4b15313cce7998a989a032eac6804be993d62fa27c2cf8515313f4e67a8fd29e9f2eac7a74f139e262a627b5cf6b15313e8e5d58fa29cb7396c54c4adb95b62a62560cac11ae532166428d72996b32d46b94d979b2e2a62697ccf51a5d267e4cf8cc69f633ec46704ae3942e2b8a71ecbab1c7938ee5d58e3a99f333e46ad4e39975638e2688ccf91a2133067d88cc0993327ac64c4e8f9d1e34924c3ccf501d9368667a84d6983f27ac60f49a399ea268a4eaccf50dd1283667a84149a5328346944ef19de2275c7cf4ef19de227547cf4ef195322eac5f98eef11e625544db8c591de231c467e852b1a4e3b547208a5f18ce36845d585f917e626dc5df89871dbe26345648b3b1d863a5c163829701fe320c5e3865515661d643f08bd09b433f946d08f711d2e2ca463f829701fe05b432884d1190733d407686e9176a2f146418d46930f2eac54c8bf31312261c71d8e3d020a3e124a4ccf515322eac643894918b22a1c577818117e626dc4d78bc514f634d45e28c87135e2c7a69acd3511e633f4295895514be319c6388b4d1dde135c3748da11a4e2ed40b686550bf23c1471d8e3915663a5c2af8b3918d63b0c3f08297058e2f4258fccf517562a645f989b316862c54374816d056638e46cb8b1f1296396a69acc8712922f145438aef1a6a3bc47518cf515322a1c52f8b4d17e626dc58989af0dd2396c159894b192534d66598c7112923e7a4bdcb5912f5359e4218bdf170a19446b349bb99ea26dc1bf86e892932a1c50b8cf512922fcc21d89bb135e275469a849319ea26bc21d89bb09ad34d66358d3515322bbc4cc89af16562c6459f89571d2e0a5c22588f31d8a2ad40308bcd16a625cc6ca8cca9a6b34d411d86e893ab285c67a89bb08762cdc69a8bf304761ba24a2ca990252312c63f49499532275c5f989b7162610ec4a48e5b128a2c7c59089d4960733d426b4d739ae62eac5818a47175233344a18ca9127e38dc5d58b031452291c5d48ccd128632a449f8ce5154e3ab474d89b91c7138de4df8e36948f33345238af5199a389c7488b1317e6257c4cd8ed795322d0c4df8ed6948f3a445238e271606250c6548b97187e1c0c52a8d61002a3024743894313ee2c0a743caa71d0e230474d4e8796ee303a4fbcfbd13ed33963dc8ce518263122748cb031952250c3818e911d0e383c50c8e6919de3f62734c2d51cd133be6668af597563bba50ccb031c4e250c6548e911d0e383c47d854f143a286474d88c1154e29545148af50c6e00540d48af919de2d745428a4f16ca2db2734ca55173608645148c510c6e30847344e879fb22c0c4a18ccd17563a1c47d8caa9d0f3bbc3818a55043228a46288637172e358272cce59199d3f6658189430e0632a452a8c3f05fa3f6410c8a2918a218dc5cb8d609fb32eac6668ca9187e250c5818c1318923f646728e8715922a9c7dec6791cee2d547de801493ab2a6450b89d513a632ba748cca9128633345818e91136624fc6c58c0a9d2332a44a18ccd16063a4459c8b37154e3f1474d4e919532))) (q (q (ReplayFast.packedGroup 6 0x2cee4db8b3b1c7205b44ea4b919f3e312c659852b18ce31fc4e28eed17e62e444cb89c51dda2ad47cf89d7172630d45ef8fbb19822c7c7784fbb9f3e2e4c61a8bdf189632cc2958c6718fe27147768ab513ae3eec58f8ef0932f001c64b89971462349a4cbcaef150e265a693cd011a4d325e5f989b7156a3e7c4eb8cc11b422bbc249829718d53bc65f98ef112c53eee5c889d717e626ec54489f9150e16445ec8fbb192e12ec4ce8b1f14e5398e4aa8c49138a3e7c1ee8c711cc639545df8b9310862f7c5c28f9f1a7637545c68bbd161d34ee4b18bf29cab3e9c4eb8ab5163d398e4aa8b931f3e0f74638884317be2e145f98b43189631fc4b18b8d8ca237525a1cc4917263e7c633852b138a3e9c5a1895519662e4c5438b8d1982398c72a8e530c7e12ec69d8bc5108631c44df8b3707ba2b8c5a94d3b9966314c70e8d711a762f9c5408ddb127a315476283dd1ea22e5c7154ec59d8a3624629896914b2140c5784d8988963d425a1caef16862ad44eb8a6d169a297c4cf8b1e96873124633852b196627147d38b4318a638746b888f319fa24f452f8d8908963d445f78ab519b92fbe6248ed509d627147d38c670a562fcc41b8bdf066a328431e89631fd62fbc7778d3b058e30c45b18ac6968725546298e1d1ae22d0c58a8bc5108631c44df89d7166e0f74571895711e624f47bc4be792aa23cc1ee8c710ec22e5c7154cc19f3e086c63589bf13ae2ad42498da0961f31fc58781a516a32d446604a7d9c5229f47164d7d9412282c6be4a7794f229da771cee31c392c0e55a86931605386e633852b1966314c70e4ec992fe3b22771cee318a5312662489549dc73b8c659495592aa23cc70d8be71cbe170c6444a5b9efe32c42408e0e9cbf25544798e1b1cbe02dc6dc4e5f92aa1c0c72f8a5b1736386c5d08b7f1d9e3eac5138e771e922d1c4948a95153a36da72fc95511e6386c72f80b71b71397e72f8cb718c20e0c70d8be715f232247cf89550cf231841c189cf170e312c63f8a2915fa3b3a57cc9550b8623ca72fccb71d9e2fcc630838312c628ac5aa8e1b17ce255447986e31cbe24a473b85c3191132de65b895511e6386c57c80b71b712be670d8be712aa3f1464489550b8623ca7dec5c3191132de4aa88f31c362f9c65b85c3191132de65b8fbd15f23b3c52a89551cee18dc5d08b9b1c363d241cf88870dc62efc4798dd913f6258c1c18c85065a2c3c5a5841d09ba27f257ccecf14aa255473b8ba11736386c7a4839f110e1b8c00a8af9177e2e1c7ee8bbd12aa23cc4b18383190a0cb45878fb119822f745a88f0892c7258c6354b5d96ba2a145274fbd996e3b3c4aa867917362d545d08a0b1c3629543818e771e923ef431b8929002a342c5fa839f1cda314457c8db71a823a9c5c38bcf143e287450d8a451af20b645c781f51b0636d250dca1d14362a8c1d34ea792aa32dc52a8ecf17422e6c70d8f490dc6221c7538bf31cee00546f889291a822be433c8a2716aa2e2469988b3179e2d9c6d8899b15b1350665b8ecf12aa39dc4948ba114aa2e6c70d8f49002a2be45f98ea70cf2289c5aa8b891a822d9c6d8899b15b32554479895f16263b5c1ee8fa715b132de70d895511e602dc6dc4d2d8ebe12ec6968d3b0dea32da4e2c9c51eaa2e047da8f9e9eab271476a8f5517e6258c6358fcd1fa23a8c4e389711a32314c659852b1b823e7a68cc5c318e53a8e31789c707ba3a8c68c800d1dee328431789c514a62bec7da8f9e9a3331c4659852b18ce346463f8c4b1f3d3d564e289c70d26322c25b8f551986331c4fd8e41162e3a5c6318fd0998f271455a8c8b1cb233747cf4c63971a2ad431789211cc6318c5df840f18d637d45018cc71955271e4e38f9e95e331cc51b8a3515e1271e4e38e1d1ae225c455a89d71b8214ac59389c105f636826e0c9c51daa3ed47ad8c4b1b82319c63f8fd11e0e24845f98c6312c62f4c6354fb593ae322c55a8e97139e2fcc4db89631f6a3f946978e58938f3e7c4e28c53196614ac6338ed51b82312c63f8f0717e626dc4b18c6b1f9a3f4449089c718c6297c5e98e971fca34be17d8d2e9e0f271455a8cc31eaa3ccc66e8fd1165a297c31785911cc527164e28b7f16fa3c1c5c08e9717ca3e7a783ccfd1e0e213462c49c594a6271464c89711fa200343178ca116b23a742e188f296b332245ac8f0111e60f7462c8afb1d2e2f947cf4e9d99323f440068ef71d3a27bc4f98e591fa224845fc8c630fee271c62b8f9f18962e4c63f8bd3139e2fcc4e584d10eb2364264cc4810756315a4e3c62f150e26d463f8c4b1f3d27164e289c718d632645c08ff514a639fc7d08b5914a6271c4e28c6b19323fd45c083dd18b23f44006862f19422bec7804fa19f42315c6f38fbe9cff25c464485c31cfd2bee7ed8afa9cff140c73f497192e22a644e389c5185625c454c897b12e22a645ac8c53196614ac6338cbd1fea3c7a4bdc97b16b2314c659852b18ce2ed43848ab314523aec7cf8d0b189631fc7268fbe92f72ad45f989b71f3e275c6d04c2b98d63264615897b001a35cc4798f019dee3efa64ccc991d2d2a667cf89711532312c76a8dc114b62e6c5f9896318d63f947e68e9717023c0400689211a16318c5e98c7f14520b546338a150a563bdc62a497194b62e6c4b88d73153232f47fa8a991ad2) (ReplayFast.packedGroup 6 0x256c7b58e9513fe3e12647cd070e9230266508c09191e1d5400a8a209fb72fcc7778a5118ce14ac6598c3118a608d44ac8b4d1a0e1d246508c09191e1d5400a8a20930f261c7ed8fbd14b23b944aa8fa71556386c479895f1626153c3818c8d1f8a02dc56b8f53199e3ce431b8c511335261e7728c670a562fcc4c38ed114523e9c7778c3116ee3272768cbf311e63b445058bc51689282e633852b17e63b947d38eef18622ddc5288a0b141230a46d7863e930f319c2958cb318e13ef670d8a0b14123ef46d7863e93b7276c3498da0933726fc4ed8ed70d26266c4c38bc7074d3ef64798ff31f7925564aa8ee31d9525565048a0b18c233d46d7863e99eb23cc7f98fbc9fb7319c2958cb318e13b464798c671dca14ac7d38ed119663f6c629863f1fe633d2768ca51141628247688daf0c7d348e67a8d7d1fe533d65f985c319ea322274ccc670a5632cc6298a591d322d345c187491ece32846048c8f0eaa00545104e99937e2ce449c8e3c9c5329645cb8e2892731ee449c4a2194423a646bb4e758b8631262818f7898ab319c2958c5519113b8e5058a091b5e18fa7dec0b71b763ef2772cee51c2e0f742258f789dab02dc76a4c6198c23b8a70dcc611c3539e66308e789ccb31847324fa798c23e9c6244faf9f5e39d24b9c9731a45319e6308c6698e331c44aa4cb59a5a32d27bccfaf12e63de2618cc31189130ce6198c4896eb25cc7d7872516e93f36630895518ce14ac6598c709dcb3b947e68ee51d5e344c7ad810b1e11344e6308bc51c2e319c2958d131b7225cc7d78a53170229746168cdb169a02dc4a54fcd82163f325bac64b1ef12e3e5ad8b8114a629745c78a85144a18fc5ef8b749dcb25546308a531d5e319c2958ee5196631c45ad8b7d1b2e3d6c6c3884318f1361e7ad859f0a762df46c38c79186a3bd26cbcaab1f9a31e46cb8a5314ba18fc5498a5b13ae2a246588adb17e626dc6494a9395263d726cbcb9714f93b964aa8c611d5e319c2958ee518c225cc7d78e1718ce14ac6898d971896210c53a8c8519b62d3405b894a990b31844b98faf1c2e319c2958c551912140c2e18f78989725cc7d78a531702385c52e8c4b185a336c5a680b702423de2625cc6112e63ebc70b8c670a56315464485c30a063de2772ccb318e22d6c5be8c551f9a3b946968c4b190a275c5298f7f14ba00343178bf91a161fdc60a89d713820bec6d04c15991230547998cdd165a32c45438a24982b34b460a8a5317e628a44db8c931c1e0b542688d631d76351c6b58b99196a087c5e087090caa3a3c1018c3c95272a4c5488a2494b73dfc52d8e0f13f20eac7ae4ccf999e383a4a5c1211ef136e663089731f5e385c633852b18aa32242e185031ef129d64e88a749b2f385c6cb8db9108624146558c469b7325cc7d78a53170229746168cdb169a02dc0908f7894eb29d40064b4d98c2319c2958b4d1b7130b60068c2d19422f7c53a4d9798c225cc7d78e1718ce14ac62a8c890b86140c7bc4c2d950a30b25a6ccb318a53abe75783dd11e53f365558f089d5f25546308c670a563abc6078cb318e13abe630895518ce14ac6598c531d5e31c249bcf091f9a24da5a2c9b716262aac78489d713aa0acc1bf8e95168a2d346cb894b1cb53abe5b98eaf19423fca757cc6118ce14ac62a8eaf1d9925ce63089729f5f3ebc630cc611a5b30541c14b758c5e2e045ba8ceb1a5925664ac89391f45300e2098c029afb323c6be4c038746306256dcb4d15b528966d68a25180636ba49cc88b1831304e6098c4892e725cc633852a92e725cc6598c5292e725cc49c896d1dbd385e7648e169f5f3ebc66c4c15982a2cec7cf89c513be3bb455a8693137e368260acc1518a633f46458cab12aa30546298e1d1ae223cc49e896f1ef2267c6248b3b190e06244ef8c53182a33f466188f31d2e27145ad8b85108631ac55a8c4b1cb633745968a5f17162c0c4d689bf1dea18fc6508a251b5a18f46aa8fa718fe3ba42178a2d17e1267e2258c7098d730546298e1d1ae223cc49e896f1ef23a5c6358c49133e2ef459d8c870312314c60a88f3138a0ef460f8e97182a314c59d8bbd1daa3b0c02b83bd133e2e1464389c518da312414689451f4d31b66368b43177e263a60fcc191186307c109898316a131ae63582c702423b0a5a8cfa716a231fa636cc6118fe31b42278be89dab38746b888f3127a25bc0908f78933f30546298e1d1ae223cc49e896f1ef23a5c09481211d8530564aa8c491d2e27146298e1d167602dc1ee8c71182a2ad44ed899f0d263b546458cc31726321c4218c4b14da33745968a5f1a0a39645818b97135a26fc6d48a7d1f4e20dc635863f066a32846308c7f1bea18f42c88bc71406394c4c28bbd0ffa3c3c5d78dd6930b35542178c6d17e20c144f589849d2f2cec74b8f231f3d36e670e8de51b7225ac640496f92de25d476f4b3b9f3e2cec6298fb51676314c5f98f9f156a275c7318cfd1daa313c4b18a8913762f624b1c9551676314c7cf8e6319fa3b545f989631fd623cc49e8e1d1ae226dc62589d717262c545778a5f168a255c7bc844b18e2210c5c28d6718fe2fba7dace971f6a2f9467e4b3b938a3bb47cf8b9317e6275c55a8b3b1d2e2e444218949192e312c659852b18ce31fc4db89bd1b422c7c5bd84931de231ac4da84bb17a5)) (q (ReplayFast.packedGroup 5 0x38c67168a5116fa36b431f8ef7001a38c45cb83c5129924de49b859d1e2634445008c4e955b38b47328aac97e728d451b8e2d17e629446d6863f1aee376c5be8e8917122e5c53e4fa79f4e28ac71688f31e5e319c2958f2d1faa02dc6dd85c319112aae5558c789457319c2958cb318e13a267168dad0c7e154c5cb8e88971338b45c48a2b14ae2d746c0497f92fe38b251aca351c592e265c48e2c946f28dc716ce2d1c2e257c2258f7892bf0f74716ce2d12be31545148ee5130e3bbc7918bf29c5b31544af8a29130e3b947168f2317e531564c38c5514523b947918d2298ab260462a4d2392be348c4c3495f98ce14ac6598c709453261c5148c670a5632cc6384a299452257c73a8c670a5632cc6298a5917e626fc59c8b4d17061d246048bc51c51257e51488f317e6257c5898ed69ceb385c73a8c549daf2fcc76b8faf1b3928a65148cf51ddf2964633852b1dde30c46598b77046a314c4ac8c8f169928a65148cf49c5b083c52c8c670a563bbc6188b7702ce35f47164a29841e153c3818a2918ce14ac7778c3116ee342267ace1719ea3152691c8f318ce14ac6598c531a4526067728c670a5626046598c52930f261c6398ee51e462fca639c9871f9a3e9c6398c1314523b945a48e1718ce14ac3ec8ebf13ae26dc4ea8da10caa32d404c8a6d06ba3de467c8121166a2d34619874917b5304e62a8e17182531ce4798c670a5632cc62985c318e5313e5ea8c4e9827140c2e18f78930f261c6098cf71f4e2dcc6508c0e99ef319c2958cb318e1304e7e68c67182633dc5f98a8f18aa2df45298b5b1ece385c05b81211ef13d9e5a687491ece30247448c47145229745298a8514f229dc5128d15125223fc6b04c4794fa32ac6234f6796fa3d9a547cee511622a3a607cc61181d261e4c38fcd18ce304c67b8bfd188e385c5be8a57189231545148fe7189231545be8a57195620dc05b8b4d0e9230246834fe79ef204845a6874918123f9c53e8db499eb140c2e18f789b6b36d44944bfd98ce304c67b8a851c2e312462a8a2917fa2d3405b81211ef12ff65be8a5716b61d245fe8c091fcd312670b85c31891303e6078cf4930f319c2958cb31f4e314c63888f30b8631ce6078c729dcb385c77283dd08963de2772cee5130e3f344d989db18ce304c67b8bc51d31276e70b8e7518a93d9e3a48c091ecd2f165e289bf13b52ce659c89391c7926ce6338ee5130e304c67b8fcd0a562fcc4d98eef1ed6319c6098cf7170a3f6c5f989b318ce14ac6598c5318063d3c71d8c19107e256c4898d289fb73f6c62a4f6b9966314c6188b771fb631546018f4f1c7a38ec60c810501f6) (ReplayFast.packedGroup 4 0x16fa36ec6d94b7d96fa2cdc4dc898c9b7736ec1ee88f2937336ec4dc8b7c966f36ec59b8b7c9b7736ec7e68dbb18ce14ac7528e2d18ce14ac6dd8dd1196631c2752cea5196631c27e6cfcd1b5a2d34633852b1966314c76a4db392fe36ca6d6ce2d1b5a18fc77b87550ab62e0c6838749046a3aaa752cb7d11e6319c2958cb318a602dc75289bf1c5a083c2a78703144e34245be8b2b131936ee6dd8fcd146e25fc51a8add1c3639e46b88b751bc928d651b8a3512fe2df47168c670a5629446d6863f15ba386c6598d7118a639f460c8bab186208d45cb8ad49b67319c6d98c189cf328d473c89730a563cb46b84dbb96fa26fc7168b7d18ce14ac6598dbb18e23fcc6508755101e314c5aa8aad19123f8c4c68b2f1a3a30c2556c5c311e536ee4798c670a563cb46dd80b711e536ee6dd85c319112df67168b7d155a3e9c77b855b001a1d545cb8ea89f4f3e9c5f9884d15c12fce5be8bf31ef22d343f38fa697e725fc5be8fa718ce14ac79688c11bc92df67d383dd11e53e9e7d38fcd155a38b45be8dad0c7e29445f98b9714f92fce51a8a371c5a2fcc6bb8ddb171236044e88aab1c5a2df477b800d193624146c2853b171d2aae5558e310d2622c44d1893718f1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002100040080054000000100020440000002040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002100040080054000000100020440000002040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b36 : plus l z d 36 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ _s 35 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ _s 63 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b100 : plus l z d 100 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  exact peel_all [9,34,58,66,73,102,106,113,128,158,160,162,175,186,200,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b36,b51,b53,b56,b64,b79,b80,b81,b87,b93,b100,b102,b117,b120,b121]) rfl
