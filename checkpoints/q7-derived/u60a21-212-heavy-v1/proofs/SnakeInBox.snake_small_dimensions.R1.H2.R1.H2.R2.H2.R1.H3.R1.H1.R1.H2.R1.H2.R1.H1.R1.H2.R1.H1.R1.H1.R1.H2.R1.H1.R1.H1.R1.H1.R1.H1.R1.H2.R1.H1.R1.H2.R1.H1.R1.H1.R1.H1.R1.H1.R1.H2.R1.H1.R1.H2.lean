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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 51129505521691)) (leaf 140200686117039)) (.fork (leaf 53795217) (leaf 51132995575837))) (.fork (.fork (leaf 4227393) (leaf 69825498701855)) (.fork (leaf 473846227747) (leaf 4522453)))) (.fork (.fork (.fork (leaf 4391265) (leaf 125909315919971)) (.fork (leaf 123709085556881) (leaf 67627683438643))) (.fork (.fork (leaf 57056031) (leaf 35738221977645)) (.fork (leaf 58384717) (leaf 55040553))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 841863304062557166928214392852)) (leaf 599)) (.fork (leaf 57105189) (leaf 62127843434569))) (.fork (.fork (leaf 96214717030447) (leaf 4440451)) (.fork (leaf 68726792233005) (leaf 469148033815)))) (.fork (.fork (.fork (leaf 601) (leaf 4506063)) (.fork (leaf 583) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4292909) (leaf 4260217)) (.fork (leaf 439079592649) (leaf 4555261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(monoC true 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 33538661785629)) (leaf 52231030431771)) (.fork (leaf 137997233119323) (leaf 4972590))) (.fork (.fork (leaf 57285435) (leaf 460288582399)) (.fork (leaf 80814775779332) (leaf 4538849)))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 435857973953)) (.fork (leaf 105015642808479) (leaf 16084238292916330507))) (.fork (.fork (leaf 123709622493337) (leaf 4456873)) (.fork (leaf 69823350956063) (leaf 12644987756547))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4473301)) (.fork (leaf 693292364427837485998026178580) (leaf 4211043))) (.fork (.fork (leaf 58384741) (leaf 4571545)) (.fork (leaf 53778831) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 4538837) (leaf 68725718491165)) (.fork (leaf 841863304062539150880236142612) (leaf 35736342749209))) (.fork (.fork (leaf 4210971) (leaf 5014111)) (.fork (leaf 121510330736837) (leaf 120406926254107))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 127005338427527)) (leaf 55958169)) (.fork (leaf 4530727) (leaf 58384719))) (.fork (.fork (leaf 51809779796) (leaf 66526963769417)) (.fork (leaf 437603017411) (leaf 1138976170440675999679115264076)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 4407803)) (.fork (leaf 631) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 135805190037703) (leaf 4456897)) (.fork (leaf 139103322218701) (leaf 117110136348821))))) (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 871577492225609516479488393296)) (.fork (leaf 443643552467) (leaf 66524816023605))) (.fork (.fork (leaf 4571523) (leaf 128108608643239)) (.fork (leaf 99517413531813) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 55827081)) (.fork (leaf 46734143692805) (leaf 139105067032699))) (.fork (.fork (leaf 92918464454791) (leaf 84122371432583)) (.fork (leaf 46843117578) (leaf 53762445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 56924943)) (leaf 1049843277800734667185996464168)) (.fork (leaf 50601672770) (leaf 26941189365801))) (.fork (.fork (leaf 106115691307167) (leaf 4235779)) (.fork (leaf 615) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 4243739)) (.fork (leaf 53332287348809) (leaf 39058595863))) (.fork (.fork (leaf 54663675) (leaf 136904298930389)) (.fork (leaf 4587989) (leaf 106115557138605))))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 40133315338247)) (.fork (leaf 22541129293829) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 4391269) (leaf 62128917192721)) (.fork (leaf 4497955) (leaf 99509359386645)))) (.fork (.fork (.fork (leaf 53598585) (leaf 4309291)) (.fork (leaf 138003407855771) (leaf 123710025179345))) (.fork (.fork (leaf 44535388905489) (leaf 54628696190)) (.fork (leaf 67627683438675) (leaf 737863646672391243276268879882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 1105924)) (leaf 62128917192777)) (.fork (leaf 57662313) (leaf 47782756376))) (.fork (.fork (leaf 58384681) (leaf 18143888220177)) (.fork (leaf 52883652708) (leaf 55630449)))) (.fork (.fork (.fork (leaf 475457037097) (leaf 54680061)) (.fork (leaf 1158785629363652716749034520660) (leaf 4374811))) (.fork (.fork (leaf 44535523156041) (leaf 39192829977)) (.fork (leaf 124808194449539) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 96218475782191)) (.fork (leaf 68727060930605) (leaf 66527500738633))) (.fork (.fork (leaf 53926305) (leaf 4358465)) (.fork (leaf 96217938911367) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 96218744414255)) (.fork (leaf 30238247673863) (leaf 4473337))) (.fork (.fork (leaf 453979579121) (leaf 4440549)) (.fork (leaf 106114751766673) (leaf 43433863536647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 103916265447477)) (leaf 990414901474535384244131266576)) (.fork (leaf 44) (leaf 53328528793617))) (.fork (.fork (leaf 16079800114231795843) (leaf 96217938927759)) (.fork (leaf 141303956300021) (leaf 72019286745091)))) (.fork (.fork (.fork (leaf 56728311) (leaf 57269049)) (.fork (leaf 62127843385361) (leaf 95118293082253))) (.fork (.fork (leaf 56548065) (leaf 4571551)) (.fork (leaf 136905775440087) (leaf 86322064891931))))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 5218380)) (.fork (leaf 31339638497305) (leaf 4309289))) (.fork (.fork (leaf 95111044505613) (leaf 133)) (.fork (leaf 40134925950981) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4538755)) (.fork (leaf 55530505150469) (leaf 57072417))) (.fork (.fork (leaf 106115691372719) (leaf 1242968575345848894931856703606)) (.fork (leaf 663578176264681548157429039108) (leaf 47380054034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 136904835899561)) (leaf 134705544077493)) (.fork (leaf 48051224604) (leaf 116008879808643))) (.fork (.fork (leaf 42145980485) (leaf 698225385127853240133640929290)) (.fork (leaf 51129237069845) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 55433817)) (.fork (leaf 4506031) (leaf 478275953455))) (.fork (.fork (leaf 53565813) (leaf 4424081)) (.fork (leaf 57088803) (leaf 121510330736797))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 140204444672231)) (.fork (leaf 4235779) (leaf 4407683))) (.fork (.fork (leaf 55530505183301) (leaf 141303956119745)) (.fork (leaf 62129453998121) (leaf 58219437)))) (.fork (.fork (.fork (leaf 54139323) (leaf 440690401997)) (.fork (leaf 4424105) (leaf 85222151577731))) (.fork (.fork (leaf 469013799703) (leaf 87421577519247)) (.fork (leaf 58384685) (leaf 22541666164741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4407779)) (leaf 4596271)) (.fork (leaf 139103322218653) (leaf 460154348287))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 53746059)) (.fork (leaf 1064700371365736244199323451438) (leaf 53221707)))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 106115691372703)) (.fork (leaf 655) (leaf 51132727140421))) (.fork (.fork (leaf 136905775554777) (leaf 463107498759)) (.fork (leaf 1005271996146377638875499642902) (leaf 53331750412305))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 139104127393965)) (.fork (leaf 4374813) (leaf 42280214599))) (.fork (.fork (leaf 134702591025205) (leaf 55990941)) (.fork (leaf 54876693) (leaf 1109271653573455062323789299776)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 68727732084845)) (.fork (leaf 871577492225609516479488393248) (leaf 76424849481731))) (.fork (.fork (leaf 96214716899367) (leaf 440556167885)) (.fork (leaf 4342043) (leaf 1158785629363652716749034913876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 56515293)) (leaf 445254361817)) (.fork (leaf 4587981) (leaf 4505987))) (.fork (.fork (leaf 54696447) (leaf 139103053717709)) (.fork (leaf 4424149) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 792339655980340863884071403552)) (.fork (leaf 58384693) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 136901614280873) (leaf 57826173)) (.fork (leaf 95111849811981) (leaf 137996964618331))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4473257)) (leaf 91819355463811)) (.fork (leaf 35737416622125) (leaf 4465183))) (.fork (.fork (leaf 43756789853) (leaf 4276579)) (.fork (leaf 139100905971885) (leaf 16084304263614980227)))) (.fork (.fork (.fork (leaf 52828443) (leaf 96218610196615)) (.fork (leaf 4522457) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 51407077454) (leaf 95119232573485)) (.fork (leaf 4530727) (leaf 135804250415303))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 473711993635)) (leaf 1109271653573455062324326301760)) (.fork (leaf 1049843277800734667185862017064) (leaf 4407687))) (.fork (.fork (leaf 62125695672337) (leaf 681)) (.fork (leaf 4424161) (leaf 4325753)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 4391281)) (.fork (leaf 1188499817268455153417153937504) (leaf 101717107974297))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 437737251523)) (.fork (leaf 443509318355) (leaf 53332287234073))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 455590388467)) (.fork (leaf 53823291506) (leaf 127008962797667))) (.fork (.fork (leaf 4571561) (leaf 4227345)) (.fork (leaf 4506061) (leaf 85221748859011)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 99513654550581)) (.fork (leaf 95111849844781) (leaf 112705378295821))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4456911)) (.fork (leaf 87421443301511) (leaf 29139004465157))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 1262776220732490710621275799678)) (leaf 653)) (.fork (leaf 99515801968661) (leaf 124808731320451))) (.fork (.fork (leaf 55450203) (leaf 26941189365777)) (.fork (leaf 106114751783085) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 55794309) (leaf 4268551)) (.fork (leaf 68727597867061) (leaf 4456951))) (.fork (.fork (leaf 42682916941) (leaf 55530236715013)) (.fork (leaf 52822711) (leaf 4440501))))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 69823350956087)) (.fork (leaf 136905775308983) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 53401953)) (.fork (leaf 4301323) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 43488321625)) (.fork (leaf 935920755438411884356153589818) (leaf 50064736314))) (.fork (.fork (leaf 53330676293661) (leaf 53328528777233)) (.fork (leaf 4588001) (leaf 69827109511223))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4276581)) (leaf 95115071070253)) (.fork (leaf 14844279480323) (leaf 85218258280459))) (.fork (.fork (leaf 4587983) (leaf 43085619283)) (.fork (leaf 35736342732817) (leaf 625)))) (.fork (.fork (.fork (leaf 58384713) (leaf 4506089)) (.fork (leaf 16079734143533146123) (leaf 4473305))) (.fork (.fork (leaf 123709085573265) (leaf 62129856700463)) (.fork (leaf 62129454227497) (leaf 113810124972175))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 67626341195803)) (.fork (leaf 136904298930329) (leaf 135805324288227))) (.fork (.fork (leaf 55531042021381) (leaf 37933755179011)) (.fork (leaf 46732801122309) (leaf 34636696870927)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 172)) (.fork (leaf 48933703852101) (leaf 62127843434573))) (.fork (.fork (leaf 58203051) (leaf 4473271)) (.fork (leaf 469282267927) (leaf 58384705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 9 (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 54499815)) (leaf 58383297)) (.fork (leaf 68725718556701) (leaf 4243755))) (.fork (.fork (leaf 4374829) (leaf 467805692693)) (.fork (leaf 455456154355) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 96211495673895) (leaf 58384669)) (.fork (leaf 118208171548823) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 4440533) (leaf 91818415939715)) (.fork (leaf 55253571) (leaf 72018481422339))))) (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 56138415)) (.fork (leaf 4325729) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 38790127635) (leaf 58384695)) (.fork (leaf 4407759) (leaf 2163392811492445440261135065858036871672676356)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 61027123585039)) (.fork (leaf 4227429) (leaf 58384753))) (.fork (.fork (leaf 623) (leaf 24740957921293)) (.fork (leaf 955748349207967563039883952259) (leaf 66524279119897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 138003542139035)) (leaf 95111044505643)) (.fork (leaf 95115071037453) (leaf 112706183602245))) (.fork (.fork (leaf 4456857) (leaf 475322802985)) (.fork (leaf 940910596906454227163330347068) (leaf 4358445)))) (.fork (.fork (.fork (leaf 4399639) (leaf 141304224751809)) (.fork (leaf 58399683) (leaf 57809787))) (.fork (.fork (leaf 7194383321030331514884) (leaf 13745036271623)) (.fork (leaf 4555181) (leaf 1208304440598833875863278780520))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 53582199)) (.fork (leaf 439213826761) (leaf 72019286777859))) (.fork (.fork (leaf 4292987) (leaf 54483429)) (.fork (leaf 569) (leaf 4571571)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 990414902064898750246649135120)) (.fork (leaf 101716973494325) (leaf 56154801))) (.fork (.fork (leaf 42686259806) (leaf 476665144109)) (.fork (leaf 436126442177) (leaf 125909316690019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 871577492225609516479219892256)) (leaf 99513654485013)) (.fork (leaf 990414902064898750246514917392) (leaf 134702322327605))) (.fork (.fork (leaf 53330676293657) (leaf 57730333745161)) (.fork (leaf 86322065793051) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 41877512257)) (.fork (leaf 18143888236565) (leaf 140204578824415))) (.fork (.fork (leaf 22541129293831) (leaf 139105066262651)) (.fork (leaf 56171187) (leaf 35736342732825))))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 74225826193411)) (.fork (leaf 4489725) (leaf 56695539))) (.fork (.fork (leaf 450892194535) (leaf 80823165411331)) (.fork (leaf 4407703) (leaf 96211495673871)))) (.fork (.fork (.fork (leaf 4506029) (leaf 136905641074869)) (.fork (leaf 130) (leaf 139103322218709))) (.fork (.fork (leaf 141304224751841) (leaf 1010224359954776731096469012504)) (.fork (leaf 1158785629363639204299945443412) (leaf 99509896421429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 95115071037483)) (leaf 452368769771)) (.fork (leaf 53330676293663) (leaf 96216999387271))) (.fork (.fork (leaf 476933612333) (leaf 40133315338245)) (.fork (leaf 141304358772929) (leaf 130306155323469)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 113811198828687)) (.fork (leaf 53959077) (leaf 466060649233))) (.fork (.fork (leaf 130303739125805) (leaf 792339658304644129070137147424)) (.fork (leaf 35737953542169) (leaf 58039191))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 463241732871)) (.fork (leaf 464449839883) (leaf 92919001391241))) (.fork (.fork (leaf 112706183635021) (leaf 871577492225609515379708264480)) (.fork (leaf 137997233119347) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 452771472107)) (.fork (leaf 35738356211759) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4522423) (leaf 4538829)) (.fork (leaf 4473241) (leaf 66528305913909))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 87421711769627)) (leaf 1188499817268446144018875940960)) (.fork (leaf 55528894341157) (leaf 99513654517813))) (.fork (.fork (leaf 4563499) (leaf 5021748)) (.fork (leaf 1059748007188411278803332268172) (leaf 69827243663455)))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 46440415236)) (.fork (leaf 137997098901619) (leaf 53332555735117))) (.fork (.fork (leaf 119307280507017) (leaf 112711552966797)) (.fork (leaf 98) (leaf 4358443))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4555257)) (leaf 123709890928845)) (.fork (leaf 141304358969569) (leaf 136905775440055))) (.fork (.fork (leaf 106115288719541) (leaf 56711925)) (.fork (leaf 1010224360840251973481320841240) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 62128917192781)) (.fork (leaf 101716972740661) (leaf 55531042054213))) (.fork (.fork (leaf 4243837) (leaf 58384657)) (.fork (leaf 1138976170883411369896697167948) (leaf 61027123585063))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53975463)) (leaf 56892171)) (.fork (leaf 1247920940039705221736103870584) (leaf 123709890863261))) (.fork (.fork (leaf 4407727) (leaf 4342113)) (.fork (leaf 792339658304644129070137081888) (leaf 4227369)))) (.fork (.fork (.fork (leaf 38118957065) (leaf 121510062301261)) (.fork (leaf 35738356228129) (leaf 55974555))) (.fork (.fork (leaf 107211712913411) (leaf 58384765)) (.fork (leaf 87420906365063) (leaf 1064700371882249584611597336622))))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 69827243728959)) (.fork (leaf 66527500738601) (leaf 4292929))) (.fork (.fork (leaf 122) (leaf 56498907)) (.fork (leaf 29140078370853) (leaf 649)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 38655893521)) (.fork (leaf 140204713140347) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 4473321) (leaf 54319569)) (.fork (leaf 51944013910) (leaf 464584073995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 7129)) (leaf 101717107974313)) (.fork (leaf 464852542219) (leaf 226))) (.fork (.fork (leaf 4588005) (leaf 141304358969537)) (.fork (leaf 68727329169461) (leaf 22541666164743)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 4309293)) (.fork (leaf 437334549187) (leaf 53331750363153))) (.fork (.fork (leaf 55614063) (leaf 4243813)) (.fork (leaf 965653078595662189055595044870) (leaf 23641312026627))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 671)) (.fork (leaf 44535523123217) (leaf 53614971))) (.fork (.fork (leaf 140203773452463) (leaf 100615582834823)) (.fork (leaf 58186665) (leaf 4538831)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 53332555735073)) (.fork (leaf 55073325) (leaf 124807791796355))) (.fork (.fork (leaf 53205321) (leaf 53188935)) (.fork (leaf 4260161) (leaf 4440525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 3 1 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4489665)) (leaf 250)) (.fork (leaf 99516339658901) (leaf 136905775325399))) (.fork (.fork (leaf 54352341) (leaf 55777923)) (.fork (leaf 434515632827) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 812149115899509319876720771140)) (.fork (leaf 85214097530891) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 51129237069837)) (.fork (leaf 69827243532351) (leaf 4366867))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 106114751766697)) (.fork (leaf 53332555767837) (leaf 4391293))) (.fork (.fork (leaf 49796268086) (leaf 478410187567)) (.fork (leaf 464718308107) (leaf 4563499)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1247920940039705221737177612408)) (.fork (leaf 4432411) (leaf 443375084243))) (.fork (.fork (leaf 100617059377319) (leaf 55810695)) (.fork (leaf 822024830477183337389646970892) (leaf 137997098901595))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(monoC true 17 5 (by decide))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1188490447982663666200514658400)) (leaf 4407799)) (.fork (leaf 40133852274697) (leaf 54893079))) (.fork (.fork (leaf 4489723) (leaf 4227441)) (.fork (leaf 100615985488007) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 4588029) (leaf 4301323)) (.fork (leaf 52212482138) (leaf 4522393))) (.fork (.fork (leaf 96210421899303) (leaf 134702322065461)) (.fork (leaf 98416693764227) (leaf 58384737))))) (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 53332287332425)) (.fork (leaf 56187573) (leaf 455858856691))) (.fork (.fork (leaf 139104664330421) (leaf 4374825)) (.fork (leaf 54303183) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 4489629) (leaf 141304358985919)) (.fork (leaf 4424129) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 42334217707533) (leaf 55417431)) (.fork (leaf 53332555767885) (leaf 643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 585)) (leaf 55056939)) (.fork (leaf 140204578660475) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4588009) (leaf 62128917192783)) (.fork (leaf 72019286728707) (leaf 4440571)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 1064700371882249584611865968782)) (.fork (leaf 100617059360903) (leaf 62129856716879))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 470624609051)) (.fork (leaf 58006419) (leaf 68726792429613))))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 31339772813337)) (.fork (leaf 122609976598687) (leaf 137997233135739))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1188499817268455153417690808416)) (.fork (leaf 68725718556749) (leaf 40134926082057)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 1109271653573446052925511303232)) (.fork (leaf 4506001) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 124802288099427) (leaf 125906229502117)) (.fork (leaf 629) (leaf 4374849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 106115288703129)) (leaf 579)) (.fork (leaf 127008828317795) (leaf 452637237995))) (.fork (.fork (leaf 435992208065) (leaf 62129722466349)) (.fork (leaf 69826572574767) (leaf 4243741)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 24740957888517)) (.fork (leaf 76425118900227) (leaf 7147429601283))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 451160662759)) (.fork (leaf 66526426865737) (leaf 53025075))))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 473980461859)) (.fork (leaf 53332690018391) (leaf 4342045))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 757673105447744466510940487698)) (.fork (leaf 54494462076) (leaf 53332287348821)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 827006209390692394298373619726)) (.fork (leaf 58384761) (leaf 40266702889))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 57252663)) (.fork (leaf 4522491) (leaf 53332555702301))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 4456849)) (leaf 4571537)) (.fork (leaf 53008689) (leaf 679))) (.fork (.fork (leaf 100616656707719) (leaf 4424141)) (.fork (leaf 66526426767385) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 5218911)) (.fork (leaf 112711552868493) (leaf 140203773255855))) (.fork (.fork (leaf 58384665) (leaf 4342033)) (.fork (leaf 639) (leaf 140204310323383))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 87421577486363)) (.fork (leaf 120406926319643) (leaf 4440541))) (.fork (.fork (leaf 40132468775) (leaf 106115288703145)) (.fork (leaf 4210987) (leaf 64328745918563)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 117110136316053)) (.fork (leaf 665) (leaf 4489645))) (.fork (.fork (leaf 4473239) (leaf 29140078338053)) (.fork (leaf 66527500640329) (leaf 437468783299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4260113)) (leaf 931005867666333555936184696888)) (.fork (leaf 136905641205941) (leaf 59930430972003))) (.fork (.fork (leaf 4260137) (leaf 53002939)) (.fork (leaf 69827243729007) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 4522465)) (.fork (leaf 4588027) (leaf 136904298930391))) (.fork (.fork (leaf 44964896879) (leaf 18143619719177)) (.fork (leaf 4440531) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 911196409186092209084383756336)) (.fork (leaf 4407767) (leaf 122610110881991))) (.fork (.fork (leaf 94018647187587) (leaf 47245819920)) (.fork (leaf 5014110) (leaf 4424089)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 476799378221)) (.fork (leaf 56908557) (leaf 451026428647))) (.fork (.fork (leaf 47834058006599) (leaf 4243757)) (.fork (leaf 40134925950983) (leaf 66528037642313))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 44535120011273)) (leaf 42336097181701)) (.fork (leaf 58384725) (leaf 432904823479))) (.fork (.fork (leaf 4325659) (leaf 123709890961617)) (.fork (leaf 54532587) (leaf 141303956299993)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 122606218076311)) (.fork (leaf 931005867408065628105368862776) (leaf 43891023967))) (.fork (.fork (leaf 130307497500845) (leaf 64328208916533)) (.fork (leaf 1143928535060736335292688089166) (leaf 62125695688749))))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1084509830362490931463398277174)) (.fork (leaf 641) (leaf 54712833))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 140200551833775)) (.fork (leaf 57645927) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 1168690358751333830316596461656)) (.fork (leaf 4555201) (leaf 4440477))) (.fork (.fork (leaf 461496689413) (leaf 62127843418185)) (.fork (leaf 454248047345) (leaf 4309347))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 85218258296859)) (leaf 53942691)) (.fork (leaf 64328477483107) (leaf 50467438656))) (.fork (.fork (leaf 42334217805837) (leaf 4456919)) (.fork (leaf 80823433846787) (leaf 4374835)))) (.fork (.fork (.fork (leaf 4407735) (leaf 4506085)) (.fork (leaf 4407711) (leaf 127004935774343))) (.fork (.fork (leaf 31339772813353) (leaf 1193447346517305449837751713954)) (.fork (leaf 911196408632676376074215096368) (leaf 5021876))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1143928535577245169356555534414)) (.fork (leaf 58022805) (leaf 13745036271621))) (.fork (.fork (leaf 48453926946) (leaf 66528306044981)) (.fork (leaf 141304358985975) (leaf 127005338443943)))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 85221614641283)) (.fork (leaf 4497955) (leaf 4588003))) (.fork (.fork (leaf 4358513) (leaf 4334095)) (.fork (leaf 4276521) (leaf 57629541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 55531042086981)) (leaf 4325755)) (.fork (leaf 1079557465668652625655670014100) (leaf 62129722662957))) (.fork (.fork (leaf 62127843418129) (leaf 66524279119913)) (.fork (leaf 4309361) (leaf 92919001325703)))) (.fork (.fork (.fork (leaf 154) (leaf 56351433)) (.fork (leaf 136901614297269) (leaf 78624276406403))) (.fork (.fork (leaf 4276601) (leaf 139104127590573)) (.fork (leaf 4407783) (leaf 443777786579))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4227357)) (.fork (leaf 4432411) (leaf 100615985504407))) (.fork (.fork (leaf 4538769) (leaf 131403384971311)) (.fork (leaf 4391267) (leaf 56875785)))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 742796666782183246296282071052)) (.fork (leaf 101716973658265) (leaf 57990033))) (.fork (.fork (leaf 131403384971431) (leaf 43354087511)) (.fork (leaf 141304224555201) (leaf 141304224768237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 931005867666333557036501762104)) (leaf 105015105904687)) (.fork (leaf 1168683104938148213610415063128) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 4325757) (leaf 8246941245443)) (.fork (leaf 35737953558581) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 72018749874179)) (.fork (leaf 95117218521101) (leaf 123709085573325))) (.fork (.fork (leaf 53017886822) (leaf 466194883345)) (.fork (leaf 40669405231) (leaf 97318389293101))))) (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 136901614280857)) (.fork (leaf 45636067449) (leaf 42951385169))) (.fork (.fork (leaf 99513654485029) (leaf 1158778375661147563935220793428)) (.fork (leaf 53331750395977) (leaf 4260159)))) (.fork (.fork (.fork (leaf 4555263) (leaf 15976151900248694787)) (.fork (leaf 48856629288) (leaf 26))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 41743278143)) (.fork (leaf 120407194820635) (leaf 140202699514015))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 109410601984131)) (leaf 4456953)) (.fork (leaf 4522451) (leaf 467671458581))) (.fork (.fork (leaf 56367819) (leaf 4522493)) (.fork (leaf 55401045) (leaf 43435608825863)))) (.fork (.fork (.fork (leaf 54860307) (leaf 35737416605713)) (.fork (leaf 11545476112387) (leaf 861672761804897222335639683100))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 97318524526737)) (.fork (leaf 4440573) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 470758843163)) (.fork (leaf 123709890896077) (leaf 4555259))) (.fork (.fork (leaf 4571585) (leaf 114912858316945)) (.fork (leaf 99509627953173) (leaf 577)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 55024167)) (.fork (leaf 4325725) (leaf 35738356146207))) (.fork (.fork (leaf 444985893593) (leaf 141304358985967)) (.fork (leaf 53330676293649) (leaf 54843921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 657)) (leaf 4596271)) (.fork (leaf 4292907) (leaf 69825498701903))) (.fork (.fork (leaf 67627952005219) (leaf 1010224360840251973481186525208)) (.fork (leaf 56531679) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1178595087991454503742496538716)) (.fork (leaf 53331750035473) (leaf 85214097530899))) (.fork (.fork (leaf 67626206978075) (leaf 4522489)) (.fork (leaf 45501833335) (leaf 4260209))))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4440493)) (.fork (leaf 96214716899371) (leaf 29139004497941))) (.fork (.fork (leaf 4374827) (leaf 18143888236557)) (.fork (leaf 645) (leaf 15971647750865510403)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 40134926016521)) (.fork (leaf 4555177) (leaf 52642485))) (.fork (.fork (leaf 62125695672361) (leaf 56335047)) (.fork (leaf 4358525) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 140204577906811)) (leaf 103915996749877)) (.fork (leaf 911196409186092210184164016208) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 48934106603593) (leaf 68725987057741)) (.fork (leaf 35737416605737) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 54335955)) (.fork (leaf 99517816021045) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4456929)) (.fork (leaf 140202833862815) (leaf 4268551))))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 14844816416771)) (.fork (leaf 4325697) (leaf 53385567))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 44025258081)) (.fork (leaf 1247920940039705215139034103928) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 14844413698051)) (.fork (leaf 123710025212113) (leaf 61027123585067))) (.fork (.fork (leaf 647) (leaf 139104933028021)) (.fork (leaf 461765157637) (leaf 99517815234611))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa411448c9919226aa513c9ab0b0208a2512c7cd1355288e29b89aa944309a44d54a1f8ca226aa50ec3bd1355286e07689aa94331c2c4d54a1788d626aa50ac1971355284e18789aa942326b42c589aa941f26b416189aa941b1acc4d54a0b935610744d64a099356053c4d64a0793561dc44d64a05935613944d64a039356180c4d64a01935a0dbc4d549ff935602944d649fd93561f744d649fb93561ffc4d649f99356080c11449f7935617ec114489b913626aa4fac9ab042a26b24f9c375135527c605589aa93df1f944d549ed8cbe26aa4f5c64b046127a64d6867d05ee1b1428f89e78026279616b83fc933f267c4cd8813005a116c12b826503ea04f42b989a2935f26ac46488c5135d275e15e891b123224544e885f90fd211b442889c50aaa275c1e849e39386105c3e8809b08da1fec4d349bb8e0e150c21189df12ea25cc23783671376266c409899f12ea07d409e89dd0ae60a2c4d1837304ca0b1c22d8399041203d44f149bb84ae00b4180820904ca03d446883091376063a4f1c3f5031d277e374897513bd27860ff85f712ce25ac37549df8e82063a4eec99b102623e447a81f5027a15cc4d049db9102276c43f89d1127608624edc9410fd127664cc86df1012220c440805106421c7c1e887e90c4e0c444ebc73906652756411887f09b2272a4e9c8630365274615e85f908da1fec4a181d31361273e3b784e3043926c63cd89b1108e212438f83d100d60e524d8c9990dbe0314313806b0e3e21341e849cd9386273420b87d108da026c4d849cd9386105c04d887d139724ec10c49c98a72270e0cc89c78cfe074c3cd89c5138e212442689c2938f271c11d85d30cfe0a4c0e987e900d6245c1e849c7818a0e5436f8999108e1c7c488891307a21fa428382930ba52716425884f138720244cc871f1383189c36f49bf913a1fc24dec25706020d9a4ddc3f50c5d26e637484a90e8218bc4d949b786660f424dac121073214341fa89b3861225c40c749b1934e250c3fd83d103a601aa4d7c1d500a526b63cb89a89357140c4d4c5e1068d269e49d8941043221ec3f449a586b623c42f849a391e623dc4d0c35b130a17c24cfc7bd133b1d644cdc813055926662b48482932f1a742194995899610ca4c9c5ef086526461ab8432931f00c4219498d8fee10ca4c5c1bf08652626219822b02c5261e21986d102c5261621982e302c5260e23c84f49303069c27a497f8b6e13d24bec1910c2525ee2a8861292f319d430949778b2e184a4bac61304360e0a4b9c6130fda0e0a4b8c6130cca0e0a4b7c43305e202da4b6c433105a02da4b5c6130c2a0b724b4c61307120b724b3c61301760b724b2c6130da60b724b1c7b109e925861e484f492bf1c5427a495d88e613d24adc5af09e9256618a84f492af010c27a4955860613d24a9c4f5005e08a24a8c4f5037a08a24a7c4f50b8a08a24a6c4a7016d252e2ec80b6929302dc3f086ce928f02dc13d86ce928b02dc1e786ce928702dc38e86ce928302dc23d86ce927f02dc18e86ce927b02dc02586ce927702dc40186ce927302dc30c82dc926f02dc1c582dc926b02dc05e82dc926702dc36c82dc9263160c27a492f857613d2496c6a909e924ae16e8147016d24a616e8765016d249e16e84d7016d249622282dc9247005c16e4921905e0b7248fc58d05b9247635b82dc92370b7438c800092330b740d18000922f0b7418b8000922b0b74023800092270b742ae800092230b7414d8000921f0ecc0b1490d81c6058a485c70302c524262318162920f0c1c0b1490580be058a481c4f902c524060b1883f086523fe0b1859d086523f616a816291f7058c3c2843291f3058c110843291ef058c1be843291eb058c3f9843291e7058c141843291e3058c335843291df058c340838291db058c1f8838291d7058c08f838291d3058c39f838291cf0d0411448e580f208a2471c7ab0451238628d822891bf092411448dd8c6e08a246dc77b0705236610b838291af181c1c148d58706120430948d383560e0a468c38303d6184a467c16301f21b3a466c16308ea1b3a465c163033e1b3a464c8210451231e0928228918b1d0c11448c3895e08a2460c1df045122fe19f8228917b1e9c11448bb8a2a08a245cc245045122de3188228916b08a402d84f4916708a43c784f4916313dc11448af845208b427a48ad84520e1427a48ab845202e427a48a9845210d427a48a7845205a427a48a584520b9427a48a38452002427a48a1845220f427a489f845210b427a489d845202c427a489b86c608a244cc4210d9d225e3ba86ce912b029c36748938b661b3a448c3190d9d223e40086ce911b157c367488b853a1b3a444c6cf00ee02da443c6cf0f5202da442c5190d9d220e3678635016d220636780d1016d21fe3678817016d21f636782b3016d21ee367869f016d21e636780fd000121de367847f000121d6114828f09e921ce08b822890e31ccc114486f893608a2436c1cb045121ae2e6822890d300043c986ce90cf000427f86ce90cb000411a86ce90c701cc00048618f42000242fc50f0001217600d800090b715d40004859855e000242bc69b0001215600086f905b9214e000845d05b92146000866d05b9213e000872905b92136000848f05b9212e000832b05b92126000805905b9211e000878d05b9) (ReplayFast.packedGroup 6 0x20cc13b83710cb2211451b84c5138925be383846f12de0d9a59fc8f3167d2cae1bc8b2b059d2e26179809692df26244b788f111e617c41328aa3166b0c040fa825692df2cd44b74b478dd2176c3838265168e16aa5c3ca3310812e0e488891917052e16489891b17072d5c5774b8187560d4c263869913492ac63838975030216141b3846f15620994412818f0fae2dfe2d581d896fb177c0694b7b83261cc40e48aef08ca24541184b7984b2002c47e4b778dd2108a560c46915812dd64b18a830d7d2dce5ac836708de1c1a5b8ca8f05c12dbe46889b5058e150c1b9842305162cd44dc4b6d951e21025b5c8d311fa1514245816c96d3107c0b74b6787ce185a5b2c9df08452c8e591823096c72a742f44b61896e18e40e24b3196621c1a5afc6d50c3610aa5aec09306b6266c2964b5b875617c434c835296b310340fa8257060209925a5c399169612a25a4caa909520e64163854306e6108c14586e91692176a582c3c312a603ca5a1ca8f16852c0e21e8b02960305745804b25964a00624e4c1ef139126d658289b4964f2c9c109499f933e14324ebcb0507e9268620689a0956323445584b138fae20941324ae1832612641c682d30c16199c193840515c22c4c12885cb08da11941188ad91566275a5abc23116ab11942e54b5385ae11825a8c68b169f0f140014b4d952e15f25a5c2650e0e0c045984b49930e0d6c1328707098e16ac1d58b47904a1f5a591c31f16452d161ff8638968723a447680049273040c16f4a8d951a24e2570cae113912d061c784bb03292cd647b898713120d6c2f88b350e0d2cfe32e877711a226cc47b8b3f08461f8c145898713120d6c2f887070d3216ac2f687d70dee1ab24d9c1810bb6076406689b2967f268c1d5858506ce23444dc846f0e0d268e2068353098e1a644d14b3d875626861a984c70d32268259dc2110a5d2aa6554826492df25bc1324b3987fe0e7259bc6450b7d2cd6551846f098e0d9c1d58584966716ac2ed4b3186ce11ba56fcadf0f012cbe53286fc938b28fc4e24b2d85e6091a595c10500aa1d42594c7e310092c9e4188b258482267e0908b05960a267c1044b23896e03a41ce8b218af217ca58fc361057a0944588cb11097d2c762bc831f163712dc1ce499d860226740494b19883e158258bc7f91356153a58ac60b0ccd2c4e3e88417074a1d44588c0550daa041430d842b06f12c3e1bc810500a92c36179812292df261c1ad89bd8e0e266c4de846e95c32b840f74939927225ac4b7816a961703343bb4b098bc602bc244880c960f18bc2114b0581ea1c1a581c4ef16031fbc0d8856d0696272257fc8090e3d2bf637686a295f723842344af9883e059257bc1e915eb1b540b9861b0d8d2bbe57788470e3e0e544e683a50bc6203424480af0f0202fc36a4af391fe0cb2454c6e3115208fa495ca4112e60b2c2c882770fbe196422f8a37124e24ac4aa49d193a225043f44af18862247c1124aef93321b7c06289cd074a178c4068489015e1e0405f86d495db2acc3f44aeb8bc61b5440680bf09121e040574ac99506258c41d82eb0fbe084422f800d15912ba642488470daa02fc3c080af091220342f183a5139a278c1ca84a10e3e2b9e2838ae592220f42571c46d0bf20862570c80d091202bc3c08adf817e1b5255ecabd1089271652e86ca936f21444db89c495bb289c11e8322934f0af42aa831108da17e44d34acd9506256c5664adb898a1b2a56cc915123226c2562c92f05022b54562877e95af24bc1408ad5158a087256ac92f13060e44140865495a70b5c4224ad192b624bc4b489650efe2b143884acf8c8a1f4a566c1310d7d2b2e179834c95931afc2078954958f1dcc1734ac58fa6191441d4ac3883e10ea560c62113512afe322818c957b0b5c0094abb85d60f140064ab9908a0b5c41949d793ae269a55bc7fb0fd12ad63e8846c95671fec0e949c982ae1bcc0a489c8956325cc4ba8309031e1d040664aaf86b609944cd8aad84ae0c02555caa30be12aa60fa825706020d9c2378706954f0eac263835a954b064c04a86a30dda177c40287e3084612a44ef8399058e0dcc18f84b7073a15e42f980e904612a8e40985729337266c09e499d933a02224e1c09b1385271e38789c6954315a43a649a983da26a254fc525049d2a7631d839e9537114c0c34a9985f6009a54bc81f0afd2a5615c86a6952710540a24a918ec61352547c35f01312a363e585349517099c3274a89877603aa543c2910cf12a161f5811895071cd424e4a81839a173a53fc33100cd29f606086da94f711040bd4a799056162253bc2c10d6129d620d814c94e71dbc2714a7186da028a4d6c419135929be0a589ac94db1da44d64a6b89ba26b2534c2071359299e2ff89ac94cb26b41a284f494c726b403f84f492c7258c4d64a61889e26b252fc1851359297617b89ac94b7008c4d64a59903626b252bc57b1359295615b89ac94a71a944d64a51882626b2527c1431359293611b89ac935726b430e89aa949726b421f89aa949326b40bc89aa948f26b417689aa948b26b441489aa948726b415f89aa948326b42f584f4947f26b41a884f4947b1e444d64a3b89f626b251cc233135928de2b483cd05b928d62d389aa94670c4c4d54a31807e26aa517c7fd135528b62ab89aa94570a544d54a299356)) (q (ReplayFast.packedGroup 6 0x2b9616b85f495ff0f8c37685b90bbd213651b82f30cb12ef6283823b072a2ef4426884915fd2ef65728bbc9723182c33383271721266e0978b4b83522c9e59380a9058e2d2c12b899b07322acc2544b0396061b524efc2c706e521562b189eb80fa2eb622689c1882214cc4e0832f17592f0608a8b5596aa2f0455489ea95672aa41454b5592de2f024e0c0390b960c344e04aef95de172c232891b046127360ab891313992bbe0ab891315dd27064d28230934716144d183aa923324645aa89c092332464118491182ae24444e6cbbd074a27324e0c15712222bba4ccc9c113312dbe47988fb16dd2f164d38bc508d9269e4d38ab310aa212457449a790a226fc3f44ae9901226c24dfc9bf15d202dc3a282dc95d32ba436786a1016d2ba6000875f05b926fe4df8ae90002133c16e4ae98d9e0ad405b49bf816e04a416e49e3953e088a4dbcad903a6246c48c85550ff61ce44db87e893a324545de89cd074a055a58fca990f592a9654184ea934325a44b38bcb9512115a5dbca8f12d6259407d8a6b0ce126d631e84c515792d2e4da8b4a957b29f451f8a73157a1b125a3c4fd05a52aa647d88f911ea2aa24e1c9c304312ac653c81e4976b289c06a88b9035d2c0605f8b0093ab221c0d24bc98bba291c3d749b391be1c142234b73919e232c470842707e52cfe3fd84a096f7255c4ad86d516f6025435186ed0bbe201432e8777167e2dcc5e08157022a13f4169860b0cce0c9c09987b7136621fc4408883179227545da83ab01e20e945588b470462108c2a18bb7063e276425b839d0af217cc0748bcb09322444489861b07a21fa4215850706f2041402a84bf0ea2094416789cb08da1fec25082710a8d26ce5bd80950d461bb42ef8805167e24045b989b313120a2c3f18423168e0eac4d086d5154a126430d842b06f2041402a8b1f1012055c25f825113a2255c4ad89e316f6025435186ed0bbe201459f89b312022dcc4c4828b0fc6108c5a383ab13421b5455284990c3610ac1bc810500aa2c7c404895b02ae25644df86170e622ba4138854693c70b3c3a883a513c614f42a349bf96f6025435186ed0bbe201459f890116e6262414587e3084626cc1da8157154a126436a861b08560de40828055097e09445a383ab13422c7c40489d1146228a446e89f911aa25644598a1b137d2c7e0ab84bf04a227445528499163e03c44d38739146228a446e87e30846277c4fc88d512b2255c4598bbd177e273430b83a50ea20b3c50d83b5137e26e44278051136d26e650d8957116626e44e9805106422a824dfc85710b61b041668593106a09643df835506f60f4c0e089be937325644598723020e0f5c57d82590f7e0d541bd85c70cc626fe45889bf01be06ba59fc8fb167d26ce5bd80950d461bb42ef880513122dcc4d9828b0fc626e421149d19092214442a887d1012272c4d889d108da074c49e8ab693a321f44e8821895cf1efc2e388b093c727344f18bbd09422b9a57dc72307ae09641aa81e10cc606bc0298895111a22124d4c48b07ad26ce5bd80950d461bb42ef88050cba1ddc383826517920eac41287d70b5626ca4dfc621137e26a457d88b096f71b540c984990c3610ac1bc810500aa12fc0ab8251160625644ab895b116624045bd8ae113b6185c16783ab13422e1448a8809046211942e58ae904e2151a5c2cb851706064c24c8b1f01e2269c39c89b70fd22b841678a1b1136289c4d881d317861fec2a3846d179a237c02983d30f7e171c5e383d104e220244d88b1f01e22f0c2a389990dbe0ccc313819d0e3d276e36a81930932186c2158379020a015425f898904a2276c4ab8ae1059e256c48a8809046211942e58ae904e2151a4edcaef13b6172c145803908ca14cc1188411089a01f42b1827d15621dda5eac67706852f4e32e880497a3177c3764bcf913606ca5e6c335139526764ce826495fb02542ef8afc9797276c36a8251097e015408283790856186c24c80e904612ede2a1831f096e0e742bc85f31312214c11880e902ae126457785cb08ca025435186ed0bbe20143f1828b13b62edc36a4bc991ea23e44d04ba994fa2ea25e3c86510d222c25e2c87d139603642f1880d091202bc3c080bf0da92f0e01e83ed023626dc18887e8978312a41cc82c7015206a4097824b00421344384864b0be608c42bc89df073a108c25b8543063d2efe552873115de055a5dec0c5072a1b7c38f884713312eee4688aa995522d664de8aaa9347268c5ac4bb988ca07225dbc61b04a210ac587cb0f097d272e15e85f913952ed620b89c313952ece46f80c89763258c54186be955b25a44b289830a0a19524eec8fb13ba2ab41324baf832612624d2c91515de055a551c05714061a424cdc989130e07d44cd8aa313492eb658186d497570f141754abd957a1b2a5d4c67d138929261bf8a490f0d2e9e53e867d17452e964e987d903592e8e51f86cb17432af44e74b9f94f221841304b9d951e25ac4b28b1710162cde59b818c97371cc430b4b9983ea14b25cbc96309d603fc35f4b9594ca0e444c186fc972709dc41c8976972304cc3db4b8f9506258c35f4b1d85ae1b224f5c28b164e06a4097824b0042134438489eb0be626ec58e49bd930a0d6c4de8264971b0bcc14b4b7592b204c45ba49b591a226d25c5c95d1282250c0988b750596) (q (ReplayFast.packedGroup 6 0x128c5314cef94ae32a2676ca5712ae07cc0f48ceb99522ae45d84ce990fe272a673cc9d12762b8a5d1c883110226fc550c1ad15412cf647c88f5081a2cf253cc88110fe32744a1894112762ba45718aec939b24bc2b789ce922325744b08b2b1222273459f8ae8952f01441e8871f0fd2151c10086530b4a2a5a550c80900a22a824f4c95f14f227a253ec95f14fa2e8a5c5ca7d14ae2e2a547c05107a21c7c3f48311151d339602883d10e3e151c01e8a9697ab29e45298bd4974f257c52e8ba699c7289c54182fd09092f5e4fc85d7001e2f5a670c89d0bae13c43f84c0990ca175c01d8c08965f23fc08187c1165d337e4fd80ad0e2e156a66ec89d015a057c3f84cdb913a1ecc3c187f099b310e43b6809e99af27ec29880450ab5335644e853106f61fc2669c9f9092a164c5eb4cd1913a125430687f0999f23fc32283af165d298e44386450dce298a666c9f902e22f5a665c9f902c22f5a664c89d043e1fc2663c8ff04ba2cba662c8ff01162cba661c8ff0a5e2cba660c8870196298a5e4ca790ba20f945e44b738bce21c45b94a9d953a04e24e9c89b14fa274a56ec8c515062b7265fc8cb15261aba65eca81010532ee549896d093d32e65138a830b7932de5138a8300a532d65138a83064532ce5138a83035d32c65138a83090929de49a8a77077132be5418963084932b654189630ef132ae541896302a932a651f8a7d0d95329e51f8a7d0f112bc653e8a3f15e1329653e8a3f0449328e53e8a3f08612f3602883d10e3e1554547499990121c7c3cd899891ab23541e284971799328646a86450b922f3264fc8d502262f325e0c6d502e62f0427e859a96031b545808172968f1b545e08b46962b0b3c58a83270809272616789c9015e12225c8cb9102ad32760ab82510579326e0ab83a5082d326610c860909b20f024e3c2190c1217e44e34c97843213640784b35966a09924efc309006a18bc35e499f86120a2c4cf89de96070c2401a899f0b1d2c1e583830896172c2c18449eb85160f8c4f587e300992c961458035164a0dca5a2c28b0732277a594cb290515215642a827d05152d2e08881c516962d124e0c111038a27043a480d2975b2eb40f38110967304445a58b389337266c29081c496fb07145be89c0977308c430b8bb916052c861188b2101d12e665cc8092964f2c9c23e83e2992b16e41f14b7f8e0e2dfc0c74b3396661c1a649c741031d275e4eb818e992300d41cc858e96ab00d437486bc96cf2d545b348d38bae1f9c46948b18bae124c4584c8f8bae0cda646c5d70cd1322e24581b6971b040c0678b8c9317040c337898a92ab040c1d689549913040c4214c87878a03744aa4a37878a181451b4c85878a12d2641c3c5053132061e28364949b0b5c0328a4c98ff0b5c0f14c7d85ae1ad263dc2d703f531e6056810d11612216056868911092756056827913a931de05687ea98eb02b42a54c738f661cb44584af38f660f7c5794c718f66075a637c7b30a91301e21c85a9180d31b621c8151146d31ae179801f171931a617984911315319e17983b701cd31961798297180d214e179862510a5318e179840a98c30bcc1ae4c5f8a6219844694c5d8a6207844424a0d892a00545064c5b892a12c44424c59892a070c5794c57892a1c6c4ea4c558c1208041364c538c120d841e04c518c121f444e34b3f8fd2151c188811a977b1fa42a38b3f1779313e322872b131525de322801112ed313632287951499312e3228541146d3126322867a988f19141c34c458ce62bca621c10f15e531062d18af291fb10dc47e4c3f86ee234a61ec285141930ee0e088b098730f644584c378cb6275261ac47713a930ce24689d49863049c4424c2f87f22212616c10b131530ae143898a98530f6c4c54c278dae25da612c6fb12a9308e0208c06984301a44294c1f89d228da60ec1810eed306e351809498330d8407849c9901a272254bc3ed152d2a3e39c8a9786662662564c95915912b165398ac495af29cc56b4ba594fa2e925ceca9717392b465398ad0970f2a3c5c34c17952e0a92544ca89074d3056544863e98272a441074c1194e610a2607ca730efd303653984ec981729cc3624c0990ea0fa2603c8890d0929fe53f8466980b2a7c2034c03951e0f72531ca6302fd300654f860e97ff2a3c3384bfd951e0a225fdca970ad52fe654b868c97ef29e41a14bf594f201ea5f9ca9708052fc653c851e90a7214c1c94bef953e203a5f6ca7f039d2fae54f84f297d32a7c0594be79522139a5f2ca9710392f8e54b845097c32a5c17c4bdf951e059a5eeca9f054d2f6e54b857c97b32a5c0124bd791aa1b025e3ca730e952f365208062978729cc0ad4b8d920220525dfca27177d2dd644483e514b20d240988b750d0a2e341654aa592c62a925daca831769275646489d4979f29f45e74b9795062e5a4e2ca7d138926be54189ae962f2a3c58b4a49953e29225c1ca7917912bce5148af295472a7c5514acd92c62b325d4c95f17512e1652c8b7496932dbc5a449bf937e0c824edc96314b22a92570ca890f921cbc0c484da974b226c5108ba4956f29cc4b489650a522b1259dc1110e921bb25cac8ff12d2259456a8b9516760d924dcc3c509812efe5418052976f28ec5db49cb936e11b44e5825102ad2ace53f864c95b728fc53e81d115b5) (ReplayFast.packedGroup 6 0x31544f68a25173e082c6f14df59676306c0c984991ace37ce6b281f1117536ae45c8daa9bd72cc44d18db310e625bc4dd831f12d625946d18deb167537c612181dd1af137566ea8c529bdf29bc6624ded9522370443e887b1a0a2d944b789bb063e2cc44d181bb1ae226944db8d3717362c3c0c98c9d18362cec2d881a1133a314c51289ed1aa537ae5f98b37966e2c5a6f4cd65026e22ea6f1c09d152d36ce4398db29177359445d8de790be35926e0cd051ae22d9459889b71b8224ec68e8b0f1bce372c69b892f0502378a6f3c281125e2d944db8d1d161e25bc4b4896512b6378c69b8dd7040a2b546158401195a00345d58529181d37965b28b3113461fd46b88b35117236ac65a899d01aa090c5554de3936e34745878b651662268c3fa8b471b2e208c6dc88c5196e32645078a1314362f0458a867d14fb07cc53e4abb8a5204c46078abb195937864708b651662268c366897512e622f44eb8b070e0a28b466584470c561ae418d8c411775377e2f38dc89bbb1c146af4dd38efa2e1a5d2cb651662268c084897512e6370c5d24ddb8c92357a6e0cd0516ca2cc46b88d97104637046ed8d97104624ec64b8d6511c204dc4638dc89bb72b0449d8c971aca376c6e58dd31a6d376e6cb8823136e376c5b28d7116be12640c98ac11ba222ec598896912ca0aa46e98d3714b22564552800d19022c141c88aaf11be37226edc20b1931372e6e58b349bb30e446154dd796d204c46564dd584ea26726e9c2a911762d9459889a30fea170c6e48cb5115e1d745e34dd19176306c5b2896f13760c7c59889a30d9a25d44b98a8b0d1e2d842da8dcf13ae2c1a6e7c8dd01ca0e5a6e6c9591549372e19e83f71af136e64628db89b932d9459889a30d9a25d44b984471b8f03946af4dc5918a36aa6e1c3b51abd370658789b7127634726cfcd9f17e5262652b8aa4930f2d7c24c819318362f445948987131222626dfca8b0ade2f9430f8b609b7b028446f8c409b772a2c5824db9943a32da6a2c94516f92d666a28b589b6f13844de4d01993a314a5bec543063e26945be8b611a0136d645c8a1d196d36ce4f8860118652c464d28b671736064c60d8b1117a136966cc8da516bd36c66cb88231276325a6d7ccaf1572353a6adc91b122a356a6d6cd37161d363e05087db137a2b046c78aaa9b57287c65b4da9928a369e5948b5f1b4b2f4424c8c1b03252eb65498443186627c45d64d6798322d7c6b34d7d8fea230c4358d7d196d368e5498443186627c459d4da18a762b2c60a4d9f959e16fa5d7cd091ae236645e88bae9b3b25a44b28b049b3725a44b28b049b332aa44b78b289b2f2d1c5c84d9588e214f40d64d5b8cae356a6c9c5b5019136466ab8c1d13462cf45988b5f16ca12640c98c1b17a22ca44c389891701362e60d8bd115220c1459689e11b15217e435887d10f6246c48a8bc70a7a217a6c7c8b91b1b035465a4d8b856232526c4c4e11b05361e1b58d85946631026c1c9ed10e630ca6c0c8e7188135fe38987d9035935f65008c329af72cd46bccd79155d2c464a28b11165135e64788aaa974b22dc5d24d7790e61f6c6194d75814230cc4578c4091332aac5534add95ba22645ec4d7396aa2cc44d187f5118a32da6b8c97512e635826b7c9a90cc632da6b6c53d08e22a3a6b5c8cd11962f626b4cccf085e2fa257ec49916522bf40c94d67961e327242fc85f151d359648d8ad9122a339659f884b109e21446724d6391a2275c4ef4d6191a2357e4eb8b069a0b25d46824baf98362ebc5af4d5d93760c7c4d28bad167634066808b289ab716b45474d099aae25d44b98d0896ab355c4ba8c9316a935664608359088d355e4d28bd310aa2f446804c0392d625945378c029aab298c41d8c0a9aa72e7c5bfc09d0359307660e897516fd35463668c1b16c203940ac88a9199601245188bba9a9f07cc65148d59302018446a4c4b928625046254d4d92e22c1a67accf51046220443f8943128224ec5748c9915d9352e5b789bd0951352655484a89a8f202402889bf18d9351629f8c409a872cc44c18aae9a8314a4605493d880232ba49fc93f127a28da69fc757194534f64b889d69a77283c52c8a531a6e2f0445c8d3985fa32ca69bcb6716bd34d64c98997182d34ce4a28c689a63326c628893b0f3a270a697c1d10e6e314c5de4d2d993624ec4e14a9d8f8a2a72695c55302761cdc52e89571a4e0a846954d2192322d5c5e28d211a262bbc576853d15d134ae4e28a4305b234a65c48ab29a4f255c2628a5d0e6e32a45a88ab099ff327467f4d239a462712692cb1316652f862808be09a47214c16c4d21956a2b7c5848c9a9a3f2b0466a807115cd347664e8ae29a37238461c4d1992ae345e52f8af09a2b256c52f8ada9a27212c4278d1190122f3242ac94510a9343e3828cca95e713845794d0d946a332a635cc6b064a2fe2685c085181d2e062068b809a132344683cc93161534164eb8c909a072b7c5844d01983633ea59ecb3d11f62c4a67fc93b138d33f643f893b1936270a67dc19316ae1264588cb1119d133e651c8bf099e72c3c5908cf2926b24cc49a8ab099ef23e447a891797322d744c28aaa977b2ef448b85470aaa046a48bc913122e26c267acb47172133ce24c8b5e99e30e8c1f28c0b13ce2ac25d3ca3912be24c44e28ba70b42)))) (q (q (ReplayFast.packedGroup 6 0x2d9459889a3134a26dc24c8b9b16be359c5878d651afa34726f6cb651662268c3668d7112ea25cc45e8ded1baa256c4e58dd716ca22f46b88dc11662268c3c58a5b172a2a445ed8a931bf626f446f8dc8972b22f45b28d71172a26f446f8dc89bdb37b44ce4dfb917a2d9459889a30d9a35c459a896f155630ac18d8a67019222d466249cb939637544ad8b6510ea35c46e08b31136e378c69b8193161e306c68e8dfb13422c3c64e8c1b117a2d946b88b3112de26ec18f8dc90896379445a88df16762d4c5578a6b110d2686288899c9bf724bc6e08b651662268c3c5896f13760c7c6b88b3517b609cc0508b3b137a2abc55589831b7e37ea443c505198d272e5b288bd1ae22cc44d186cd12ea25cc4e58b4116ca3754443892d12b622f46e08b3113461e2c4b4896514b62a940068b691902268445e8b651ae22a445ca89bd11be37224d0cbdb1526066c45a8dc8939737b44ce4887910e21d469b8b0f139537565b288bd1ae22cc44d186cd12ea25cc6ea893b11762d9443a8b6712b2375c09a896f0932064c60d8d711b822cc44d1878b14b626846158b9514ce260c5488cc515262f6a6eacded1339268645e8b3113461b344b789bb063e26f45d98a9b0b6a2d843e784bd13412e560038b651662268c3668d71166a25bc5558c2b0636299c4548a9917d121d645e8b651662268c3668d71166a37ac06a814115562ecc4de4ded93ae2c1c46e8705088d33e64f28cf89bcb26dc3d2844b1bca314a6f1cd7116ca12645af8b0f193a370459889a30fea2cd44e88b09134a26dc5cd8de3117237ac6da8ded05fa283c5008a1b1a3a2bd45958c531b1e14a40f9867d186621d455e4d899bca315245dcb651662268c2e189b71ace2d7c45d8b0f1a39378e443849916be2c3c4e54dfb94de2ab4282898b9902330a6e8ca67199d367e63282ca9bcb2edc59d4de19b822d9459889a30f1635c44b58965176e26746d18aaf14de2ffc548834f169937b65b28b3113461fd445c8cb69bd72d9459889a30fea32d26d1c53f11ce368a6e0cb651662268c3fa85c31ae225a44b28d051b8237ac6e58ded1ae22d945988d051bd6268c4b7896912ca37846f2892f050214a44ad8ad1158a303c45a8aaf0b3220ec6348acf04862c144ce8a931b4537966f08d7116ca2cc46828deb1b9626946f28b9b0326306c6e08b671ace34dc5878d651ba2367a6f6cac11be226746e28db916ce2abc6b38b9f0a52256c5624df19be22cd26d1ca2b188137866b88b65166234146f58dcb134a37945cd8193183637044b789bb063e268c4b5896510e636cc6f08da31bda2cec4ce8b17048607744c580e09bd737046828b6512de26ec18f8b31134635c44db8deb1bf62b046d98de31b122d9459889a31ae216c44ce8db9155e29bc5ca4d899676306c0c9849916be2c3c64e895b156e2abc6c48db91ba9378e6fd8ac116ca370459889a30b86378c5b28b31134637046fd8ac11b6621cc6f58d050fea25bc4dd831f1ae2368c59d85b1133a37146f689591bae36e455789831bdd36e647084e1157728ac6204dfb9bd62d946828b3113461fd46b889a5136e37ec497828112b62aec6dc8dfb1b8234141408df5125e256c55d8b65117a37ac59889a31ae214a455b8ad1155e22d46fc8ded146608346204db99836064c24c8b9b16be36e46e28b0f133a327413a8c529bf72d946e08b311346170c6fd8df516ca22f46e08d051662268c3fa8b471be6367c5878dfd12ae256458a8d37143632da6fecb651a0a37046fa8df31b3e2c3c59889a30fea35c44b489651bfa2d946828dc11bea37cc6cf8b0f117a25bc4dd831f1662268c4b4896511be37e469b8dd7040a2c145498443167628cc6204dfd955e0e444c18b05040a17f46eb8b2f1a6e299c6e2899c9bf7306c0c984991ace359415488ba9bf32d9446f8deb1b82341459889a30fea25bc4dd831f1ae237144ce8cb70b62280c59d820d1881367e59889a30b8625bc4dd831f12ce25a44b28c9d1832359445d886b010e368c5b08da1960a03bc25e8da09beb37ac5b28dc11a0a25bc4dd831f1ae22cc459a89a3136e25a44b28db31bea36dc6f689611bc2267452d85b104ea2a9459d800d183632040c98ad509322abc5af8d891bef2c3c6804deb9a0a2d944b78deb125e0a044ad85291bd22adc6078bab185137a64ad8529077e303c5fc8ac307a936de43988bd0fea32dc65a8a0101aa30cc6db8aaa9bd72d946e08b311346170c6f58b651b82341459889a30b8635c46f48df71bd22d946e08d0512de26ec18f8d711662268c6f98d9f1526368c2218391115e2cec5578a33188137de60d81930932359c6b288bb10d62a2c6cf8a93072230cc5578a0b11be31026f5cac11bd6378e60d81930932359c5cfcd65118e04dc42f4deb96ca2cc44d18dc11b6621cc682896f13760c7c4b589651bd6368c59d873d162e038455f85bf17f60efc4c58a6f165d367e4b489651b3e2c126f9cb65117a34144b789bb063e2cc44d186cd12ea25cc545868f16c216d46e789d7160d37a65b288bd1b8234144b789bb063e2cc44d186cd0b8625d44b98de91ace12640c98c1b1bd62a2c3478b610b6a373c6af4df596ca2cc44d18dc11b66170c4b789bb063e37d45488dc110fa21ec6828b651662268c0dd85c31ae2365c411891b122a16c40d0899d1be6) (q (ReplayFast.packedGroup 6 0x32da579cd57183a2c4c49d8dc1162226dc4b4896511c22bcc6e08db71b4a1b346e08b11118a23846ab897512e6111c64980e5161536de6db85c31b822c44462893b136e27445878c9d1a3a26842948c191b66217c4a28897125e35745aa8df71ae628ec6e28a1b01f627a45954af3881a268c6c88b31161e2d5468e887d10e62bcc4398d57183a2c4c59e88c511c231c4674810104fe0f4c64780c9088e0c6c62f8b7911b2138462c4ce990e610344628ae3196a280406a8c3716b613844c28aa695e72bcc4628a270aca16ec66a8c6f19d12bce4d0895b0a522b1455384e115e62b8c1e98c591416315a579c4e110e6280c5008af3186d33a663989ff15c531c64628a2718de31c45718cb5019227fc37f8c729b6f24ec6e08b11136e36dc6e08d57183a2c4c6748da51276251457e8b1110ce35946e08945118a1b346ea8da707022d7c24c819318362f4459488cd119e23d447c8b53168e184408488c51aae25d44b98a7115ae257c58a8a1b17392b5e49789451b82259c4b4896515ae273c553859915562b2c1df8ae116fa1ed460a4b5396e627626dbcb551662369459a8b0f1b6e34725cec9d3076a341a433cdc11622238443688669b4f25146d34ce9928a06ec2e18dc1162224ec4db8b0f19d2327468e89a110f621f44398db31aba25b45ce8a910342314c4f68d53943a354a5cec281128a25ac4b48965162e2e743808b53077e320456a8c2c9b4f33a46d34897850224bc6e089b712d225945878ce91a3a256c294887312da2b14607859910762b0c5868d33159e0f540278d358caa34d44a8807495fb365c4118c971ace21fc57e4bad9aca230c6f3496d92da2ca45d64dc59662268c4ce87f51b892e9e33e8ba690cf231451385c30fea1b345e38cb7196a032443389ff1426225c48684cd187232f4668874e9bef37046fb89b695c7231465b4df796aa35cc6d28a1d1bed37566ab897512e606d45be85b51b9e341a5a8cb51138937b645f8a1b177d37064db8b651ae225bc59889bb13460c7c6e08ded1baa35e44ce8ae3158224ec6f58a8b0ae214ac5d28d6513962d8460d819309322d7c5878d1d1b7a14a4557898d15a12e965b28b311ae235e44ce8ac11bd62a2c4ac8b471346365c411896912ca306464b8c9d10f621f40988dbd155e263c582820516d22e145d88c5514ae2e9458a4dbd945636f26f1c1e9176137ae4ba89731bd623744eb8b069bd722f45b28b3113461b344ba89731bba111a571cb65166235c46f68dd51af226746e089a30d9a1e2c59a897512e623842618da3137a2aac4eb8b070e0a28b468788a90c5a242c5ec4d79966a144c2568d78973f26dc60c8b9f15c537566e08b6512de26ec18f8dd51bd62b044ad8de30326306c5ac8deb15822d946ea896f13760c7c4ad8de3032622f460d8b3113461b3429489a513962b445b088b51b25269645e8c1b16ca25bc4dd831f1662268c366897512e615bc5b085b51b9e357a6f5cdc1069e37ac49d8dc116ca2cc44d1878b12de26ec18f89a5136e2e6c69b8193161e306c64e8d1d17a235dc3ed8db313ea27b45ed8bd91676314c5488a9504b6378464a8305051a2cb44f04dd59b8210246ea8ac1127622ec43a8b669bab37041a78dd5161e37ac69b4dd5927637540c98c1b17a237045b28b3113461e2c4b789bb063e26dc64e8d1d1aee1f6c6d98d8313ea2f6c5ec8b3b18a62a5412d8de1192a0a346c54b59951614ac4e58b609bdb37046f68ac1069e37b45608dc116ca2cc44d1878b12de26ec18f8d71166a25a44b28b59125e2cbc4b08b95133a368c4de8aaf1556260c4e08b0f16be375c24c82050326306c2888bdb1b7e2a4c32a49c19ae22d945988b35134637046f68ac1172a26746d189bd15562abc5ac8b2f12c224ec49789b7193a34743ed8d8318a6276c006859117562afc29489c10ade303a5cacb59165e25844978a5b154a00345d5852914e2302a597cded158237045b28b3113461e2c3fa8d71166a2cbc4ce8da3137a2aac5ca8b0f1a6e287c65c8511121e2f925cacb651ae22cc4597899d12762e52597c93b1bda2b046e08b6512de26ec18f8d711662268c4d289b71bd62e6c69b8193161e306c64e8d1d1aee1f6c6d98d8314162cec6298dbd14d62edc55780e1130614145974b599bda2b046e08b651662268c3c585c312de26ec18f8d711bd624ec5ac89a1161e2d7c4ac8dd70932064c60d8dfb16ca2cc44d185c31bda2b0449d89a1161e2d7c24c8193183637ac5ac89591bae0ec46e0896f13760c7c6cb882314b62a940068b4f1b1223845b28b3113461b345a3897512e6231c2238a71153232944eb8b15076a2c1a6c4cd65192e1f6c6d98d831b1137ee4ce8da30a222abc5ed898315260f2c6fd49a1936e327468e8c19173d2d665b28b311346170c4db8b671a6e359c5878b9f1a3937ae4708b651ae237045988b3513461b343fa88c51bd632dc0648a03121a2d626fdccc514de2cea4e0cac11b822d944b789bb063e2cc44d18d77138227d4601c505180527063c587db1b662f6430f89c0972b2d9459889a31b8237b4560878b136e34743ed851117b5272e497895b16ca25bc4b38969010a2b4460789830b322b0c6158acb1b1f1aec5444ded9bda10246e04dd59b822d9459889a30fea35c459a89a5136e12645cd8b5f161e37546c78d1c9bab) (ReplayFast.packedGroup 6 0x2eb64db8afd161e3274629893b1a3a21ec43e8b7e95fb2bf45798bad12c214a45c2800d175629c46064a0b94862aca57ecbad1aae30745898dc112ea25cc5458afd158222f42b78d450b6a282c6d28d910d9a373c6498b0a941724ec4db8b0f193a347443d887d14162eb4497852915e625845c2800d175629c46054a0b96fe314a6c1c5b5117a355c4ba897316aa2cc44d186cd1b9e275c4ef4afd951624ec5d68d57183a2c4c6e08d97104626dc57e8da51b2222046cc828116aa360c2b78d4516fe326443f8a0a9b072eb45798961125e14a45c2800d175629c46054afd936e2c3c64e8afd18a626dc49d8b0f1a3a21ec43e8b7e95fb2bcc5d68961125e14a45c2800d175629c46054da98cfa329244bcb69198934364728d0c9a0f355c4ba897301ca341a4c3c9071151282e470878b0fb635dc5ec8a0b0c3e31044c34a4f945230e26f1ca4f1bc52dfe07b8b7e9b3b19f45d484491815356e43589451b822a2c3aa87b91a8a356c00682cb190226e46ce8d8f152634cc44b8c329ab721f443d8af31b8236c44db8b851ab6314a6d8cc191b62327443f8da9161d225e2828896975b37045d688811b3237044a2893b15fa36546b24bad9b82251449d8afd136e2c3c5d68d1c9ae731645bc4bad90fa21ec6ca8d6497b70cf41fb8b809b1f259c4b484bd1b1d25be43f8da89b33220c6d44dab93fe27f461c4af39b82274458489b716222bcc56088b91b5634245d78b311b322c3c4d18bd1193a1fd460d8193093225bc4ad8529125e2f6a4b7cdab1a122cc44d185c312762ebc58789b71a3a37044b78afd12ea275c4688b111aae25cc6b28bad1ae6370458889b7127636ac5d78b0f1a3a342459889a30b8625bc57e8bad151635946cc8bd11836064c24c8d829ae71a4c4ef4dab9b822bcc4b389691b5625146b9895b0a5224bc6ba8a8b15a2303c4c185991076313c565852b1b1e2df26bacd7504fe323c3fa840d020237045798d73125e14a44ad89451aae30745898b11158222e44b38969176615bc5be85b51b9e317a5d9cad1181e260c2cc8aa715962ecc54d85b515122df26bacdc115e635cc4978d75161e14a44ad8db310fe25145948bd11836064c24c8c9d16222b0445c89d1161226dc5edcdb5196e314c5078a1314362bd45ed8b2a9ae735d45878c9d183236ac6b286931b6635d45878c9d183235944358dab10fe37045888af3158222e45d68d730aca16ec0508c6f1b1b36345bc4d759b5636cc43f8d57183a2c4c6e08b1115e62b0445c8d910fea32dc65a8a03140203546ba89869b5736cc43f8dc116222bcc56088b91276274458489b7128a36a457e8b29161e2f4464e8c1b032612646d58dc11276251457e896712d225946db8a8b162e36dc5458db310fe37044a28b2917a2306c0c984991b52355c60e8b1315e6259c4b4896510d6360c206808716fa03bc25e8c150bca2b3c5828a9308860e446ae8aa713e228cc46f89d518892c5e6b2895b0a5224bc5628c0f0b322b2c63483bf182a19045be4dab96aa2cc44d18b350b861fd46d58db5196e32d44ce8c53141e284c50d8a8101aa2bd45958aab0cee036c0f98a7f03fa2d3c5d48d65104e2eb26c1c86b161e327443f8dc115e62c4456088b913a22c244db896912ca1fd44b68db5196e2c146298a131436081457a8b2b15f2255c0f98a71138936de4a28db310fe37045798b11158222e44b3896912ca36dc4ad8529125e0a045688ac5181e22d42cc883b159631a45678901077e2c1460a8a9308862df46ae85b50192142c3cf889116f136de6e0893b128a2bf46d9887f16222bcc56088b9144e35945d6886b0aca16ec4038db718de32dc6c18cb4912328cc62c4d85934636145574d8393fe035406f8ae7120a2de244bc9f11ab936ce49d8d97104626dc68e8c971b66355c60e8b13136e24ec68e8b0f1b221fd45798ac11b822d1c58888b91b2e208c4ad8529125e36d465b8c99141e284c50d8bc117b62c526d9cd651b822c3c4408da9110636525edc1f31ad719f455e4af3927637045888d57136e25d44b98af311a234245d789d716622c3c4d18d1d0fea35ac5798d091662268c2e1893b175e2c3c4db8d1d1b8225bc57e8b1117b637045798d091b322f4460d8193093225bc59889a3136e24ec5d78b0f1a3a36cc6ae87f50376327458889d1161225ac4b288971172360c5498891162e21f443d89b7152206846a98c52962f2c5c1d88b191b6a32dc6298a1314762f5457a4d83917221cc3fa89d1161226dc4b589651b0630cc62989f5140206846718cb115ea2a045ea8677025a1d1c55f8b170dba34cc2948df697b72eb40f88d649ad7277c6bb8a01135d37de1df8c6495e724ec6e08b111aae30744db8b1315e637dc579893b1b822c444db87f50f1623142618cb7140235dc68e8b0f1ad636a26fbcd91161e347426187db10e621f46ab8c1d162636445878c9d167a10345138df7128a1f6c4398dc1136e25ac4b283d318de31dc62b8523141627d44f889ed17b22f6c6ae8c53152a096c54889eb051a217c4f08aa70a2e29bc55f8bfe9bef37dc47088c515c627fc5008c3719b631ca6e2c9d5010135ce5d68d65118636da6fbc873117232dc65a8a03140203544ea8c3516f2217e4738c449b6f16ec4038c6f1b6e315a440c8811b5126866378c3695e7179c5794db79402))) (q (ReplayFast.packedGroup 6 0x111a42ac8551b4d37ce4db8c9d1be6314a606cc0d10aa369a606cd4b13a230346e18b2b16be12640c988c512ea25cc43289d7160d219660d8b65162e1b344dd831f11ba18ac22386ab16c2377c4e54dc396ca35c45988b35118a2c5c36687f5021225d44b98a1b1966370c5e78e01137a237c31584470f862b044eb817d160e28c46204dc392ea25cc6e14e01918a2c5c3fa8cb30d9a2aac570890d1c022b02434c86910ca30e2606ca7113a226dc606895b151e29c46bf8b0f1bc636c41b483c713b22ca45e88c1b032612645af4a8f923624545b38b5f161e32747048e0b18322a3a606cb2b168e32747048e0b1a6e2584606817719d22dfc6294ce9958e296456648559b620da41e389d910aa2ca45878bd11836064c24c8b5e9bc724bc5b28b170d9a04244608a71139e05dc6a58ac71bc62f046748d59158135fe4db8c9d1c12382c6bf8c5314b230340bb8ac7159930362948c0c949f22d45684d4b92ea25cc1ac80e51abe369a6bdcafd1c0e26da6edc97512e6376a42ace091c1606b24a2c94511a235ec42a4b45928a2d1442a8d4b149e268a69ec94510a937a64a28de896df25145a28b6f095222d459889a31a7a267c0ac8d43146203946654d5d928a3572592c9450a862c946a48c90967b25144cf4c1d967a307262acb9118a92a5e5c88a96968f2d1c58a4c29928a30a2615c945185531a64a28c68989f25146274c979722325a706c945168932665c88c9896272c4c60e4b29928a2ca24ddc9451375382e4db887b19cd38264db887d19cd381e0ea8ce69bbf23846ef4e05928a26ec18f8ac1139637ac3208b609c07275c46e8b069a0337f46804e0191c218aa6ffc8f311ee245a6fecafd136e01b46734df395fa26dc3ce8ce69bef26dc57e811d00da34dc6fb4da7968e27445958b151b4d343641b8d0c91ab26b446a4db794be29a46db4abb91be2aea45bc8b719d12ba66728ae89bf314fc6204df5946a23743618def81ca332a443c5951a1d379652e8ca49b130c6c315491d981e24744e74dfb93c625e45f4490f82b22e7a65cc5d11749343e46e8a2d1a1d36fe52d85591549214653485b111aa167c5f4493d92b224f25dec9a71779358e55a8b2f1612326a6b3cd671ac921565a28b3109512cce48c8aef1362344c5ab8d02961736c44ae8a57151604c45d8800d17560aa46b28529125e303a6abc8d11aae2c0c43a4bd397a62ddc43a8973161530765e98c1d10ea2ccc5bb4b9190462d1c5c84bd397a62f4460d885519f733ec6b14bcd909e212c40488511799270648c8aef1bc134964688d24972b21f4679ccf319cd2cbe56f8b2117352c0e5818c911b1725c44eb4ab184ea2e0a525ca4b1561212650a8b009b0f239c6c34dc59872062c5e74a339466217a5a6c9ed10e60d3c3d287db1b8a2d324f5c92f0502303a69cca131a71251e5c18a9117c52b5e56b87a293d3284c4f44bc995be272245dc8bb18a121d643a8bc91836251c5e84bc99282250c43a8ae91a262d5c68149e79822279c5e448758a860c7c58d8b21093221d460d8bd113d6212429e8bbd125e25145948b5f161e250c4a08d13136233f443f809d06d233fc4ef8b2a90eb21d465e8b57125e2b7c5848c9b1286250468989b106d227244ef809d18a126864d08cb099d704c467548758a7a2f1245dcaeb1935338e45c8ce2965b20643b089769bc3344c5744ceb92b607442628a5719d5356647085e71ab1364e4d58cc496b3344c4d84dbd95a6004c31e8bc2974b18f46064cd1820209fc66a88b0997b2d5c681499787ca256c027834914ba277c2628adb129e0b645868c65132e12aa5ceca53173930b625189ce95c32c5c3fa8bb51555248e4918ab0973b154c5584ad7961a0b625a9c95f14ae2e5a6eaca5715e133a650a8ce890cf0e446e84ce98ece2f3a62dc6290baa316a638c00d137230524f4c2fd19652bb65468bfc929324c43118cf8998313146544cf9947233e466049478a860c7c58d89e11652251c4a48ae91a2627ac59084989a27344c4288aec93c329e45878b5f164212624f5c9eb10fe251459449eb96be37de5878ce697ab250c4a08d131361367e6cf8b8e9aa7037c5734b1793462cc26dbc81915e22be464f4c6f926228f43cc8a6298bf317c6054db3925e0a044e74c5f975629640068bb0951f0f1c1b48a8e976721f443d8d6c92db154c4b64d03956a340c64d4b7d92ae35d639b84c513892eb64048a8e9b4314146624ce39426338a4b6c2ab15652e2e39b8b8a96a31cdc4ab83e5098a2d445c14a2f97f209bc5fd4b439346089c5a18b6d145e26726ecc8e911de30f26f4c529125e256c1408c0f15860f546f48dd917e5270e64d89c29ad729746b549df8ba2256c52e89b49a27344c5764d5b8ba22f244f38c0a978b2d5c5e28bbd156a2b7c5848c9a977b344c5de4d6395d633f26abcd5712ea25cc6b14de78a123592579cad310662a92684c649173f23946654afd936e2bf45d78b0f1276347464e8b9f1a1224bc2948af312c22e140068bab14e2302a5cfcc5310fa21ec5bf4dc184e630ca684cafd1a122cc44d185c3175e2c3c64e897513ae234447d8dc11b62355c4db896712d225944b98d65118e24ec68e8b9f10d6379c5458d5b010e277c6a2896d1b41365e12f862a95fb2bf449d8dc11b2e208c4db8bad110236644b78b7f1931) (q (ReplayFast.packedGroup 6 0x24bc2948a5d0cfa302c55e883b002607cc55f8ad315ea300c6d48a131aba2a6470089851b09300e4d28ac116622c5c5db8a3b133a300c6dc8aae9a8324bc6a04df9826224bc2948c5e9777130c58b86cd115223844ba897313ae01245838bbb146237e24d2c93b134a21945a08b31166a2c5c36689bb063e32044d28865168222f45988b35162e1b343fa8b67152e34e45878b5f178212640c98c1b13162cc459a8865117a2c5c366897512e6287c5b58ae1028226f446f8ddc931726746f88dc713162cc46f882a1117a2c5c36689bb063e26f41df80db11be18ac2238a9b0b6a2a2c5c68b610ea6363a4c5caab11e20c6c55788a913060e445338a8b1316366a5b3cb31168226945b3885512ae25a44b28a570262372c5d88dd70b2220cc10283d50256279463d8d9f077e2534615898307222c1466786f113562fda63dc85512ae295c0988bb1001a2d3c09583d50b2225d44b98a7118f633b46778ca512a6112458f8dbb077e219c6154c7b90aa255c52b8131176220cc63d800d169e16444b18a3f12ea24544b98a7119da33bc652844909922c7c6438983189e0efc5274b679a6e2d9c5878d671c1638246ca4c819a0a30346d38e03161e352c5af8d37170a12640068591032632044dc8abf1892306c6e38cbb176e28ec4ce8c031bd6313c545852b1b1e2d8265dcd05117a25d44b98cbb1516357a65dc96912ca2c1465d898515560c6c20488a89bbb37743154d9f90aa255c52b8131176200345a7897512e628bc13a8b1f194a328c0c184491b3d36ee42a8a57176220cc63d8915149f367c517868714ed357e22388dd1abd2696294886510aa255c49789a50a52215452e8957125e19f4605801315a636a454c883b159e21945a088bd16622cd458b86cd12ea25a44b28973149e0c6c4eb8aab160e26f446e8a311882111c5498dba949f22a43158a8b149d26964d28865168214a442a8957162e2cc44ba896912ca25cc1408ac513d62b44557883b116a2b3c5828a93188228c44eb8b06934b34146fb8d0114ae2b34587800d16be2eac24c8c0f03262a2c4d24d019a0226da6fbc9b715fa37dc6298c99193a07546d64865917a21544ab8b170fea2aa44e88b091b4a2ca45878bd11836064c24c886516222a5c6f9892f0a5235ac0f98d3915e921966d28b0f1c1636c4704886510aa295c6d28b0f193a255c4db892f0a522c2c566800d17562d3c60789eb1b3a15bc6298d451bfa360a432cd951ac92dae58b87f51aa3287c6594d99952e379c5c28b109b8f25d44b98dc69743215454b8df312be24bc6d4867d174138264dd831f1c122c3c6cc8b5f0932064c60d8d5116c22dac4328da71a0a03bc6d1896712d212f460a8e09161e2ebc6cc8b650bca2b3c5b588651b4e341443e893b192e35944618da3166225a44b28ddf0552372458288df07222aba432c9bb063e38245878baf1b322d945af84990326306c6a88b611b4621f449d8c9716d63594598885512ce25a469b8a5710ca15c468284bd026203bc6e58c71195521967048b0f1a6e21f44db893b15fa325c5b58d651c122c3c5d78b131b22161c64c8a7110aa295c4ae89bb063e2d7c24c8193183635445b08da30d9a259c4b484bd170a00345a789b9194a2a2454c8a9b1151354643e893b192e2dac6b282531aa221945604d519c122c3c6cc887d1276325c5b58d65118e23846e44da3951621f449d8c9716d635947048b0f1b3225d44b988c71b9223744eb8b0696d72dac6d1856f1aa12dae5b5885512be28fc4b3896913961ed44978c0f0b3220ec009817715962b3c63e8c15151203bc3e7826b189e29944c18aad12aa304c0fb8d6a939735446d1ce09161e36645af84990326306c4dd831f1582272c6d14b6b90aa257c49d8e09161e2ebc4db8b5f0932064c60d8bd11626364405a887d13760c7c4b3896916d6326452e867d125e273c2cc8013159627945698bf11706379451d828d129a252c54c8b3b192a305409f8b61038e38144328ac09c0b1df40c484b296d738245878d9916ca2ebc5988b6b1c0a35e46e5899d1a0a0cec6ed4e059c122c3c5d78d9916ca2d7c24c819318362cc45b38df7118a34146ef8df11c0a26725b5ce09161e366442a895f16d624bc42a895f001a2eac2948c0e96d726246fb8de91a09368e5b088658b6a22f44324ddb9c122c3c6cc8b65175e2c4c6c882db0d9a220c6ed8409154637ac4548ac1120e368c5dd8b6a9aa323844dd831f1c122c3c5d78d9916ca2d7c24c819318362d840c48b131b2225d44b98d511abd21967048b0f1b322ebc5898d910d9a25d44b986411b9e357a4e5c56f1395380e49d8afd12362b6448a8e029b8704dc2234bf987aa2fe45f983bf072230aa701c06d0e76380a6d3c93b15fa246c56c891507de0754701cc9719c9379e49d8afd136e327468e8c191bce314a54bc93b15fa26dc64e8d1d18320cd46b24d6d84ea28bc4a68b8290ab215448d89151ada215449d891b15b2245426f8ce5192e21ec43e8369078e2a5a6b6cb47193a38247058c191ada3592606c93b15fa26dc64e8d1d183230326a5c93b15fa26dc64c8c55181b17546b2485590aa2d9458b86cd181a2a2c4ba89731a96380c42a8b65181a352c2b78b170d9a2a2c4dd831f13a225d44b988e1088e23045958b5f0932064c6a889d7160d380e56088bd1c06) (ReplayFast.packedGroup 6 0x2cc257dc98516b62c4a467c8cb119e0fca692c94511eb23d447c889896ef2ddc59e8d2511a2267467b8d3c967b21d44b88b07167a27744db4999977a344c138819d133122b645688a715f533c62e88cf0936b07444ad89b49a1328b40ac8d0893d322e44f44da994ba257c6d44bad937e2eb2441c88317a9337e4778cde99b327ec66c487990f2335a598cb771662324a4dbcb31095136764af8d9c9aab24b46aa4add847a2b7255ec95f157935064ad8d409bf325646fc4d0b92b6342a4b6ca5312d9356e1d18d5a98bf258462f4d6b92be35aa57ec961154937064f88dc09afb0cd46be4d3f92ae34fa56dc95f15b534e645c8d3894670dac519498992ba2622688c9a71a212ebe49d8c969417282c5fa4d8b9c1a362c59e4d719c1a12a45578b309a6b103460e8b4896ef2ddc43acc0d10e9215650f8bb49a9f255c5288d4e981b29c4606885512ae34d46b88baf161e2bf44db897512e624ec6a08d1d1076004c0bb8bab13ca2b4c63f8ac7090e220458881d51be6355c52e8da9156e35b458f8243189d303642a89571a6a35c45d78b0f181a379c54b8d991aae2c44006883305962b1c5a78c8513ca34cc3908d6c9a670fdc19e8d329a6b34d45548b5510aa25d44b4896512e6255c6d88b650cfa36cc2cc883b00262eac56789e515a631fc2438ad51bca2c7c6b682431a652d9669a8b6515522d546d8885512ae24ec7058e09136e2adc29489eb0b3205dc6998ac716a62c446f98b0f12de2dfc64c4db19a6a2d946d88d651c1638246ca488190aa255c52b81311761382e7058881161d2aa65548d3512ea340446e8c9317a5340669a8b651a022c4c6068b0f1b221b3457e8db11aca0a7c46384469a0324ec69a8b651c1226dc68089a5158234d45b28b131a0e37dc26188e1118a35ec2238b0f0d9a36426fbcdf7162134066808b0f12de22045bf8c98934b34d45b289a5127634d45b289b7162e2c4c6c8885512be34d45b2867d1a8a34d42048d071626364436685b5115135166a2856f139a36945b288550cfa24bc4af897512e6273c41d8013157e31fc58f8bb71aba37d46498bd29b4b004c5698de4962f25bc4408c991c122dfa4d2cb0f1a0235ec5888df79bee2152554cd071a6b24ec69a8aa9134a2b04470885516622c5c3668da5161e327460c8ba11b962e146fb883316d235944f288c7026e28bc13a899d0f8e111a5d0cda5161e215469a8a5d1552269456088e1162e1b345d089b71b4a2c3c68e8d35134a2b0468189bb063e2b0c1d88c031bbe2c5c4ba89731bea275c5834ddf9676306c0c98b9b118a377a5d0cb11118a2a5c1408ba11532179c2234ac394e22b0c57c8da5161e327460c88551a6a297455489a5158223844ab8b170d9a32946d98a991aca231c09b84469b4b26945608da517f234d4554885512ae2cc46e58dd713120f54095800d10662d3c4f28a711ad92fe669b88c51bbd28be1ea885514ba28bc5fc83bf129a0bfc39e8c2b1b262fda6b6c85512ea25cc6f28d6d163d37de4ab867d1bf134d669a8de7161e369469a8de7161e2aa44d28ac110aa255c5988b351bee26746f88acb16622aa46fb899d1be234d46f38b0f16be12640c98c1b134a2b0458b89bb063e26f41df896b1b0e2cea565caab11e22abc4c1839114ce33146eb8aca92d725ac4b284430b622cdc5174df7934a2b045548d351bce2c3c5af84990326306c6fb8987127621544ab89bb063e2bf44b3891b12d22b6448a8a8b026e1bd46728b61192e12f4077879d182a34dc09a8a5702622da45d8498796622cd458b8a25130e34d449d89a515822c5c4de8db9192e35944638d04930f2aac16d86cd12ea25cc4eb8b070e0a28b44c38bee9a6b2aa44d28ac111c221544ab8b31162e25a44b2892f0a520a0455b89eb155e166441d8bab161a34cc5678487009e34d455489a510aa255c55b852913d6166469983bf1756013c6118177158e2d4c243801315a62c346308b31155e0a0449d8ac111c22c5c3668227122a297c6f88de9182e00cc3438a9314ee07cc6a787a315322a6c6e988c50c55374e54889b71a0626ec18f8afd1a6e2e6c58781931a3a306c4458dd29a6b26745158c41152634d26e9cdd3167537de55489a5158221544ab89b718a632745878df70a522adc4f5859902ee34cc5638b53159537de4db893b193221ec62a8e091b2a3592565cd37118a377a682c9a51bbe2b02554c9a5158221544ab893b155234145658b0f16be12640c98df7134a2b0449d8aa91a0a2b2c5878b5f0932064c5388c1b15962c3c26188e1162e1b343c589bb063e2bf44b3891b12d22b6448a8da710aa255c6fc8d37118a371c2234da79b4e34dc5c2800d106626e44f28dc7088e22a45dd88c715362d8467284bd1796325c54a894d111e251a6fbcdf714ae04c45d8800d1756352c60d885512ae26ec18f892f0a52303c2b78dc717762d826a5ce031a952b2e261885512ae26dc6818b170d9a26ec18f896712d230346808d7b125e14a433e8c0b1bf216645cd8acb0326371c60d88a917762a6c5b0856f15112aa649d89a51582238442a895716622cd45548afd13a22c244db8da516522c3c5e88d1d1836223c0c984991c0221544ab8a571b4a2c3c0988bb1001a2eac538886510aa255c6d28b0f1c1636c47048df91b2a3592432cd411bcd38065888a971be6))))) (q (q (q (ReplayFast.packedGroup 6 0x237c315879f18b2224c5734d73981a30bc4d18bd5117230dc18f8b1b164212645af8b0f183a1024427850b0f3e129463b8d731c0e07540508d8c9ae7303463b89a317aa22e461b831f16362c8424c8b5f161e307470389af03aa280c5008cb513aa03544578d7299c328b46494a75981a24645778cbd16b1213e22388dd192530be0728c9298db30344a1894118d92c8e4f781d51aed362e4ee8d8a9a9b353443a49dd90ea27746a64c9390ea268c64989b7160d23ee60688fb11a22d7c6c58b2299b71f645d64c379346307469e48f999362ad462886571779221666a8ae6977f32746298de098af21ec7034b2396461262668c58517aa2c4a6b0cd6110e934d64eb89dd1c1937b66068b571a062702478c8f712022e04589490d996a303448688f11582289c6f687f504fe0f4c66b8d35191e0c7c47080c9163605f43728b2119a212644fb8a0716be315c58789749bdb243422a83a1144e37b45df89ff110a23e443e8c3691f3303436688f91582336c56088af0dca032266dc8e10c5630e44348a9919b630bc425884f14ea20240288975183e2c3c5a389391a9e2f02442cc0d13fe23c447c8ac119ae34d418f88e116362c8424c8b5f161e30dc4fd8885186230bc2528ce101921b946394ae39656326c4a18941156a2d62703cce71993250c4a08b58986b2cac4e1497599ce378261bcac111c228044398c3719aa142c4ba8c34986f2b0443988e1140227fc6398c79186e12944bac17d019132365138109020e26a43318cd7191a25d45608cc91c0e23144708ae3196a27fc1d08ae710e6217a703ce07153226a40848cd712ea332456089a317aa01bc63a8107144e231447084470dca33ca703c9751582381c43989a90212335c4ba8cc91582268c5ea8c75020e289c46288e119e730fc4fc8ae69c0f21d46068109081a268c5ea8b131c0e307469e831f16362c8424c8b5f191a24045c08cf3136e254c6488de91732287c4d4866310be22544628cb292a708f40ea885e9bd3265c533898303ba0e446e885a10d2a10bc5f58be904ea1a1c6288c9b165634fc6a78b6292eb21d46068109081a268c5ea8b13191a26a433188551732035445c89011702307469e831f16362c8424c8b5f1c0e26dc0378bb51a7232d45078a1d1112217c0ea8335192207744ba8a99063618ac46e8b0710322cac64d8d31156a09d46f48bbc92eb303443a810913462f545898c8d12022e044db885f03aa32440ee833510f6299c60e8d3d063e2c6c590849916be2c3c64e8e07128625044ba8c531a622ef46898b091656257c4d88af51a5e2bc41d1813b0b422d3c5698abd0b3e004c4a98be9174a149c6674975981a25044a1827517d2167c0038a3716320f945388b82991b04244d18bd5183a1c8c5bc8c8d120a25d445c89a90cc6041c513888910be223c4498cb515c627fc6a94c8d92ea22e408489a317aa30743918b791352198c6468a3310be1bbc45588df188528ce08489a317aa30743918b791466222c6224a339352198c63a88df14662b8a622c9a90cc604244d18bd5183a1c8c5bc8975117222ac63a88df188922ae5018cb2911704244d18bd5111630744ba872316f231d451382a305fa21e44558a31187d22ae63a8107141a22ac622485f981a04244d18c1d1a7a0c7c58d8b2109322d7c5878cd70e4627ec62e49758212268c5ea8c1d0e462de4589840d18ea2b0447389751732287c515885f0c5a2f341fd8ccd187d2f3608489a317aa32343928c75180a192461f4975981a04244d18e0712ea2f5460e8d3d063e2c6c590849916be265c3918b791582239c5878cd718ea2a0c5e68ab519362cac61d887300e227ec4564bcd8212268c5ea8c1d0e462de456088e719ae31d45418bcd121201c4456c8ad1467280c6224c3b90ea30ec60d810913462f5460e872316f22b0447389a919ae33245898b5b136e34f418f8c75020e289c4628ae7146628244fc8b3b1ade2c1c648881904862142484c10913462f5460e872316f22b0447389a919ae33240838a27118a2b9c4fb8de0932f298452f8c511656326a61dcc0d0212268c5ea8c1d0e462de456088e71352335c664897516262d6c7038a2712322bbc5ab8d0311762f244e08d1313ee21c44d88c3b1186265c5de497599e626a43318a1d15c533ce606810919ae268c60e8d3d063e2c6c64686e10f3a30c46798bcc9adf239c63a853f1889381e4d4866314362b8c08489a317aa2c4c703810913462f546b7888f18ea30fc589840d191a261455388e31462310a703cb5b0212268c5ea8c75187e286c45f89a900de198c46e83b5196624343154d6f9ade042466b8c1d179a286c45f89a90cc61c8c62e8895196535be60688750212268c60e8d3d063e2c6c590849916be2c3c50d88bf136e35bc606810913462f5463a8c3f1662307469e831f16362c8424c8b5f161e32741b48809143622fc5898c8d0e4a26a4331840d19ce312c2178e0712022efc5c0879d18a625d45cc8cb3145a098c4848bee9c0f303408489a317aa307469e831f16362c8424c8b5f161e339c63a8c3f191a1c8c5bc88e31462381c4478c429c0f286c4d4866315c535be6488e071add25d60ee8a6714c209d46fd4c93934625c45984cd7981a268c60e8d3d063e2c6c5ca89a69bc3250c4a08de093f7339c5e64bd590ea23446a6c9b71a9a) (ReplayFast.packedGroup 6 0x28b46494879981a10344d18bd516262e6450f88b9186e0c7c58d8b21093234e465b8af5161234c2471c40d13462f545898b99154e28ac6b9880904fe324c471885b17ad28365068bef0faa21e24a8c91313462f545898951169e0b143458af905b235cc2628349109e1cdc1f28b831a4e214c63289ab1476191c5f383bf0056035c5c089831989213e5868b89081a268c5ea8b131732287c48989571ae6131456088b9144e0d24444880913ee212c66b8c1d19262cc4516884f020209fc1e9866318ba322c43789ef17de283443c87d516b62de40a988e309562274458484f981a10344d18bd516262e6450f8ac1117235cc61b831f16362c8424c8d3910aa32dc5ad8d3116122bd4185884e92a3255c6b984c514e232a2427c7bb14fd2ac664989a312262b045ea8a27117235cc2628957185e313452f8af105b22b4c0098ab1109e2bec18d80d514ca2c344a88a3f1112202446e862b1aa6227466d8c24909f30345868d73069222244048ac113462f5461b831f162610345c08aa7009e237c255894f113a354c427862b151616d4598845918ce24840478bc316c2306c6904d5393ee212c66b8c1d0a161e7c62e886f15cd2ac64d18bd516262ac45608577122630bc52f8d73189a255c57882d9161a268c4a88bd515a628fc5328afb184a035466d4ab19702054c5984cdb985e24bc6b98809109631d46068913186e0c7c58d8b2109322d7c5878bbd1a3a303443a8d731012268c626895714be2bc45a7868b158222e461b831f16362c8424c8b5f161e32744db8cdb181a21d4404884b134630dc18f8b1b164212645af8b0f193a26dc0ea879d192234bc5588c5299b732d413f8c8f109e29c404e840918a63244558c3e5156125464d18bd51626255c6b984c5158222e45138349111220244fb884b19ae307420688b512a2336c2558a9b0c56142c3cf84a518ba31dc4378ae701be32d46a98983154d336e4d18bd51626013c4c18b809a4334845e249a18c92324a489cc2f181a35cc4048c37063e2c6c590849916be244c55a8c9b06d22caa489cc0d1ae620244258c37063e2c6c590849916be244c5ab8c1b06d22cac4e48c9b1342283c50e8a1318a22bd46948c75177926866968c9b181a35cc40489ef10de2b0445c8349186e0c7c58d8b210932268c5ea8b13081a29c404e853d18a22ef44ad892f1816356c2cc801315222e244f28b9d15ea0bf469c8663191626846708b9892272b0445c8c8d1ae60d24404884b12262b7c5e48b091436336c45b8bcf1332326c6288b0114e229ec4ad892f07ca294c1508cf1181534a615582a107ca256c49785d119e235024b6c95b125e356a670cce11809268643a8c37063e268c4db827501f6324459d81d504e626825cec2a1173a290c4b64cf199e216645218d289ae7303461b831f163635cc4458d631991222e60689a3081a2f54589888b154e2e0461b831f16362c8424c8b5f174a2b8c52b89cf188a1e7c6068875081a268c5ea8b1311162a9c4db8b8f192230dc18f8b1b164212645af88df161e31640508e06988b21d420689a317aa2c4c4458aa7136e2e3c64888df158222f46178409088d273e43a895912c6268c4db8bd5162610345088a2b14622e645838a33130224ac49e4ba5981a254c6cb8c37063e2c6c590849916be2c3c62b8cda971f30344d18bd51626222c5c0840112b230dc18f8b1b164212645af8b8f13462f54589888b17020cf4200895312b22e944978281195a00345d58a71139d2e3e5718a57171e312c2c8488b981a254c6cb8c37063e2c6c590849916be2c3c62b888b19b62b8a495ca4112552e966068d97186e0c7c58d8b2109322d7c5878c57193a306466b8d8d0cae1c4c5d6488b985e254c6cb89a311162cc443a8a5713462f5457d8ac1136e25c469f8b07117a0c6c46e89a317aa2c4c2068c4d17322894516833b174a3012445cc0d189616825d2cba50c5528ce4d18bd51626144c2568b80989b268c499c761166124ae2c8892b126624dc6264ba5991601ba4a9cc0d189616445c24c9f930226b464f4cf3876a324a6cbcc0d186e0c7c58d8b2109322d7c5878c9d18a6332266dcc0d186e0c7c58d8b2109322d7c5878c9d1832335c3898cda911b0cd47034d73981a30dc18f8b1b164212645af8b0f18ae35cc6c68c75981a30dc18f8b1b164212645af8b0f193a306466b84710a7a2eb26c6cc0d186e0c7c58d8b2109322d7c5878c9d18322504639c94310bf33944d84d73981a21d461b831f16362b044d18bd5164212645af89b7162610346178d731922217c6178a73158222e4513827f191e31cc6c688df0c56097c64989f914622f5c45885951811363656089a317aa22e4617827f191e040460e8b79063618ac46e8c9290bf217c64988df1b1a2b0445c8a2713f228c463a888f111a316462188b10f3e365a63acc0d186e0c7c58d8b2109322d7c5878e0690bf2a9c57d898307222ed442a8a0f14362e645718b3103ba1d846e885a11a7d354e56088b9144e223c4468c591412354c4554c7393462b0445c8bd5185e09fc6478101183a31cc5bc831b0c5623746494c7384fe323c1e98ac11172289c46f862b04be324c4fc8a311162224c62c4d8d981a268c5ea8b13158222e45138c37063e2c6c590849916be2c3c2068cb7196a280c4ff8e0701be050406a8afb154e)) (q (ReplayFast.packedGroup 6 0x324c5078a5b14be37645e288c91a592dc612181dd18512f7e5ef8b3a9b5f296c526895d15e1228e6728ca3013a228a53dcc9b156a3322651c8fb161e32746298cc89293141443c491191a2324c5138a1d1bb1228e47d8b0f1c0e339447d8b0f177e315c64e8c1911a2362c18f8b1b19261fd4464887d175a211c58488a311f62c3c6728bbf11f2296c47d8b0f18ae327460c887d175a211c58488d11b160c7c58d8b210932324c2a688ef11d61c4c2d68ae3122225245268afd001a2d3c6518a7b1b5e2bd450b8b7091472cbc50e879d1bb2228c65b4bed90c62fb26d7c1e91b5d252647d8b0f193a30645744b7185922fb25d9cb4f15f22eca672ca21183623ec58788d11b160c7c649822711da23a46728a9104ea03ec5818b3b17be2dc413982d112e933965388a6119ca252451c8bf0929329c44688d8b063e28845308ce512922c0c09689311836324c11388ed11d231bc67c8b3b1526112c5ef4bb38b3e2eca672ca6111a2362c18f8b1b1642126447d8b0f192633945728ab51a3a326c4648b0916562f1444d88f91bb2285457a8677097232ac41989e514e22e0a572cde1199225b429e8bbc978b23ec4688d8b063e2c6c5848b2b165e226c4688c93144e286c6ec4bb397d2292453380db18553396526895719ca0b645a8884c99cb36a46ba8cc911f62c3c64e8c19128234744a189b117663392689c75b150a2dc249bc45904862922526c76110323582510cb571a0628845dc89c113ee23446498a271bb2287452688ba9443288447c8b571a0627044fb893712322bbc68989b115be2c244688c931a5a23246ec8bc50ba22584552800d10662d3c57289e51a2a2e744248bc8978b14f45e24cd99192376247cccd111ee23cc28984ad113128865ab8adf1612326c628891915de340c68989b1138227dc4688c931a5a23246ec8a21179233ac5ab8d0315be2c2447c89c09247174451c892d12c22a940068833175627944918c0a926f23446498a0f14b637645138bb8949b2d5c65e891915de344c4d883690a7a2f244898bbc94df275c7064d9792a21fd445c8a1d0f3a32da579ca5501b62faa426c9431282213253ac943128228da656c40112b232b251dcd35166128f651e8a3b138d241e61b8d8b11a234245bb89d7162633dc7064847908e326c55a8de095d320244a1894115d12f5e20488a899c725443fa8ce2993f018464f489186d622425c0ca2b18b12ae65ab8ade9b1b30dc18f8b1b164212645af8b0f10122efc6628ae31b1a28cc6268989157236a2679cbe9132230024fdcc37063e2c6c590849916be2c3c43d89fa991b323450d8cf313a52f564d18bd51626090c0ee8b809913322439049a194be34fa576cc47157e2bb2473c9a31ae6109c2068bd51626294c57d8aa71456239c4d08bd71925338620689a317aa2c4c5298afb154e28ac6b988e7134214fc6218bd71925294e4d08a5319c235cc4d085c11562324a670cce11406294c6b985e711c226845518c93120e0564669879f1151294e6b985e711c223c44c189a1134626dc548851106760e6c00e8c9119262cc4516815919a617043cf8d59088e22a445988c5118e241c5f78a0f14a628fc53a8a710d2e331c6548bdb15e529d653a8cc51b2e306c5ed8a6e94a730dc18f8b1b1392294c1fb8b2e998f30dc18f8b1b16422e6c6b188bb177a297449789b49b1322f46c44a53986e0c7c58d8b2109322d7c5118a191656272464d8adf15ea31445ab8a5318352ac64728ab0998b30dc18f8b1b1ac63322537ca65186e0c7c59d8aff14de1b746458a3b198a331c0968a4d126e336401b8bf694a7294c18f8b3b15fe322c51d8037025a2fda645ca6f0dba333a558ca2d02b2334a5caccd7183a031c5ca4951968235ca43acc37063e2c6c52d8a5f165e27225cac06d18b930366068b94966730345994b03960621d26b1cc0d1ac52cbe6068b2e965b30345964cbd981a32f24f0cc0d13c12e2e6068b8a978b30345e24c4b981a312a6a3cc0d1a8d24fe606893e909b30344264c91992221d2590cc0d1641309e6068c26972730345c94977981a25da60fcc0d183d2c1e5838874946f303451b4b57981a2d5a5dccc0d177121e64c18cce91132b7c5848d2c9ae735cc444836910112f6e4d18bd517b62c4a444cc0d111221e461b831f1636295c6b98809164212645af8b2b14b2326c04e8c5090f3303443c800d169e2eac44489591ae6202461b831f16362c8424c8b5f14e233045958c9b156a14f46a08bbc90f3303443c88891ae6202461b831f16362c8424c8b5f161e327456689511ae614f44044951977a02746294879981a22246b98c37063e2c6c590849916be2e2c5958a711ae6202464d8ab51112212c6fc8c751779355651e80c31aa9222649d8c0d186e0c7c58d8b2111122cbc5cd8d6310f1348e4ab87371a4534a65298d2890f335cc404887912a235cc4898ab1177925461b489c890f335cc404809d11752ac66b98809109631d2489c92f13bd22264448913185e2ac443c89a317aa2c4c4a88889185e10344d18bd516262ac45cc8a1f144e35cc40489f710962b0466b8c1d10aa04041e9866318ba322c4f78a0d145a324a4a8cb5b009e254243cc40d13462f545898b99143e289c6b9880913ee212c5608cd7183a294452e887902020f4c33188e318ba322c57d89ef141a) (q (ReplayFast.packedGroup 6 0x331443a8bc9177a1314578863d15ad23ee646840d14a62e6461b831f163623ec45288c7118a22146b18cc510ea2ef449789b491f7129463b8c37063e2c6c590849916be2c3c4a888fb19ae25442858cd50f3e35cc4708c37063e2c6c59089fb13ee21c45738c75144e23245cd8b2f1ac6331458489c9177a2e9c4e148fb9012331448681d51c0d323661b831f16362c8424c8b5f161e327460c89fb19ae23041b48809175a323466248859ae6179c61788e1186e0c7c58d8b2109322d7c4a88cd715c627244048b2f13ee21c446284470a1622143cf4ce19ae6268c67081591a992e9e2628d7310122e9c04e88ba99c310346708b989a4b34946c549298a2624f2566ca75001a2b32446cc1b1771370e46388e11b85230e44688c2924f249c4948c0a91a3254c2e88df897cb2f944478be29bff00346e6485592a21fd459a899d10aa2aaa57dcb21093132264c28aae9493322452448f58fea231465b4b1391ea2c4a692cd25162533466688afa9b0b33446c24df199a237c26bcccd11af1372e6688dca955f33445574b5d96ba2c4a553caa7162530fe6688c3e91a733444694b3599a22cd25adcb5b162523f666888fc96f333445bc4917922e2c4a5cccb9916252676668899c995f12b44ac8cae9187287c4618cb697c314045f0868317c921de19d8c049b0313845158d8096ef34dc5878ce699ef2c4c67b8b7713ae38326b8ccd11ae12c4e5898cd199a221dc6ff88d111f62c3c649810916b2270453888eb1aae23dc5f7885912c2202457789db001a20cc5d589e519720f945c186f116e9270662b8ae31446230404889d306d22702577caef158e2d6466888771bfe23ec51287d9163230d2577cac716b2334443b8dff11f62c3c64e8c51138e2bbc64d4ac794e22b1c49f8859125a2fbc4b08cd110ee37fc4798ca3144a23a2563c859125a23ac6ab88f717de258441d8177158e2a945238a63047232b462748f38c7a302a49fc8eb1aae23dc5f7885912c229644ed800d124624fa47bcbef19a223dc479833d113121665ac885911f62ef442f8ab51012326c1b48b2a96b3334443b8dff16b223ac6ab8b97001a2eac6348bef12ba35d442f867d1b652d665ac8a2511d12e5e5f7895d14ae334447b88f313122e5c44cc3f7113131a616c8b4f001a2fbc4ae8a5713122e5c1fb8c6890bf250c42c894111f62c3c64e8c1910bd2d6642c88fb161e32746298bbd194633ac5f748eb90ee33446ff88d119260b6c4758b590f8e2a8a5acccd110ee14446ff4aef9632288c595485991f62c3c42c8c570a7a11c44e0491992322bbc65e8b58963327dc4688b191925216629e880897df23446c5831f16362fbc6b18de110b223446c5831f163633445f78b2f10ee37fc6ec8a2313922c845cd8a191602358c6648a251a5622ea6eccbef11a2362c18f8b1b165e2c246b18de113ee324c6ec88c91a5923a666888771bfe234464982db11d623a419d87c717b92fbe66888771bfe234464982db11d623a450f87c717dd211e3ce8974963323244f78dd8912b225465b4ce594c203ec5f4487790ee2164672487799ca280443b89c1163223446c5831f16362c8424c884716122bd44688c930a9a23bc475886117d9270647d8b0f193a30644688d8b063e2c6c59f4b1999ca21dc47d8b0f193a30644688d8b063e2c6c58c89c1149a228a4e0c9c1163223ec5878ce513e2381a451c859167f2eb46068d10912b225465949b1967e26c24e0c9c11146295467289f514d623545f48cf3180208bc3808c2904aa2a344c78bfc9633339442c8808938327044518a5519ca27d40038b1917ee29c45fa4bf799ca2fdc2cf8b4f000e27044688d8b063e23ec2a98b3318362cec4f98d47149a311c0038ce511a2362c18f8bf71382154c5998c1b167627cc6a38a0119260424460835913a5311e6a78ae2949b339450088d111f6324c0848a99149a2b8c46089d297ef33944fa88a3000e2c644e08a55085e29ac55f803717ed2afe55f8c4715da2a341f08bfe938323ec58789c1177e33944f6897491ab29ac4518a55180223543218d609383216467248a399ca228c4f888d11146339447d8b0f1b160c7c4e08b3b13e625d24e0cce518362d5c6818859138127c643b88fb161e327460c88d11b160c7c43e89ef13e22eb459d884718362ae458448a399ca228c42c8808914703ec67288fb161e328c4f68e0699cb3394451880913ee23e467f82a111a22ecc4888b4f16e22c0c16c8b890b42228c672880913ee23e467f830b10c604ec5268bc51442306c6c5831f1926089c47688e914fe2acc3938329132209543218a43189e2bfc6b0898f131a2bb46508d1316752ece48882d9171216844518ce5101227dc47c8cff0616218c09d8a4d178a288460d88d11b160c7c649822711da23a45d98ce5114620244fb88f9054233fa5d9cbb3152229fc0dc864301b63584627897f199e2f7c65049119146218c672880913ee23e467f813b149a2f145388ca699ff23446c5831f16362c8424c88fb161e324c67f88d11b160c7c58d8b21192624445978b9b16122c046968a1719b133fe45d8c5119fe2e6c64d88c9161237645098af491f3218c5e288a311f225746d78b4f001a2a92431c8a31012218c47d836916552f7e549805d17bd218e67288a31012326c04e8c50978b228c40489f711a2) (ReplayFast.packedGroup 6 0x18f45ab895b16020aac46c8b3316ae24645dc8cfb1b8a35cc4c98c3711722c044fb884b144e035404680df11122b7c4f7886f161230e465b8d311a562f245e788d711fa240c61e8cdf187d23f646b88d311f923660ed892f161a16645388c0a9b8b35cc5ab8adf16122ee445c8cb1160232f448c8d291a61236e4c98c3711b623646e24c4d9ae62d5c48c8bb9189a27a45808b85135e2222626cbb916662d5c4c98ac116462b7c5848d2c970b287450d88bb1a562f225dccbb9197a2ccc48c8b5719d62f245c2800d175629c46a04b85970a1f6445d4cbd966632f429e8bbc96672024599491d933a26da646cc8d084e12ca657c87f19cd29be4c98a6f1a1e2cf24a2c9451b152d0e4f98b42985330a459a4b87914a08345c34c2999122aaa494c00d125204c46578c28914f23c407284c311ca229c22348cf99ae233a6f7c99311ba16546f74a6594ce07745f44cc5901229ec5af8b2a90eb02746294b9994f233d45d18713168d2f0e497863d05022f0a529c2db132523c63668992985f1e2c4c948a5844e264a66bc3811325323605a89929ae71fd44c94c378212264a4a6c5c313252fee13a8b83129a2fea4c9c993186e0c7c58d8d73081a323466b88a51166231c4608c2f11e2294c4c18b9910ea33146468cd7118210346178a53173221d44788a671306299446388b3132624746268d171b9a00345b4892b169e26846134cc59ac633144428bbd125e074456d8dbd0b42128c6e84d17989a345c5a7800d131124764c18c37063e2c6c590849916be35cc5718b2b19362ad45de892f1b9a00342c88bab1ba2128c48e4c2f99ae23046468c2f186e0c7c58d8b2109322d7c2068cd1154e2d345078875173228ac6638a5914ae2b8c59588091936239c628872510ed331e6468cd71182231c4528c37063e2c6c6b18cc5110a378404e8cc6969b335c46088c7114a323461b831f16362d345ad89a319ae230446388b3132630dc18f8b1b164212645af8951127a00346418cd513262d6c49e8cd7001a2d3c53a88c7116630dc18f8b1b164212645af8b0f193a27ec4048cc1013a34ba66acae31656326c2008ab5177a18f466a8b30969b358c6628885177a24bc4da4cd582a620443d14c1d993629ec55a891d1779335e64689931ae6268c2f38c2f11c230dc18f8b1b164212645af8951136e335c60e84470a161e7c66a8b4d16f235cc4d188e1185e179c2238b4d191a264c61b831f16362c8424c8b5f136e10344788a5313062e64448809d172a20246488ae3198a0e446e8859117b62622448cc8d081a294c5cc89a3169a21d447889831202264c61b831f16362c8424c8b5f136e22442068a53173235cc4708c2f0bce111c47d8a5b19ae25442858cd50f3e264c61b831f16362c8424c8b5f13f6323c6268ae31656202464d8c7515ce2ad462888c9177a248c4e14c8f881a294c5cc8d7311c230bc2f3844711f6296c4a888f11306323c1268cd70a163354252899313f630745ec840d14a62e646b989a311c230bc2f3844712a2335c2858cd50f3e32344fd8c1d18b636342138ae7140a334c6a64bd997b2317446488730fb627545038c78912332441c88de91ba231342c889c91b9a2cba5bccb5b16f228a44488ae7101237b45718cc51836257452b89631676273c49e8c590c5a334c5838981135a24aa5a6ccd7186e0c7c58d8b2109322d7c5878c9d183227ec1b483c717592e56647824d0a1627ec6b98cd7183a1e945ca806d16992e565ca8be118612f66533850117c22f645488a931ad12b9e6b988e113ee21c45734c8d9ae6268c2f38c2f11c230dc18f8b1b164212645af89b712a230742068a83144e2314223850b0f3e12946478c8d18ee22144868d731346238461785e7118a111c3cf8ab11a9924365cc8c4d121a31dc66b895119aa23145138d7311c227ec60e8d1f1ae6238443984e118f2282462c4d1f9862225450189ff1a3d243655388fd130a24345ea8c37063e2c6c590849916be2c3c04e884697ab23ec6f48c909a3f347c62c49939ae6268c2f38c2f11c226dc4fd8cd7183a10344c98c9117aa2e645298cd1154e310c4628a1f088e1e7c2528c8f170231dc27088951861310e20689a3136e264c6488bd51732294c6688aa7145628a45ed8d7311c2254466b8cc5101227dc4738c4316f6142c3cf8c8d1a3e027444288c7198d2dee61b831f134626dc4c98c9117b62ee460d840d17aa2e645298cd1154e35cc4708a2b198a20244738c4306d62cec58d8b2f161213844e18b5b16f6358c5148c2f1ab2370c4428bbd0c7a07446aa49939ae6179c61788e1186e0c7c58d840d1326294c5cc8a3311f635642238dc31152229445988c5009222145dc8d63198a313460d8bbd1a2e2d8449781d10ade36f24c9cd73081a2d6c6688993132a2a9c514853f19c228cc56b8c2f1ae6238461b831f16362c8424c8b5f161e327460c89fb19ae23046ac879f00de31644d48a0313a60da45d64ad7910a31344ab8ce11ae614fc51489a30bce238461b831f16362c844a889b719ae2b5c285879f094a323c66a889118b231dc1268a03141228c45838d0313f6335c60e89af15ba3172681c981173635cc4708c37063e340c56f8bc9161229ec6f08db710e201845738b3b118a223256bcd730bce30bc4708c37063e2c6c5908951088e370c4628b9b1ac6)))) (q (q (ReplayFast.packedGroup 6 0x2d3c6578ba30a7a2022657cbbd195e29d44048369168e375467b88871b152e8e5898dcd14ea0032589c3f7067a2c4a552c5911306322c59c8df51b152ebe43f8baf185e2a945d18caf12b223344658b2517c630ac52d8369168e37340068591169e375453a4ba397462ba2552cc2f177a14f45d14dd5965a37525d1c471174530be61788cd11962a946f08c2f118637846178caf161e2d7c24c8b2116d230ac57e48c3918632bc5878b5f09322c8454585e70c82220c4cd8cf7125e342c6c5883b110e202462548c3926e2b0445e8d8b11ba3612552cb2517c62a94441800d1186202453a4be397c633da617cd8b185e25845398ac118122c945a28cf71b7e00345d5892f050214a46074de192c229cc6f088c3185e2da46158c2f13c22bf459285e711c2362c0ac88a7119d378656088bd1bc234f44498a5b1af230245928dbf001a20cc5d58b1d1b1634d46fa8dfb125e0a046858b4b0b6a19046e74dfb94d616c46fd4c09926e102460488dd1b15302645e8d8491272b0445e893719ee362c46e8b45081236125a2cd3d166a383456088bd126e27e444388dd1bea36246148aab1576360412f8b45112630241778cbe9bc3220c67b8d8b110e37825f1c40917c5220e4688aa5001a2d3c4418aa510662c740068bab1856296c56088bd126e2c844978d8b147623746fa8b3914d637ec2d88b2508122f1c2da899b0ade342a441c49916be2c3c53c88831a2a0da45954aa59856296c4b08aa49857144c2568b1296d333dc6848d8a97c714445f14afd94b624dc57e883316d22c7461585911306322c44b8d8a985730ac6c58a3b121e343422c8a11167216c44f148979a1a2ce2617cb6f185a30bc52d8897126e28dc6c548979ae2299c44b8c2f1ae2299c7068c2914b630b45b785e712c224dc5eb890b13ae2a942c888331ba22c7460d4897964a0e4444b8afc98372a4c47acdfb15222f8a617ccf71a12362a616cd3d1af2241a461cb73084e34f44618d7914de33da461c42716e6230c52d8b7316de2584552800d0b222eac6168937146e362a616cd711ba229c461648c394de33da51bca31121d30b64978c2c91a3326c55a8a7b101214f404e8bbd11a2314249bc0e51b1529965a7859f15f22994615893714752e7e1748b9e937f202402889bf146d339e64e8c531b6a1e7467348f19a6e34e45e04dc391e2370a6b9cd7311852f966178be4932723d44c948959ae622525ebc8f117ad36264788d889a7335cc69c4abb9576264a591cb23132521a64348992973f2e7c4c94d0d9a1a264a443c8871325342668489929a1f343c4c94df59bea264a487c90f132527a66b989e89b8337044c94dab9b56264a69dcd731a75373e4788dce9aef35dc4c94d7d9afa264a6dacd731b69332e6658992986730cc4c94b4b9696306a59dcb3b18352ed66b98bb496c32d8460d4c419882264a61ccc39132526ce47889b296e7335c5b949d3986e274a65bcd73196d32d66b98cb4980b294c6024cb39ae632ca5b6c8a516d92f8e6178be2915723c40644d8591e2111a454c8f111513606478862a978f23c41cb494d929a2f1a662ccc511ba362a662ccc51b02362a662c9931ae62b0469c880914f622f45a38cc5165629e424c8bc11a7a25146b88b211b0a2b0445e88b512e9361655d8c411b0a33dc4558b390486036c0a085b1088623c4064862b15162a645248bf2916b35cc4c98ac11126223c65a8cb701be36aa42bc8f1132635cc59e8857168e260c6928153158222f445a8a9912f22f3c54c8b3d116a226a5e7cbcf101229e424c8a7b1ae22c845958a311a72111c3158c4117822a2c0a085b50ace354465a8cb3133633dc2698a1d164a2efc386824304ea31aa44dc8f11ae6264c56088b9144e27e4315814104be32cc61c8a0310ba332a5e7cb3d10ae2a644c18d25179e331467e88f11326260c6b88a31158222f44fb88b50c56332c12f885d16892f3e5af8b2b10ae362a441ccaf1105230647888bd063618aa42bc983186e23c442b8ac1076a230445a8d81179e102447888b5076a23042234bcf964a2f3c4c98d25113622d450789fd144621a467b8243078e202468889bf00a22a8451b887b1bfe2dda5e7cbcf03f218aa6c0cc3711e223041da8a1b179e2b040fc862a953f264c54f88551b02322248ec99319222c0c684891c98430f9439b8c2090af264c46e8ac1117a27dc1da885b1996215c5018a0511b52ee64788446929f22945018a0116d9306e60d8d73129e2a045dc891916ae2e146588d73197a24bc4a78a81177224645ab8b851a5a22ec4ef8bc9117e32ca658c8c51961253e5dc894f123e2ee4599891916ae2e1462689f7158221c444e8d1b9326289c4628d1a929f2ee448c8b57170a31344a78b33197a24645ab8a71160218f44ad8c0b00262b4c56d89191a5232f256dc8bb15b61f645e44adb94a22b6a696c79d1a5a2b7c5844b8594262e145804c4d997a2d5c48c863d189a33ec648892515d62f0c46c4aeb85022baa5e1cbb9123f35cc69c4925997a2ccc48c8b57189a33ec6488811098a249448f8bc90fb222ec4ad892f17861664009817713ca2e4c520898112aa29145254aeb92b629cc0ed892f161a16645758c1c99f7236465e8919177235cc67d881113ad33ee69c863d12b6076c4978b0d0b3229c46054c29985226da46cccbd1232) (q (ReplayFast.packedGroup 6 0x32744d0809d06d22cac4cb893711c22dcc2f38d3d1c1a2dbc51d8b3d0ec237d46f78a37142235c46448c29177229c445988c51bd232a45978757164a168416c8b4f16362ce45eb859f0a0a2a6c4858cc318022a443938c8d150e319a600cc0107522c9c55f82b117ca28f267bc9a119ee34246c54d89993a314c664487d90fa25d24d0cd8b13422c3c6c489a1161e2b046c5893711ba289c53c8d3d166a27e44c288c1155527e653d89a1161e362c5138a791582202462b8c9d183222f446e8a3b13f235c45148869175a0f1c595876112f5362667b8d89110e29e24d0cbaf1a6e362c51d8ac111ba24dc4d08cf71a4a1d8442b8cc51bea2d7c24c8b21167222f44788d85113629542048c09164a322c2178dfa934322f450f8cb302823602692cd8b1bea2d7c24c8b2116722ebc69b8ac114d634945d78d37126e362c46e8a3b15f2268447f8a351136302247fcd8b14762be44d08df516be12645908b39175e34dc49b88dd11fe226c6044d25800e33146928af313d1349669289831b4127a64f48bc0998b2b0445e89371b16237451a8d851a4a10241218b2498132b046628c0891ff29ac46e8ac11182261447f89830a0a2aac6e88b49085e339444d8b9894eb237c6c04a2794f62c245d78d8b06d22cac5138a75152628ec3b089a114be362c50d8a65199e2a445b64a1b98122b0253acb2f11ba24dc44d4a2794f628ec6c5836916561d844d08a5f1582289c6fa8b391812333e2d88a64944f2c2451d8d8b164212645d78b2f144e29ec5af8a3b1306299c51a8ccf1986168453a8a990ec22cac4628a1b06d2274c4df4a7596be329c53a4a27944e24dc46e8def146235c45b9889a944f2c24590849916be2ebc5978a27161e327460c880918ae2cfc1e38ae312f7268462585a0944f29ec5878c9d1832289c4fc8a990ec22cac46288dd14360da44e988691012315c5d64ca794f620241b48b2b0d2e29c46534a359b16077459288c511ba24dc2048d8496db2ce44f98175146a2db2654cca512f632a25a3cc19168e0c7c58d884c90e72bec64e4b47983232745a38b0f175e34da5a3cb4716360c7c4398b4716360c7c4e288a1113e2ee2439c87313f2362a439c9c510e6346a5dcc9370bce2ee25a3c84d1831271660c89c5168e1e7462a888f1582326c60c887f1a7a383464e8b0f150624044a2885513060e440ee8dd1025a16fc5388bfa95072cd45418c2915560efc0278d3b11e219dc55d8c6d0692301a55dc00711be2aec6208cf7142237c413a89e2938b0c7c58d8c9d161e2d7c5908498909b2c8424c8b5f161e32724f1c0db13c52d1e5608ce3117230646da8cb718aa286c64e8b0f168e2f044ab81f31a56213416c8a711389326e43f8c9b115e0c7c7068b2503aa30cc0ea8d771402264a619cac1117230ca457cc19193a2c3c5af849916362c82619ccb7196a280c50080d51852028461988af1881326e60c8c9b1a6e2d7c24c8b2116362ebc18f4c9b961e327257dcafb161d2c265848a7a95f72bec5af4a7b94f6202464d8ab51bf214f45de4df994f6202464d8df9013a31426fcca7b0ba237e453d880919362f2404e8c5097932f2452d8b1b063e326c55a8cfd177a362c53d8b1b063e239448385e71bea24dc59c80fb125e2ee44598d5a99fb29ec29e88089793296c58d831f14f620245e4853d14f633f464d8ab5177a25b413a889297932b04604831e94b7296c53d880919362f2404e8c509793326c55a8a7b12262ef453d853d1011296e52d8bc91b96272453d8369101127264e48b2f14f6202464d89e714f6202442d89c9152224ec4e189ef164212646948b23164a0c7c48e8b3b0c022db451a8b029a5329ec5608d291a722bd24f3c09d18a1247607d891c9b97326c55a8dcb17792f2653d880919362ad45e48a7b1012326c04e896d18a12f2629e8bbc94b7296c5608b2109322f245cd89e71392279453d88091822326c55a8d290a7a2ef24f2cd3915e9279e53d836910112f2653d880906d22f22608ca7b1012326c04e8c5094b724ec4e18a5b14f620244f78c9b156a304452d8c9b156a29ec404809d0a7a31445388bbd04ea0e8c49789e69823372c5de83a3125e02746288a7107ca304400989e517062a440d08dcd0c022cec483831e9b9b109c6e68b3b16862db451a8d4c9b9b0c7c67b8d091b15372e53d853d1011296e64d8ab514f620241408c2d8a7a2ef2604cc0916492ebe5d78c2d14b636246c54c2d975e34f46168ac118122c946e58dcd10662c745d78d3d185a2b046048b251b96243c1b488d113622cac5af84991642362c69a8df51b1237ec59c49b1801a29d45a78591175e25646ea8d891b1530b65d7890f0bce38342138c2d16de26c4480894514de33dc47a8dcc93632ebc49b8e0d185228dc6c548f594ce24dc2c88833199e2c745498391164a2f5c48588f513ad250e4a189411361243e6c5890f193a3064617893711ba2ba446382a91b09362646e8e0d126e33dc4838ac1117a30246c48b45136630a2487cd8b175e2c3c5af8499164234f469a8df51672243c56088bd18122c946e58dcd10662a9458e8d711bf633dc5a289b3855226ca487cbaf126e2dbc616890f146e37345088d710b2214146674baf975e296452b8cf514b633dc4438d8a99eb29e467a876b168d2ebe4ac8baf162630bc6e6800d0b22) (ReplayFast.packedGroup 6 0x2d3e5a78ad312721a2c009892692af2b0469c8957165612645af8af5161e07cc4ba8d89175219f45a78ad312721a2c0098926993b32746cb88df1a2a257c4ac8d4f16122674426880910e227dc262863d1682244c04e89c71646254c4f58599161a22726cbc959165612645608d9710ea24bc5848d3915ea29444da4875965612645608959161234e457a88091a5621d26cbcb2b09322d7c53d4d1592b22c24426880910e227dc4ab84c51a2a13144ac8d4f1612202459584991a72365c57a8a5d0e6e2df42a982d9169e2e24631868b06920a846918a0b14fe26444be8a9c9a2b345416c8b0d06922272470c8e10bce361244ec8c511c2346c2f3889d11562a6c19c4d1590122df46164d4f9a9e302c68a4d4f9612297c40488731a9e0d245a7868b05b22c345c484c512ae21c44fb8b2b09322a0439b83e51a822bd45098d3919652a064048873185932ce4628d1b1966227454081da9a830a8453f87271415353e4048b7d1859237e595849916be29ea672cd2b19cf2b0429e8ce7177932764ac8b2b193a2b7c5cd8ce511be353c54c8d409a9f329466448df99ca2cac4ac8c9d15be2e6c6648499158224bc46f899d16be2c3c6a78b2d107616845018db49a9f2cac24c8ac11a9e34e457a48df99ca24bc5608b2b12b2327456f8b9b1992126446f8b2b15be2e6c6648ce3161e24cc69b8ac099c7332467187611661338e6648ce313d236246d48c4b0b41338e6648ac1165612646718d4f15e9237e5af8b0f11be2a6468c89e91b12297433e8a750b6a2cc45b087571ad529d64978ac1117229d448b8bb5142622a457a8a8b14f9237e595849916be2c3c4ac8adf1736237c68c4ca5965612645af8b0f12be32946c48a5d0cfa36a45a78ad312721a2c0098926994b231450e89e9196d29c64af8a711949249e4938935183d280e4f48d9d1b1136d6595849919c62bd40f98ba91b6a362246fc9e91b1236a462585a09a332b0445c8d19122e237c65b8a031c0e22d46204ce5992e32744368c729a33035465a486d8a7a2506238884a98e7325c4a08c7295d3325c438886d15d134de69b8d4f9a9e312c2d04c0b83a2257c4978ad300260e8c6054c9d993a039468c8bc719c934664ce8d4c99cb339464e8d19129133964ce8d4c9b2f25645848d970a7a2ef243ac9591612365c29e8bbc9a332a6468c85a106922d3c2cf84c514be202443a83e51a4633944cb89f305a22c8428e8b8714ce2a6468c8b4f0b3e33944cb880905a227cc28e8b8705b2318c52f897114d22fac5f486331a9a32246958b6294cf299c6a64c9d993a230456089591a822c2264ec8091656126464e880912b22c6c597895907ca0d244048b2b09322d7c5848a7b098a2df46918af90a7a2ef457d8c27101227bc4378b7d15f22d3c2cf85a112ae2984534898110322fa46db8c9f152209d45428997170e370445c89b7155e30a443c8a93129d37066e08c90984f309c0478b610c8216d44544b2f901221cc29e8bbd013a314a58dcac116362cbc5be85a1169e167c5968ce5132e343429e8bbd1ac62d4457d4c9d96be29ec64e8b7d0b4230845608dd51a1a2e7c4cb8a1114622d726a0c8e10bce23146c24bc7925e2f1c52f89b4978f2cac24c8b5f14f523064608bc71a2a2b4c00981d11a8123066ea880911ba37bc4608a31122d2f1e595849916be29ea610c4c5193a2df449c834918422564584899d11723754598808f16c2237432085b5178d3276595849916be2c3c64e8809185b02746298c2c9b2f2cac24c8b5f161e32746298d971a392d464048b2316a209d45814b2f965612645af8a7a96372024439809d18a614f45de4949965612645af8a7a94cf2abc4bb8a6712fa2faa6e0c1d51b8121d643988750a7a2ef25aec94916b925664ac8c9706d20f1c4254873963621ca426cb1b10992bee58d8afb1a392c8658d8b2109322d7c587893b1a3a14f45de4d639636358a584cb1b165e2c224d3c9a719b9265e4cb8b3a96572c6c5904a7b965629ea5b0c99716c1212e4d3884b17592bd657a8b089863269c4258c3095ef2bdc5844cc9963629ec590849916be2caa4acca7b1636256464b8b2109322d7c5958a5716362c8424c8b5f161e33224a9c9b7192133264d3884b193a33244a98acd18a629b44a14d8996362c8424c8d8916be2c3a4acc95906d22022672ca6b19c9256653d8b1b12b22d1c54c8b2109322d7c5958a5715e22d3c494899d01ca35325a3cb4706d220226eac99d1a992d1e53d8b1b164212645a38ceb16be2caa5a3ca7b163620245908499168e2c6c53d8809164212645608b5f1656375445e89f7133a353446e8d8104be0c6c48b8a29146230e442e8cca9bab04c452b89591baa2ec25a3cdc3177a2d7c5878b2b193a2e2c04e8c529bab25640068591169e3752425cb1b1095269e4d38b1b9636265e4cb831e92eb27a46da4c29976a32cc614814114e921ee19a8e0694db195c2d68bac90f329b443c49e98f3a381a69bc9e91a6d2b7e56f8b089097212c59084989097212c5af8b0e9097212c43d8974992f2d1c64b49a7981a269a6b5c0851ad5265e4cb89a11b162ebc4728d37126e179c4628d84932f265c5878a791c1a275c53d8997161e327460c880918ae21f45d68b73132e202467b8a5f0ec234fc62585a096e70f1c595499794f62c2467b8baf161e))) (q (ReplayFast.packedGroup 4 0x27744698d4d153e30c2629cc53199225646848ac09993314c6648b0910e62b7c4978959145a325c59584990e0a343c46e88bd1b0236142da8b61010a37bc17a884b180a03dc50c8d8915ee19f462f4adf90e631cc64b8ade90e7202404e880910e614f45de4adf88e214f44254c5398a62b7c5cd8ceb16112e6e595849916be29ea56fccc916562b7c5cd8ac11b8631cc52b8acc9b8725643e38dc299d720244398ceb171630b2629cc5319922cac56f8b9b13022c1c64b8a5712ba2504639892f1b3a25046398a5712ba275c3ab809d1b1219f45a78ba89b3b212c07b8d890cfa2d3c6ce8ca912ed28fe238853d109525de4bb883a93032cac56f8b9b1302325c4a08c73125e28fc6c4809d01ee212a51fca5712ba28fc33e8ac9169e36724a0cc970a7a2502629cb2b09322d7c584887314f6202404e853d177b33ac5de8b8b18a5256664b895906d20f1c425495992b232746648d7d11c22cac56f8b9b15323292470cc97193a21b46394a99953223144704a1d943a27a465b4d7d9656256464e8adf1736332424c8ac1117234e46be8b2b15be2e6c52f8957158222e4595849916be2c3c43d8cb51c0e1d7443588271299255e4ab8c729afb2d7c5878af514a2255c639887b196e32d470380df01aa21ac6be8917120a36aa569cba90cfa) (q (ReplayFast.packedGroup 3 0x314c51f8b2b09322d7c53d4a3f947e21c44368b2b09322d7c587895f1582231450e8d8914ba19f45a78a9914e121c651f8809158221c44fb8d1a90db325c4368a3f15822ba440489f71a3521b64368c729a372b0468d89a7187d28fe51f88b91a73257c59584991a722bd45af8a5103e62c3c4ba8ad31b1128fe51f88b8957b074459584991a722bd4528813b07462af251fc1d1098a18f44978b2b093234e457a8a51157922e664b88b9147e31ca45cc9591172287c695889513b934ae4048b2b093234e45af8af51a562c3c6734ce590122cac24c8d3916be2bd45878ce49ae7256459584991ae62d7c58749dd92b2) (ReplayFast.packedGroup 2 0x127624bc64b8b2b078e212a595c369125f24bc5958d73147e25646298d391a122b02497cd73165628fc6298959125e2af46848ac09ae7314c6b98a3f12b234246724d739ae631ca672cb2b18a633945604b2b965612645af8a7a947f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002100040080058000000100020440000002040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002100040080058000000100020440000002040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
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
  exact peel_all [9,34,58,66,73,102,106,113,128,159,160,162,175,186,200,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b36,b51,b53,b56,b64,b79,b80,b81,b87,b93,b100,b102,b117,b120,b121]) rfl
