import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 59930430972003)) (leaf 100615985488007)) (.fork (.fork (leaf 96210421899303) (leaf 4366867)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4555263) (leaf 124807791796355)) (leaf 120407194820635)) (.fork (leaf 4235779) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 72019286777859)) (leaf 48857825)) (.fork (.fork (leaf 444985893593) (leaf 1129071441495734758279226654792)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4456857) (leaf 16084304263614980227)) (leaf 55056939)) (.fork (leaf 96218744217647) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 50583561) (leaf 475188568873)) (leaf 24740152582149)) (.fork (.fork (leaf 54663675) (leaf 4309347)) (leaf 54335955))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 66524279136309)) (leaf 4473241)) (.fork (leaf 4588027) (leaf 49076049)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 85214097530899)) (leaf 52822711)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 140204577906811)) (leaf 4235779))) (.fork (.fork (.fork (leaf 450892194535) (leaf 56875785)) (leaf 402299445987)) (.fork (leaf 140204713140347) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(incC false 11 23 1 (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 20 7 (by decide)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC false 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC false 12 24 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4972590)) (leaf 80814775779332)) (.fork (.fork (leaf 57465681) (leaf 140202699514015)) (leaf 866625127531766708720460480542))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 136904835670185)) (leaf 454248047345)) (.fork (leaf 53332555767837) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 1025081454921766890906921844766)) (leaf 4210987)) (.fork (.fork (leaf 106113677861009) (leaf 657)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 891386950410702958152473182248)) (leaf 123709890928845)) (.fork (leaf 583) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 123708011454623)) (leaf 4407759)) (.fork (.fork (leaf 105014032031895) (leaf 135805726941411)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 50419701) (leaf 72019286745091)) (leaf 101717107974313)) (.fork (leaf 4227417) (leaf 409816556279)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 140203773255855)) (leaf 69827243532351)) (.fork (leaf 112713566101581) (leaf 4440451))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4505991)) (leaf 5218380)) (.fork (leaf 4432411) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(incC false 17 34 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 70926889607277)) (leaf 57449295)) (.fork (.fork (leaf 53332690051161) (leaf 4211031)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 52642485)) (leaf 58384685)) (.fork (leaf 53823291506) (leaf 51714195)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 100615985504407)) (leaf 4587977)) (.fork (.fork (leaf 132506789404841) (leaf 127005338427527)) (leaf 50735906884))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 1242968575382764907675556167798)) (leaf 411158897403)) (.fork (leaf 655) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 53689057392)) (leaf 141304358772929)) (.fork (.fork (leaf 51407077454) (leaf 58384705)) (leaf 50944053))) (.fork (.fork (.fork (leaf 4227393) (leaf 4243741)) (leaf 58383297)) (.fork (leaf 631) (leaf 390084141765)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 43891023967)) (leaf 87420906365063)) (.fork (leaf 411561599739) (leaf 4424141))) (.fork (.fork (.fork (leaf 4292987) (leaf 72018481422339)) (leaf 414514750211)) (.fork (leaf 4325725) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC false 26 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(incC false 18 36 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC false 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(incC false 18 36 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC false 20 40 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 26941189365801)) (leaf 138004481663099)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 99509896421429)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 846815668756377456688769843222)) (leaf 122608365592731)) (.fork (leaf 4325697) (leaf 51140685)))) (.fork (.fork (.fork (.fork (leaf 415991325449) (leaf 2698708711537573147103288501221146424141955106)) (leaf 124808194449539)) (.fork (.fork (leaf 464852542219) (leaf 112705378295877)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4571523) (leaf 400688636641)) (leaf 56138415)) (.fork (leaf 935920755438411884356153589818) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (.fork (.fork (leaf 49616787) (leaf 906244044492249402425136169006)) (leaf 54494462076)) (.fork (.fork (leaf 4473321) (leaf 4489631)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 395990442709) (leaf 767577834835439091427274276902)) (leaf 4596271)) (.fork (leaf 105015642808479) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4473337)) (leaf 48699171)) (.fork (leaf 56187573) (leaf 58384695))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 141304358904033)) (leaf 136903762026697)) (.fork (leaf 141302345244833) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC false 23 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC false 21 43 8 (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC false 11 23 4 (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 8 17 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC false 10 2 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1247918824308831417896466317432)) (leaf 437603017411)) (.fork (.fork (leaf 53017886822) (leaf 4260135)) (leaf 54680061))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 55237185)) (leaf 4588001)) (.fork (leaf 4211071) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 1158785629216065251710269030484)) (leaf 4407731)) (.fork (.fork (leaf 4334095) (leaf 1105924)) (leaf 1049843277800734667185996234792))) (.fork (.fork (.fork (leaf 4587983) (leaf 445120127705)) (leaf 250)) (.fork (leaf 85214097530891) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 96210421899279)) (leaf 35736342732817)) (.fork (.fork (leaf 52232775720983) (leaf 54843921)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 123705863954585)) (leaf 445254361817)) (.fork (leaf 52212482138) (leaf 4227421)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 132506789388489)) (leaf 51320931)) (.fork (.fork (leaf 140204578660475) (leaf 4473257)) (leaf 55777923))) (.fork (.fork (.fork (leaf 122) (leaf 55040553)) (leaf 74225826193411)) (.fork (leaf 4473315) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 11] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 112706183602245)) (leaf 4227449)) (.fork (.fork (leaf 107211712913411) (leaf 61029271330831)) (leaf 48317141))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 443375084243)) (leaf 53330676293649)) (.fork (leaf 4374813) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 51697809)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4530727) (leaf 103916265447477)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 649)) (leaf 4210991)) (.fork (leaf 4424129) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4407683)) (leaf 4301323)) (.fork (.fork (leaf 141304224751841) (leaf 112713163448397)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 51675545682)) (leaf 53332689952847)) (.fork (leaf 423508435741) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 50223069) (leaf 48722395174)) (leaf 1084509830362490931464203714614)) (.fork (leaf 141304358969569) (leaf 4276579))) (.fork (.fork (.fork (leaf 4407791) (leaf 88521357615247)) (leaf 4456945)) (.fork (leaf 871577492225609516479488393248) (leaf 400420168417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(incC false 8 17 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(monoC false 26 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(incC false 26 53 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 18 7 (by decide)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC false 11 23 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 116008879808643)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 50780193)) (leaf 51541311568))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 131403384938543)) (leaf 121510330736837)) (.fork (leaf 48731943) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4440541)) (leaf 46732801122309)) (.fork (.fork (leaf 55528894341157) (leaf 418944475919)) (leaf 5021748))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 140204578889967)) (leaf 4571537)) (.fork (leaf 4211023) (leaf 4260119))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 66524816023605)) (leaf 139100905971885)) (.fork (.fork (leaf 623) (leaf 1158785629363652716749034913876)) (leaf 55827081))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 46574649350)) (leaf 85214231765019)) (.fork (leaf 1228113899115946189564484649072) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 99517816152117)) (leaf 58006419)) (.fork (leaf 14844279480323) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4506083) (leaf 23641312026627)) (leaf 455590388467)) (.fork (leaf 47797941) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC false 10 4 (by decide)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC false 23 46 8 (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC false 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 96216999387271)) (leaf 50370543)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 140203907735783)) (leaf 56351433))) (.fork (.fork (.fork (leaf 48682785) (leaf 127007486189767)) (leaf 123709622509769)) (.fork (leaf 4473255) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 127004935774343)) (leaf 40669405231)) (.fork (.fork (leaf 127008828317795) (leaf 55531042086981)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 577)) (leaf 671)) (.fork (leaf 58384761) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4292929)) (leaf 70926620696633)) (.fork (.fork (leaf 124802288099427) (leaf 99517815234611)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 51681423) (leaf 105014032031887)) (leaf 56892171)) (.fork (leaf 4473335) (leaf 51878055)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 95110776004621)) (leaf 136904298930377)) (.fork (leaf 1143928535577249675705230868558) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 44964896879) (leaf 68726792429613)) (leaf 139104127393965)) (.fork (leaf 69827243729007) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(monoC false 19 5 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(monoC false 10 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC false 27 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4243755)) (leaf 635)) (.fork (.fork (leaf 69827243728991) (leaf 141302345474265)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 4588003)) (leaf 46843117578)) (.fork (leaf 4489725) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 52232641470487)) (leaf 57645927)) (.fork (.fork (leaf 100617059377319) (leaf 56515293)) (leaf 4276563))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 461630923525)) (leaf 4456953)) (.fork (leaf 70927023611969) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 846815668756404478836625522758)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 49665945) (leaf 4374849)) (leaf 49436541))) (.fork (.fork (.fork (leaf 4292893) (leaf 1138976170440675999679115264076)) (leaf 140200686117039)) (.fork (leaf 70927023825015) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 891386950410734484999266664520)) (leaf 57088803)) (.fork (.fork (leaf 44) (leaf 841863304062557166928214392852)) (leaf 53957525620))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 64328745918563)) (leaf 140204444672231)) (.fork (leaf 49527799858) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 15 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC false 14 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 24 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 432904823479)) (leaf 4424161)) (.fork (.fork (leaf 4325683) (leaf 4440525)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 44531361898505)) (leaf 4210999)) (.fork (leaf 4432411) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 70926620958809)) (leaf 408474215157)) (.fork (.fork (leaf 68725718556701) (leaf 53975463)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 43756789853) (leaf 136904835915945)) (leaf 112707257376845)) (.fork (leaf 52615425) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 68725987057749)) (leaf 99517413531813)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 633)) (leaf 400554402529))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4440571)) (leaf 111610833232003)) (.fork (leaf 123709622509721) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1109252612881106658073752371264)) (leaf 53554823278)) (.fork (leaf 57105189) (leaf 4473289))) (.fork (.fork (.fork (leaf 52617515) (leaf 48158433)) (leaf 53582199)) (.fork (leaf 136905372803273) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(incC false 16 33 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC false 31 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC false 11 23 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 20 false (by decide)),(monoC false 7 2 (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 124808731320451)) (leaf 80823433846787)) (.fork (.fork (leaf 31339772813353) (leaf 135804250415303)) (leaf 4309293))) (.fork (.fork (.fork (leaf 402433680099) (leaf 4489711)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4473319) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 42280214599)) (leaf 132507192058031)) (.fork (.fork (leaf 70925010313297) (leaf 1262776220732490710621275799678)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 58219437)) (leaf 49930502200)) (.fork (leaf 53959077) (leaf 121510599237781))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 43433863553039)) (leaf 68726792233005)) (.fork (.fork (leaf 453979579121) (leaf 141304224768237)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 54696447) (leaf 4211019)) (leaf 96214716899343)) (.fork (leaf 121509793800269) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 49059663)) (leaf 1143928535060736335292688089166)) (.fork (leaf 117111747322053) (leaf 61028197523471))) (.fork (.fork (.fork (leaf 49796268086) (leaf 125908377215173)) (leaf 53152120936)) (.fork (leaf 4276533) (leaf 416125559561))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 12 24 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(monoC false 12 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 51 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(incC false 21 43 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 460154348287)) (leaf 134705007239381)) (.fork (.fork (leaf 56548065) (leaf 426595820325)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 53598585) (leaf 4522453)) (leaf 4456879)) (.fork (leaf 137997098901619) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 931005867666333557035696324664)) (leaf 98416693764227)) (.fork (.fork (leaf 64328477483107) (leaf 4489665)) (leaf 4342113))) (.fork (.fork (.fork (leaf 4440523) (leaf 139104664461493)) (leaf 136901614280857)) (.fork (leaf 4497955) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4211043)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 461496689413) (leaf 4571567)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4407727) (leaf 67627817787491)) (leaf 47601309)) (.fork (leaf 931005867408065628105368862776) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 26)) (leaf 123705863954577)) (.fork (leaf 69823216672815) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 51484791)) (leaf 4227357)) (.fork (leaf 1059748007188411278803332268172) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(incC false 28 57 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC false 25 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 140204578791547)) (leaf 397601252055)) (.fork (.fork (leaf 135805190037703) (leaf 58039191)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4374837)) (leaf 4260177)) (.fork (leaf 127007083520135) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 52078248024)) (leaf 99509627953173)) (.fork (.fork (leaf 50812965) (leaf 54499815)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 405118362349) (leaf 404984128237)) (leaf 95115071070253)) (.fork (leaf 132506789388457) (leaf 1044890913106860332580175134758))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 414783218435)) (leaf 468879565591)) (.fork (.fork (leaf 4292909) (leaf 408339981045)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 119311307448473)) (leaf 405252596461)) (.fork (leaf 118208171548823) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4260111)) (leaf 4260193)) (.fork (leaf 4522451) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 1049843277800703140339202981928)) (leaf 4473301)) (.fork (leaf 57729259741193) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC false 9 18 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (missingC h 43 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 21 10 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 14 29 4 (by decide +kernel)),(incC false 14 29 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC false 20 40 10 (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(incC false 16 33 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC false 14 29 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 131404458745903)) (leaf 72019286728707)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 22541666164741)) (leaf 57269049))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 57990033)) (leaf 396124676821)) (.fork (leaf 120406926319643) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4522393)) (leaf 4440531)) (.fork (.fork (leaf 47421063) (leaf 4227381)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 400822870753) (leaf 30239724216359)) (leaf 419212944143)) (.fork (leaf 48856629288) (leaf 87421577519247))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4342045)) (leaf 50796579)) (.fork (.fork (leaf 422031860505) (leaf 48497367)) (leaf 4522419))) (.fork (.fork (.fork (leaf 435992208065) (leaf 42334217674757)) (leaf 103915996995637)) (.fork (leaf 138004481728715) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 451026428647)) (leaf 140202833862815)) (.fork (leaf 4407767) (leaf 4358465))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 12644987756547)) (leaf 470758843163)) (.fork (leaf 35738356211759) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 3 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(incC false 25 51 9 (by decide +kernel)),(incC false 9 18 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 134702322327605)) (leaf 56531679)) (.fork (.fork (leaf 4424177) (leaf 4260167)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4424189) (leaf 1163730740281207899548793618518)) (leaf 131407277777123)) (.fork (leaf 57613155) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 67627683438643)) (leaf 129208120270947)) (.fork (.fork (leaf 48895803) (leaf 106115288703129)) (leaf 53002939))) (.fork (.fork (.fork (leaf 50976825) (leaf 70927023808609)) (leaf 103915996749877)) (.fork (leaf 99517816021045) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 48715557)) (leaf 96217938911367)) (.fork (.fork (leaf 53205321) (leaf 414246281987)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4489723) (leaf 4538849)) (leaf 55958169)) (.fork (leaf 57416523) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 762606125262424593148619816980)) (leaf 4440573)) (.fork (leaf 53008689) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 55220799) (leaf 69825364418639)) (leaf 1084509830362490931463398277174)) (.fork (leaf 57039645) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(monoC false 10 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(incC false 20 40 6 (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 26 6 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 49256295)) (leaf 4424165)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 464584073995)) (leaf 5218911))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 127008828350631)) (leaf 4342043)) (.fork (leaf 130303739076653) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 7147429601283)) (leaf 139103322218701)) (.fork (.fork (leaf 4292907) (leaf 4456849)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4407755)) (leaf 727958917284696619459446849542)) (.fork (leaf 4555177) (leaf 901291679798411096616602468428))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 54712833)) (leaf 29140078370853)) (.fork (.fork (leaf 70927023349823) (leaf 423642669853)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4309357) (leaf 141304224686305)) (leaf 48588161060)) (.fork (leaf 58399683) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 47961801) (leaf 4358523)) (leaf 4325661)) (.fork (leaf 136905775308983) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4424109) (leaf 1010224360840251973481320742936)) (leaf 463241732871)) (.fork (leaf 52883652708) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(monoC false 13 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC false 26 53 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 6 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 54893079)) (leaf 455456154355)) (.fork (.fork (leaf 4440533) (leaf 46173003905)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 51304545) (leaf 50064736314)) (leaf 45631544647683)) (.fork (leaf 53332690018391) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 95118829920301)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4489679) (leaf 132507057823917)) (leaf 4309291))) (.fork (.fork (.fork (leaf 56367819) (leaf 4424089)) (leaf 50010051)) (.fork (leaf 140204578824383) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4571565)) (leaf 615)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 47380054034)) (leaf 4506063))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 140202833862863)) (leaf 461765157637)) (.fork (leaf 1158785629363652716749034520660) (leaf 4260175)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 119311441666247)) (leaf 47978187)) (.fork (.fork (leaf 58384725) (leaf 50042823)) (leaf 415857091337))) (.fork (.fork (.fork (leaf 49993665) (leaf 1109271653573455062323789299776)) (leaf 53331750412365)) (.fork (leaf 4555201) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 24 7 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(monoC false 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨⟨(endC h 41 true (by decide)),(monoC false 17 7 (by decide))⟩,(incC false 21 43 7 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4407687)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 22541129293831) (leaf 53762445)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 414648984323) (leaf 56154801)) (leaf 629)) (.fork (leaf 136904298930329) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4489647)) (leaf 137997233119347)) (.fork (.fork (leaf 57662313) (leaf 33538661785629)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 15971647750865510403)) (leaf 91819355463811)) (.fork (leaf 101716972740661) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 13745036271621)) (leaf 49305453)) (.fork (.fork (leaf 469013799703) (leaf 118207768879239)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 48934106488855)) (leaf 653)) (.fork (leaf 141303956250817) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 128105521160359) (leaf 466060649233)) (leaf 127008023060679)) (.fork (leaf 112707257344069) (leaf 52074687))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 53025075)) (leaf 123710025162911)) (.fork (leaf 1163737994057491022556762914902) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 11] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(monoC false 28 10 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 688339999733882083300511727622)) (leaf 123709622493385)) (.fork (.fork (leaf 42682916941) (leaf 4555261)) (leaf 4407803))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 112705378295821)) (leaf 4522491)) (.fork (leaf 52232641437767) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4211039)) (leaf 47235773)) (.fork (.fork (leaf 4522423) (leaf 7129)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 476933612333) (leaf 127005338443943)) (leaf 4596271)) (.fork (leaf 112711552868493) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 397467017943) (leaf 455858856691)) (leaf 35737416605737)) (.fork (.fork (leaf 4473317) (leaf 130304812884013)) (leaf 891386950410734484999266435112))) (.fork (.fork (.fork (leaf 4563499) (leaf 16516702610843853027)) (leaf 66526426882133)) (.fork (leaf 437334549187) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 122609439695047)) (leaf 443509318355)) (.fork (leaf 688339998553290462583100424198) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4571585) (leaf 68727732084829)) (leaf 118211393167559)) (.fork (leaf 593) (leaf 122609976631495))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC false 9 18 2 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 51337317)) (leaf 4227373)) (.fork (.fork (leaf 130307497500845) (leaf 4465183)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1257824460501553204927940493436)) (leaf 469282267927)) (.fork (leaf 129207986053219) (leaf 4227433)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1188499817268455151218130681952)) (leaf 134705812644067)) (.fork (.fork (leaf 99515801968661) (leaf 56924943)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 52418793) (leaf 827006209981051255601953849414)) (leaf 26939175854089)) (.fork (leaf 50026437) (leaf 851768033450251791294456725528))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 56695539)) (leaf 136905372803303)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 57432909)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 57285435) (leaf 53221707)) (leaf 52435179)) (.fork (leaf 1188499817268455153417153937504) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 1049828770395719859609753681960)) (leaf 4530727)) (.fork (leaf 45636067449) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 4473303)) (leaf 51894441)) (.fork (leaf 473846227747) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC false 24 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 3 3 (by decide))⟩,(monoC false 30 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(monoC false 27 10 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 409950790391) (leaf 226)) (leaf 68727329169461)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 53331750412305)) (leaf 4301323))) (.fork (.fork (.fork (leaf 460020114175) (leaf 40266702889)) (leaf 4276521)) (.fork (leaf 50763807) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4391293)) (leaf 68725718556749)) (.fork (.fork (leaf 131403384971431) (leaf 1188490447982663666200514658400)) (leaf 172))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 4538831)) (leaf 139105067163771)) (.fork (leaf 16079734143533146123) (leaf 49649559))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 945862961526514563876414799934)) (leaf 122606352326811)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 737863646672391243276268879882)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 56679153) (leaf 4374835)) (leaf 931005867666333555936184696888)) (.fork (leaf 128108608643271) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 55974555)) (leaf 56171187)) (.fork (.fork (leaf 95115071037453) (leaf 58384767)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4571561) (leaf 1247920940039705221737177874552)) (leaf 4440493)) (.fork (leaf 4506001) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(incC false 17 34 7 (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC false 21 7 (by decide)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC false 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 467671458581)) (leaf 49633173)) (.fork (.fork (leaf 424985010975) (leaf 57629541)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1143928535577249675704961974350)) (leaf 67627683438675)) (.fork (leaf 4456905) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 138004750229731)) (leaf 98)) (.fork (.fork (leaf 52254933) (leaf 585)) (leaf 4456919))) (.fork (.fork (.fork (leaf 53926305) (leaf 85221748859011)) (leaf 70926889394241)) (.fork (leaf 4227429) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 52058301)) (leaf 141304358985975)) (.fork (.fork (leaf 4227457) (leaf 66528305913909)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 42145980485) (leaf 454113813233)) (leaf 134705544077493)) (.fork (leaf 18143888236565) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 990405230067978467210733617168)) (leaf 639)) (.fork (leaf 35737416622125) (leaf 47245819920))) (.fork (.fork (.fork (leaf 57056031) (leaf 57219891)) (leaf 106113677910169)) (.fork (leaf 665) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(monoC false 15 4 (by decide))⟩,⟨⟨(incC false 27 54 9 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 29 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC false 28 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 452637237995)) (leaf 132507057627309)) (.fork (.fork (leaf 397735486167) (leaf 54091759734)) (leaf 4506085))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 66526963769429)) (leaf 51944013910)) (.fork (leaf 4588017) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 53385567)) (leaf 4391267)) (.fork (.fork (leaf 4587981) (leaf 136904835899561)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 96211495673871)) (leaf 452368769771)) (.fork (leaf 473577759523) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 1138976170883411369896697168012)) (leaf 5014110)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 70927023824991)) (leaf 4555191))) (.fork (.fork (.fork (leaf 58384681) (leaf 792320313167227029817276104736)) (leaf 136905372803301)) (.fork (leaf 4407711) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 39058595863)) (leaf 4555181)) (.fork (leaf 1079557465668652625655670014100) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4538769) (leaf 4440501)) (leaf 25839664226311)) (.fork (leaf 1223161534459014884902752075886) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (missingC h 58 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1143923699357457876775989264462)) (leaf 51138609226)) (.fork (.fork (leaf 7194383321030331514884) (leaf 120406926254107)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4506097) (leaf 53286355050)) (leaf 423374201629)) (.fork (leaf 58384693) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 478275953455)) (leaf 34638307680279)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4407779)) (leaf 49272681))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4563499)) (leaf 69823350956087)) (.fork (leaf 130) (leaf 51517563))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 127008962797667)) (leaf 53778831)) (.fork (.fork (leaf 42686259806) (leaf 119311441666201)) (leaf 56859399))) (.fork (.fork (.fork (leaf 4325659) (leaf 469148033815)) (leaf 1109271653573455062324326301760)) (.fork (leaf 100617059360903) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 119311441764563)) (leaf 955748349207967563039883952259)) (.fork (leaf 403507553001) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 16516641038191779955)) (leaf 87421577486363)) (.fork (leaf 414380516099) (leaf 52238547))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC false 26 53 8 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC false 13 4 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(incC false 13 27 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC false 20 40 7 (by decide +kernel)),(monoC false 29 9 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4211027)) (leaf 35737953558581)) (.fork (.fork (leaf 50599947) (leaf 443777786579)) (leaf 4522465))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 85222151577731)) (leaf 4260161)) (.fork (leaf 96214716899371) (leaf 48502539)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 4555259)) (leaf 40134925950981)) (.fork (.fork (leaf 58203051) (leaf 4260113)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 54352341) (leaf 673482905652448238364382052364)) (leaf 1049843277800734667185996464168)) (.fork (leaf 51124299) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4465183)) (leaf 434515632827)) (.fork (.fork (leaf 130303739125805) (leaf 125909316690019)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4489713)) (leaf 1188499817268446144018875940960)) (.fork (leaf 413172409089) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 16084238292916330507)) (leaf 70926620958785)) (.fork (.fork (leaf 4276565) (leaf 4555257)) (leaf 4211015))) (.fork (.fork (.fork (leaf 58384741) (leaf 990414902064898750246649167888)) (leaf 473980461859)) (.fork (leaf 55530505150469) (leaf 4456911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 20 8 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC false 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC false 23 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC false 19 39 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 130305886871629)) (leaf 54532587)) (.fork (.fork (leaf 123709622493337) (leaf 69827109511223)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 53420589164) (leaf 35738356146207)) (leaf 436126442177)) (.fork (leaf 426461586213) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 141303956250849)) (leaf 48934106603603)) (.fork (.fork (leaf 575) (leaf 473711993635)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4407775) (leaf 4571575)) (leaf 96218475782191)) (.fork (leaf 56908557) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 123709622395033)) (leaf 58186665)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 437468783299)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 55450203) (leaf 412903940865)) (leaf 53942691)) (.fork (leaf 76425118900227) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 881482221023039860632889884708)) (leaf 4407783)) (.fork (leaf 131403384741935) (leaf 56711925))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 112707257475149)) (leaf 1138976170883411369896696709196)) (.fork (leaf 101716973658265) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(incC false 28 57 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(incC false 19 39 7 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 50467438656)) (leaf 51861669)) (.fork (.fork (leaf 53565813) (leaf 4260223)) (leaf 4268551))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 57072417)) (leaf 413038174977)) (.fork (leaf 122609976598687) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4260151)) (leaf 464718308107)) (.fork (.fork (leaf 647) (leaf 70926889590881)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 53332287348821)) (leaf 4555235)) (.fork (leaf 401896743651) (leaf 50386929))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1084492905179650891422031331382)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 42334217707533) (leaf 34637770743847)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4227409) (leaf 87421577420827)) (leaf 50993211)) (.fork (leaf 68727597867061) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 57809787)) (leaf 49239909)) (.fork (leaf 50601672770) (leaf 471966950177))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 50870140998)) (leaf 807196751205625974773244248070)) (.fork (leaf 138003407855771) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(monoC false 27 8 (by decide))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(incC false 19 39 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC false 12 24 2 (by decide +kernel)),(monoC false 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC false 22 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(monoC false 13 2 (by decide))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49092435) (leaf 679)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4374801) (leaf 4506057)) (leaf 51533949))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 50616333)) (leaf 141304224555201)) (.fork (leaf 408071512821) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 49485699)) (leaf 55253571)) (.fork (.fork (leaf 48051224604) (leaf 4276581)) (leaf 681))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 123708011454617)) (leaf 871577492225609516479488393296)) (.fork (leaf 4424105) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 46977351692)) (leaf 645)) (.fork (.fork (leaf 106115691372719) (leaf 141303419248833)) (leaf 428072395559))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 48338679)) (leaf 131407143362735)) (.fork (leaf 405386830573) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 139105067032699)) (leaf 53332555767885)) (.fork (leaf 443643552467) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 128107668906183)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424149) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 12 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC false 16 33 4 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC false 14 6 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC false 29 58 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC false 8 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 4473299)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 55614063) (leaf 4268551)) (leaf 58384669))) (.fork (.fork (.fork (leaf 54139323) (leaf 139103322218709)) (leaf 4407719)) (.fork (leaf 66527500738601) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 135805324288227)) (leaf 4497955)) (.fork (.fork (leaf 54762930304) (leaf 931005867666333557036501762104)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 53331750395921)) (leaf 4325755)) (.fork (leaf 136901614297269) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 118210990497927)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 412769706753) (leaf 836910939368709853920291733522)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 107212249784323)) (leaf 4407799)) (.fork (leaf 95117218521101) (leaf 431025546033)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 101717107974297)) (leaf 45501833335)) (.fork (leaf 70926889607261) (leaf 53746059))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 58384737)) (leaf 69827243728959)) (.fork (leaf 101716973494325) (leaf 96218744414351))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 63 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 19 39 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC false 31 63 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 141304358969585)) (leaf 103915460059181)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 53332555702301)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 42817151055) (leaf 76424849481731)) (leaf 822024830477183337389646970892)) (.fork (leaf 464449839883) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 140200686117023)) (leaf 411427365627)) (.fork (.fork (leaf 140203907735727) (leaf 138003542139035)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 69826975031351)) (leaf 132506789159081)) (.fork (leaf 55073325) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4424137)) (leaf 127008023044231)) (.fork (.fork (leaf 4227437) (leaf 1228113899115955198962762645616)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 625)) (leaf 99513654485013)) (.fork (leaf 4538777) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 409682322167)) (leaf 1138976170883411369896697167948)) (.fork (leaf 51353703) (leaf 408205746933))) (.fork (.fork (.fork (leaf 51173457) (leaf 1064700371882249584611597336622)) (leaf 4358451)) (.fork (leaf 402165211875) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(incC false 18 36 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC false 17 34 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC false 24 10 (by decide)),(incC false 16 33 5 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 23 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC false 12 24 4 (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 69825498701903)) (leaf 4309265)) (.fork (.fork (leaf 88521357598865) (leaf 643)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 16408554645524209763)) (leaf 87421443301511)) (.fork (leaf 22541129293829) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 53332555735117)) (leaf 54876693)) (.fork (.fork (leaf 136905641205941) (leaf 871577492225609516479219892256)) (leaf 48142047))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 50960439)) (leaf 599)) (.fork (leaf 861672762837928402911926845516) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4555249)) (leaf 54303183)) (.fork (.fork (leaf 53330676293661) (leaf 52480950366)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 141303956299993)) (leaf 4210959)) (.fork (leaf 4506031) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 47596229)) (leaf 4587989)) (.fork (leaf 53330676293663) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 5021876)) (leaf 53332690051153)) (.fork (leaf 105015105871919) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC false 7 1 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(incC false 4 9 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 136905775440055)) (leaf 55401045)) (.fork (.fork (leaf 4489697) (leaf 29139004465157)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 470893077275) (leaf 55630449)) (leaf 138004616012003)) (.fork (leaf 47834326425623) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 140204578824415)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 95115071037483)) (leaf 4522493))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 112706183602251)) (leaf 1143928535577245169356555534414)) (.fork (leaf 841863304062539150880236142612) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 137997233135739)) (leaf 4506061)) (.fork (.fork (leaf 113811198697607) (leaf 51129505521691)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 128107668906181)) (leaf 990414901474535384244131266576)) (.fork (leaf 11545476112387) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 411293131515)) (leaf 136904835801289)) (.fork (leaf 58022805) (leaf 42414448713))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 106115557138605)) (leaf 14844816416771)) (.fork (leaf 131407143526567) (leaf 140203907735759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(incC false 18 36 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x311265bc131188932d64a08c44996708546224cb1880e3112657cc470e9a3112656cc4707463112655c8dd188932a6622856f188d329e6228673188d329662287f7188d328e623848d1889328662280c9188d327e6228a31188d327662286dd188d326e6228a79188d326662282990589325e62287e305892c5e58b8c44992b31141598c46992712646224c9181a63112647ca3f1889323650f86cb01bd322e364855d0b6209d44a6816498ab315409a4c8990a60b5a643cc4707ce23ac3588c85802a31ce1da8540986b30d46188a930072171c17f8311050e064c3948c3c98df0e545bf8b7d16f231bc3f08a430bca2b5c631870118e61412641cc650ace288c05f85e514ce3102640cbe112761b9c2bc8c7517be2f6c2f68485190230c45498c3517be0a1c0c98729069230f424b8311074e171c26282a3027e31f2640c2ff00720fcc1518311027e31fe59a8c5987fa31641044c7d8a66082263ac91717be31d263dc2970fbe2f245e6891c98f3098c1044c77922e31d64bd820898e725cc2234c7195ce090a637c3950fc217945338b9904ba312a636c62d0bda121459a83f3062131ae299820898d326e433882ba9897278c6258acd159e256428280850981312e617891101f62094042895915a61412633cc6518ce159c51185e5017e312a633cc650ace02fc58382b698c31b3c632c217113609744f18c6318ca2b3c5698c6098cb319416e87a711360d4c12e8a43010a2dec2824c6581f613044888c2f159a25645ba8b770a0a290c34e83530f4d318e5688ad518c32a24617895918bf20944884c5d9632292a62dc2ff07e6121262cc5331055315e11e881698ab11ec1ca810f0f8a2a3430480db139203c44814c53922e18b44bd882b189931462238504989f05cc26286a30a6631361fe8bd70411312e6208b9914ce141412e80849893097c0344c4793be310a622c69918871f0c22d4c41972e0adc5828a42987f11c45a787d6987b2d445a98c3b88e230343eb4c3986222d4449d8c0f08e130de1048bdd127530d65068c33932a30c6549837c985f1c743014c2d87061622615c8bf0b1130a60cb8588984f26642c44c258c9e1622611c7d10b1130862358588983f00f42c44c1d94aa162260dc6f50b1130661258588982f162421881c8982b162416481c89827162440681c89823162447b81c8981f16242c581c8981b16241e081c8981717e43454c0984661a2a603c77f0d15301620d868a980701843454c0195061a2a5ffc80b0e2a16225fec80b06da16225fdc80b115616225fcc80b0a7e16225fbc93d10152fd6106880a97e70ffc4054bf1808a202a5f7ca6110152fb637d880a97d70d2c4054be9911e202a5f3c51d10152f96259880a97c71d644054be1901606f42554bdf90160ae42554bdd901612742554bdb9016291c2554bd990160ccc2554bd7901621ec2554bd58b12078c0724bd38b120f5c0724bd18b12006c0724bcf8b122abc0724bcd901620541dd4bcb901612c41dd4bc9901603ac1dd4bc7901624041dd4bc593fe1a2a5e1c3f50d152f06345803b05892efe3458a5305892ef634586f305892eee345833d05892ee6345888305892ede345824705892ed6345879105892ece345842f05892ec629880e4975f25e40724bad8c5603925d5c26101c92ea63d680e4974f112c0724ba5811203925d1c9e901c92e8635080e4973f039451d88f4973b039419688f49737039428088f4973303944ab88f4972f03942fd88f4972b039440c83ba9727039425a83ba9723039407783ba971f039448383ba971b0e4c3454b8b877615940724b89877606a40724b87877626ac0724b85877619840724b8381f20eea5c0c5a307752dfe1dd894f00012df61dd822900012dee1dd841500012de61dd805b00012dde1dd870f00012dd61dd836700012dce27081c896e304840e44b6f8b9e07225b6c20503912dae1fc81c896d300fc0e44b6794b607225b2c6f903912d8e1a281c896c301e40e44b5f93a607225aec2cf03912d6e40881c896b30724560858896af07243af858896ab0ec40e44b538392128c2c44b5183920cd42c44b4f839221fc2c44b4d839222742554b4b839214ac2554b49839205bc2554b47839225d42554b4588aa0b125a1c09905892d064fc82c4967f27142554b3d856a12aa59dc80109552ce6255860110152cde11c84aa966b12ac13c880a96672a8c1624b318c660b12597c7b705892cb622982c496571aa41624b2985d60b12593c83105892c9616280770d152c8e34682c496430b14165868a963f0b1447c868a963b0b142c6868a96370b1455f868a96330b1406e868a962f11f41624b15819623d2589c05d11e92c4653f88f4961f1c4c47a4b0d86d623d2585c8f5012e0392584c6ad11e92c1e47a838901c92c1647a88c101c92c0e47a855901c92c0647a850300012bfe47a814d00012bf647a85ff00012bee162834f0d152be60b482c495ef25b41624af58c3e0b12579c25705892bc63cf82c495df11041624aed8002276447a4aeb80021a5c47a4ae980020b6447a4ae7811a0002572c9ed00012b8e352800095c31cac0004adf86fe000256ec8bd00012b6e000892f07752b6600085c907752b5e000888107752b56000896107752b4e000861107752b46000842d07752b3e000807507752b3600089d10775) (ReplayFast.packedGroup 6 0x379c2424d8f9bd209545cd881706922f146c74e119a762682707cc73047d38363e08923119602dc1078c350546355c5998e0b0f3a25ac02485d9102e1b2416b8bc50aba2f1c5e48bcb179a2f7c07685b117361a444eb843b12d208244c6809f04ea18641a4853300e21c640b2882b066e0cbc47188ef008623fc2098967111a1f542e84e0b9bd210fc6d48b9b16ee2de416b840319161b242ae85b104ea059466782d5013a260c0c083251466039c10181cf0ded38260ba8e0787c20872702c7c501b618245464e038af228f2700c82b0af1355e110813f1aae12126ffc17507c20ea26c7ca3d0ea6010c4db8a771b1e19f26fec1fd178537ee45b846311be007407e869f02e2103442e89b10b82045405481ad06ee0c64076821b177a14b443b89e50926130c15683d90ea137e6314805309e219945a68b47166633a466c8ce50d8a0f140768a3507de1de435d83690a9a02543c584c90e62267c50c82071bee09141bb80a90b8226c442e840d02e21a7c07e801d0aea0ab4249887714d20b84348843b0c32293428b84af076537de34786190d22145c25280e9158537d6021841d130a059403e8d0d1192104c6e5c07f1502372c3cd4df3978e2f245e5869113ae10ec52682d1001537c620885ed1aae1fba6f7cbdb1bd70b5c0dd85d90f3a36a26eacbfb07b537a66ee859b120537b661a866b166a21cc4e08ded10e627040f58c350cd62cd41318de91aae37543f78dea9bdb30dc1048de917ae1ebc07f83fc9bd703fc208897a9bd317b43b98c530fde379e2bc8745147a13641a48c11182a36da6f2c417055628d4193822b0cee139450d8bfb17de309c3e483db06f20ed448a4de3959a34640884de18bc22ccc4a887931bbf08b44f38b229bbb1a046edca4904821c8c22f8c609bb32a244ac4dd79aae12141108c37062214cc4158dd5966a0ff45ec893a9ba7248c4654dd18ae2072a6e7c679022537366cc8d691501372e423832a9b93108c40b4dc79b2a36b26e2c3b5128d370e279813a9b832e340df4dbf9986239a6deccd1038936ee0e283ac9b732f7c1044db788e21f5c6a2864a9b6b09dc6d9c90303aa206c4764da99b522b344ac84c118ce134c3e28a8d0c12036c4e480f1120536c65ab84369b5f1b9c2bc89170f5e1dcc5158aa709b236bc3eb8d451a9a192c3168471098a30441d38497069136be6068c1508e20d24618849705fe0e9c1f984c5090a17b43164dad80ae21426d5cb33191e28bc1164da9985e244407d8c6709a61f14546860901b6272407889029b4f356c5214da58f8a240c54680f10c12272406d4da396ea14126d0c5e50fc20ada6cfc2811b3b2a3430480db1392366e07889029ac7358c5644d999a5e0b544a68ccf02bd365e1de8d6f037d36566c089469b2702e46c8c3e1076d363e1b98d8d8786362e0a9895c98c733ec4794c5195ae31446314d898c9223ca6c3cb7916fa312a6b7c9bb03b536165c68d851ade271a6c2cb8d181612f442d4d8389aa15c40c44d81876a2b226bfcb8d17962f1c4e38d6f128935f64238a249af7205c67b818511c935e668084490f52205c33e8537008535de4998d03016535d609d84f30c0d35ce1f084609ae326ec1e14d6f944a211c55e4d6d8ae216626b5c821188535a61958d67908e080a6b2c6e51ac70ed400a4d61879613cc0064c4195920ed455a4c6f98de31026afc0490f3a100c16b8b7916fa312c0dd825d1906134c3e28a8d0c12036c4e480f11205357651185e49ab7299c12e4c61837624a40d58c609a9f353c49d8c17069135665ed8bdf07fa08244bd80fe9aaf24ec6078c131aae35143eb8b4f16a635526abc74509b20a1c32582ff07e630e26aac471062230c46a9c2ff07e535466a287d69a9f31f449d4c5997b62f7c62c4c7d97ba2f8416b812b0fb61cdc2658639083a125c1d38c7d0989353614382ff07e6121420885ed145624ec6a5caa7181e352626c864b08e1351e10780b71196248c3e08a85147a15e43168c75098a0e9c24b841d0c72132c39b87db02560b5a6a2ca930e5130c66188192986730cc0554c65817e3192621c27b1885350e0518a029a831adc1794d3f906e133a69ec5b903f134ee1f580329a732a8439e4d378722234269ac563034934ce4d4865c9a630a5c3ef4d2f88ee02f2696ca1f0d9534ae275812e9a5310140254d2794ca1bfa692c3511129348e291816a9a4325bc3114d1f84b21e8a68ec4430101346e07b890a9a33167c0f04d1787a6006268acaab0e95344e1d088da9a2326e43384d0f854e1fd2686c56b188d342e0d78c469a1326d46234d078cce311a682c29f188d340e3f68c469a03311c22c868a978b2f146234cff8b6a311a67ec1f5188d33ee1f38c4699f300bc6234cf7953a311a67ac739188d33ce1c78c4699e3233c6234cef8ac2311a676c1a1188d33ae16d8c4699d3311c40e8c4499cf311c0798c4499cb311c2ce8c4499c7311c0ef8c4499c3311c1e78c4499bf311c00b8c4499bb311c5548c4499b7311c3a38c4499b3311c1ce8c4499af311c46c8c4499ab311c2b68c4499a7311c3e5868a99a3311c232868a999f1a4c6234ccd8e3a13ec1dd4ccb8eda3112664c40b1889331e0288c44998b29ac6224cc38e0a3112660c357188932fe622803505892cce5998c44997b311439f82c499771b346224cb990b2)) (q (ReplayFast.packedGroup 6 0x204c03d8d311a3a07941d28573137e1fcc58d8ae115ba21446f582ab0dc617cc5dc8bbd178229a4170800f0afa03b40938691087618643148a7d00a61eec27888330cca009c3a0819d107a11b40c6893708560d1c37782d10b062b0c47f84a512ce09140208377061602a43288387020627d429d8de50d8a336c67483c501ae170446f89b1003a217407e840d02e21a7a6f5c87709260ab46f68a850f82248c46580b71bd62b345bc82d71bd210fc20186c9191615742d8827502ca333c04e8983064a208c0ba81e9097e0994227830d185a37526f5cdef07fa37ac61a866b1be202dc2ba801d01fa1a7c15586e30be61c4431b82ef03de155c1468b3315be2b844bd80ff1382390c5998c9719d233646728ce70d8a0f14076857d1bca05c40bc840d012a2174264829d0e620fbc4cf86bb14321534103878b02c237cc16b85d90f3a36a40dd4e4381ae1d441ec84c313ca25dc206885d1c8602dc1078bcd037625a46d4884d12d6205c5e280ed001e26c401b86bb0a9a1e2c6f983470c31390e16b8ddd17360d241978719013e16c42ae86c9080610fc2cd89029bd708245ef8dea9c2b26cc69e8e15191a2d544228b7116ca34cc59b87b31672330c65a88e712b634ec72181bb1c421e746dd81bb1c421e743f98c051c3606ec5678b191496128418081511c3238843f9866f186a0c441518d5702e60b945598e2f1c6a04ac713823501a20ac41d38349098a388c3164e2f9c421fcc517866f180a38bc0b982e51566301458c8b331c460d241588a3d046a389c095896b18ae2f1470e8c0502ee06142078e09011d38762388c3105fe0fcc24285ed12762f741048533098a1d4c0218a7700ae04ec279800d0cfa2e942bd4e2f97360d2451e857918ee2fdc7174e1985ae2f246028e2e9c372a1470d86e5091e251c02b4dbb90a238fc16b85d9016e232c49187c1150a30d43358df10c5a13141d38b9b069228f424b8d470af21d4c20e896b1c6a31dc021898518ae2fdc0b282d5083226dc2488e4113f9390e5678b1914960af423486e9192e2b7c5998a2f0fe62b344028a0f0f32344c5818ad105a6204c03d8e15166e2ce458d8ae109420c041d58d31015a1a14646884506c234cc3d98cc311ce34ec4748e43163230142278175064a087402b4e4390a231845368139159e2c6452582bd08d21ba464b8adf166628bc3f98acd100a283c3cc8d1316062b44169881300f6385459b8b3916362b842508301075634c40568685191a21141b08d330f66330c4738d3b196a350434182890b1e19bc5aa8b591a3a07941d28573055605444df8d35001e113c3f481750a6a228c46a83251466123c1db83f7095a0de470b89691c86337466f8ce119c603b42be8dbb01ae1b141a1828111be28d40b28a8d003a1de430480fd1152036c34f87bb139205c441981dd081a009c21f885d033a26c4236803702461aec0b0854d0f1637cc16b84030d9215742d88275150a30d418886470cd637c431684c51c32095467b8c569c873184451848f06f205d4192886f076e2b3c58c8a4b0d060a242c7866f16aa2d643f985950d120bec1d68281151a182406d89c91c86386c5428e1d15a21fcc5678b1914960af42348685191a14d451984ad1c2e25a40f283a50ae60aac37185f30e2218dc17785ad033a11b4091864500e2228c24783790d060a242c7866f16aa2d644df8b1b16662b8461a83110c8e19ac6f8862d098a3914451848f06f230d418886470cd6286c6f886770c5a21ac262877906d202542648a990ca20c2c1fd87971c320b5c5e38bc917961a444eb843b066e23fc4774e459c32049c16b8bbf104e1c0c5e480ed0876186434889d7031a145c21584af0ec21bba70ecc350622191c52f866b17a237c41a4862d147a13142bc8e191c39390e3ce80f1120539062b887169c7f0124364855d0b622f1c5e68bdf17c2082449d8c35062219ac6f88c750af2354c5428e3d84ea386c0b2832b1466080c71dca5919d21bda6a9c873147a27041a481eb1822098c23887731862354c3f74e3997922f1c6028057128e123c372822e9c6f200c43e4e35966625ac67b8c569c67288c2b384d3131201b4718c90302aa206c2c0849e9c5f015c4a3848f0dca017a716c81b09a616044c48e2b893e05540364e2987c205d2713cc050fb61cdc265854300ae05944a38e2585aa123c3728a809c47304460b847118b724ec6188c5b0bd938866308da90c920eb46cecd9d0501387e6308281151a182406d89c901e225ac6a38b9b0691387663a82d69c370124364855d0b621f0413a892302ca232c05b85d905ae0b545e484189c330e9c43989c103d605d4192886f0bb202dc46589231c32228c24783150a6a28cc3708b9d173e304460b8471127630c417f83f30fde1dcc131820917be04a41868ccc9c330d2424b841d130a059416a8a809c2f2e545e68bd3039d38566988805141e02b4250830106c22ab45a38b4b169a32ac4228cb51a661eca709c0ff138137d660283a717b6334c16b85d9016e232c49187c1150a2e6c1a48a3d092e1d4c6fa4de7966a30d41518d57189e21cc6f689c101fe379c60283a70bb202dc465892317360d2451e84970af21d4c20e882b008626142998165041212545f68bf71b5a251c16a8413091e1b9420c4de785ae2f7c5f08209127614cc4bd85ed1056) (ReplayFast.packedGroup 6 0x286c6ab86770a6621ac262822b074e14ec4fa8103070e19443618a5d0872363c16b8be30bb2305c05b834919ae232a701cb1b180a2b3c58c8a4b057a11a43748b3716721a0c144858f0cde2d545ac831f037638845668805141e1e644318d1316062b44169881300f6347450b889709420c0439983ab0fe61b645708c971c06301468f808f02ea0c9410e80569c07212c4b88d43193a103c473821d064a05d40478e03180a103c10e8325186a0a8c71c8d5705ae38440b9812b1bca0d22701c653033637aa6f3cde7186a0a8c6ab8e5305ae17645cd83491c8e1314316853304122f7449d85ed0cd621426f3cacf1632292c15e84690dd22cdc59c86830512163c5aa8b59037638843ce8d1d100a283c44b84a106020eac58d8ae1192e379c69d8bed11ce082464e8ca510a225c468f8e030f3a0124364855d0b622c645e38bcd17c224ec61a83110cd617b463a85791aa62a1413a81651c760fdc192817503d20f6c0474e0385ae176405b88cb12461f045428c350cd62e6c6f8834918ee380a6f3ce210f3a30d41518d571bce38fc4284de785ae17645cd83491ca21314316853304122f7449d85ed0cd621426facb35186a0a8c6ab8c4f16a638843ce8ded10a237d46f383fc9cb330d459a8e210f3a0124364855d0b62027c38c8bdb17be0ff41048e59166a2f6c1fe8bcd178e2d4c710879d00921b242ae85b11bce2a1413a81651cae38ea72cc8510cd637c44bd80ff13820cbc5cd83489caf080c5198e55865608ba729cbdf173608241a48533098a322c5428a3d0ea6219c0214e51874e125c20e805f10de0cac1928a3301ce080c70b8e0d816e232c70689229c9f34ec3294e458dce238c7224e49837638843ce8c350546355c188804915a239245fd8bf31276082429984c51c9e2dfc6c38b9b148609741a48a671c8e1794107861d1c660eb470a8a3d150a322a727c2d70bb2391c5cd83489c932ce40dd8e210f3a2b3461a82a31aae05cc1728ab31c9230145e38e190ef5392616b85d91c9230147088325043a015a724c349056208d472384c50a6608244c98a91075a25642608c6709a62624036890302aa127c2c0881b0c3a04ac3ed8737099618e42a1841d02ca125c2098e489c9b18e409584cb1c971cdc3ed4e1599a230142bc875318ea010c2f6848507e60bfc61884711a0225f41ac85e9128e28cc24784dd15923852724c0210085391e05b88cb12461f045428a3d074e1d4c24b8e45808610744c2841302c9387639b841d1c5f18e42654e1980ae386e6e286e49b77232c2bc89230dce1f0420e8a85130a21cc0b288e30826010a6f9cbd11c4601ac721cc7711c6010a6fecbe315760c94437805e985b0fcc61980b29bf728f43a980429c7b2f345e380490d92157471e85b09bef30141ac813b0552181c6fcc06b174e151a5f2c9bb10bd335e24b8923083a38364c2816505aa38ea6c7cbed16f22f1c5e5878d0d2210ec66880e30b2215f42ca81c30c520cdc3838071027219143f482fb11a937961728e2715660ac411a4deb92d6061440b4e11957621a45ce8b9f182e33345488be29c2b24cc67182c09bc70c7c492866f109226fc5678b19149620145078a090e861a0c144858f159a343c58188cd08ea344c3cc886315a2204c6f182d300f634c469582bd08d21ba434280ad09420c041d5836102a21fcc5178d3516362ccc0f985b30db22b7c5708c971c2a0c7c492866f109226fc5678b19149620145078a090d060a242c78acd1a1e2c0c46684751a261e644318ad11026378c69882d303ca0e942b982ab0dc617cc69584a106021ccc55687f3145e34d459985b30db22b7c64b8d3713ba28a4442824916aa2cd45a38b4d186a32ac6568cb1196a38446f581bb1bca06ec59a8c350546355c6278b4d16362b8464b8c05001e049c2408a7d0f7620cc013819d1b1e37d41fe8de7150a383426b88d5072e1fa41e2813919ae1c1c314857c9b1f1e746c78a851c153796428866b1bda37c454287c11c16248c3ce88cb009202dc36485d90aba0b5c2d88bdb17be027c5cd83fd04121c641a4897b1c260cba6f5c8e914da04e45678b1914961a0c144858f0cde2d545668805141e1e646898b0315a20b4c56f8b4d192e2ccc2508301155a2d1c6558cb5196232b44098d311a3a07941d2857305561b8c2f989bf0fe628bc69a8b1b15c237ac602800f024e1fa453e88d50f76135c4198027033a37945f28c05159e2c6452586830512163c5aa8c350546355c4398ded138203fc6fc87af180a2c646088c15182e11c43eb893b1a8a1dcc3258a2b09b2235c3a28841090a02cc2f6897b04121254239844f1c1236b26fcc349147a15e441585330412125422781750fb20c9410e8dac97cb2a1470681ba9bcb30145a68b47166a26fc5998adf15c22b7464b83fd17b6334c2be8de50dc617cc53e809504da0da42ea877917ca28d43624de589921cc44cf8a19040e37945bb8cd3180a2d344df8b331bf2035c6fb82451bf60f1466a80c5185a122453483251bf930b65bb8cd3169a2cd466d80c509120c9421e88c900fd37966fc8df701ae09146fd83c51726335406284890cda0c9415481fd0ff22f0c5c28ccc9bd72b345678b191496201450787991a262c0c56882d315be1a0c144858f0cde2d545a68c97166612841808aad168e32ac6588cad166a))) (q (q (ReplayFast.packedGroup 6 0xd2415882351c421e742ec8d2b159a37c45b18b6d16de26cc1058d31135e38446ab83a71cae13145f98c6a9c23125c20e8e029be306ec16b8b3917360d247108d191a562ccc56f8ae1192e2b445668df119ae355c60282b1046a1e742ec8d2b159a34747088c451366347c5b485bb041634c408d87b31a82330c65a8a8f1a763944262853304122f7424a893b011e389c636817502560bfc192896b1862087440b847102ee103a6f8cdf11aae38843ce85d9016e232c49187c1150a2e6c1a48a3d16b234dc4ee8b7316ce2e045fd8bf3041214cc2628753008637f45f180870b2e362c0354df19366082c698811b0f66330c473818b1956326c3864e3f9c7e2db44d98851041619ac6988df11be62fb463b4e3f986a02dc46589230f822a1451e8579167206ec6958b1b15c2325c5668e3f1366082c6988df3023634ec6df87b29cbb30d43358df09cb7301405b88cb124626140b282d5150221bc3728325091e2aec4a3805717f62f8a716c99315220eb44ac84c118ce38b44814e3f986a34645b98c451aa5380e05b88cb124637ec4c28b95039e0594073832510de380a6a9c8510cd637c463b8d4713262a44393861d075a25640ea84b709821d74633849f09a638560aa806d13112e0666b8349056208d43ce85d91cae125c20e8b809caf355c6308c0516660e9c26285330412264c5f683ad1c4e015c140812b043a2a3430e896b064a18240ba80db011e36d46e44b81980a02dc46589231a3237ec4c2816505aa08bc43786e5064a123c287817501ce0bb42a78947011e385c02b815917da16bc1f2878d13222e045d883e2988b34746224e3d863e2b346878b03159e212458c8a4b100a283c466847515be07cc56e8b3309420c042fa822d137e1fcc3378d351b561a0c144858f057a11a434280cf015a1d0c50e889708520d8449288630db22f246f38c351aae2f8449d81bb1c421e740248e3918ea17b43358bdf17b62b44104853310560ff459a8c8d16aa0c447118349190210744818e3d03762b445bf8a431b0e097453385e51a7a361c12e8c8309a61f14546860901b62f2468c887116e22dac5cd8c81083a395c107861d1c660eb41428c4503aa23b440d89029c7b21446ab8b3506222f7c1048533098a06ec6c3825d1906134c3e28a8d0c12036c5688b7f1486299c2f28bc91c421e7468c8d2b159a395c107861d1c66206c1d688ed050a075470889b3041634c44d78c4502362da43d98d41198632d45478d3b1c7a38546f2ca3d150938465b68b73188938e65e68bc9178e1b242ae85b10af22e6c1a48a3d150a09d40b28e3b040628cc72a4c478af21b9c20e8bcd17922f1c706820314660cac1174c45888a1e946228141188d35d669881fe9bcf34645668d0f16062b3c4248b191496201450788cd08ea34ac56f81f315ba2ccc25083010bea08b43cc89250b66218c5688d131026378c1898963067e1b546f34cd7956637e61728bbd82e6355e6ab8c3505452ee65998d1f030a205c6c7ccb10c0937ce1518d571ca21314316853304122f7449d85ed0cd621426fdc0b71c1a232c10189231466261419581651c070b541174e59980a0fdc10e8e0d083a1b9c2bc8c77092a015a72bcbcd178e395c7064de78fe628bc3378d35063e1b640dd8e210f3a01246f38df5150a1f0449188cb016e176416b8c8b1cb1379e18f81bb1c421e740248acd159e2c645258805141e1e644318d1316062b44169881300f634c43f98a2f0cde34d436c8de7159e2c6452582bd08d21ba459b8b39159a2014507879910c6344c5818ad105a61284180873307561fcc517866f1a6a2c6c18f86d915c2325c0078e03063e06ec710879d0db22b4461a83110546355c7248bed041214cc2628dfb16fe361c5cd8a4304ba0d245338e470bca083c30e8e330b5e0eb26fdc2d70bb202dc72388cb0692248c71187c118ee2a142bc8e4510e5380e7018ca5196a393c4734e03963630140938acf1632292c15e84690dd22cdc59c86830512163c3378b55063e06ec710879d159a2014507879910c6344c5818ad105a6204c03d8d1d142e225c250830107562ab44df81e50fe628bc69a8b3315c2325c4468e0317f62fcc1048dfb1a76021c4738619193a25c45b4828f0e9e06cc3fd886b0ef20da404a84c90e62267c0588df3178e2f2c5e68691087625a41fd824f1b1e164428781c3064a0cdc368807110b62ee45de857d01da18a44c6870709ae04e446a87e89be70b5c2ec80b71196248c3e08a8510e630d41888be305462aec6ab83250a6610942628df3069228f43a98df9008537ee104893b16720c7c0dd8e210f3a1b646fe8b330db22b7c64b8c3506220a8c6ab8533098a38f45428873138207ac131877314562a9c6fd84bb1956330c66b8c0517a23044711847118ea30c447186bd008602cc45383591aea01aa66bc349147a15e43a98c75008617b46fb8485114e30b26fdcb591096350c5cd83491bee37ea701cb1b180a049c5678b1914960af423486e9166e2ce434182890b1e19bc5aa8b59063e06ec710879d159a2014507879910c6344c5818ad105a6204c03d8d311a3a07941d28573112e128418083ab137e1fcc69a8ae1192e13947018d3b17da239c1048c9d12e2347c04781750a6a228c1928a33091e0fdc256801306720de470b896917da325c61a87c90546) (ReplayFast.packedGroup 6 0x1d4c3734df58a86132a71ecd5710922b7c0f98add16662b3c58c8a4b09420c042fa822d0fe619bc69a8d0f0b660c7c36c8e3d1bea2de45ed8bdf037636a43ce80491c7231fc0dd8b791b521e740248e3918ea361c12e8c8309a61f14546860901b62b445bf8a4314ce17945e68bc9159e2c6452584a1060205441888e23190210744818dfb041e18744b58e3310360eb44768cd119f623cc1db832502ea37f41324df59aae38f45678b191092292c5668d0f1606201450788cd08ea2b7c0f98add1666128418085f5045a26fc3f9866f1b561a0c144858f057a11a43748685015a1d0c44b8a090756054458d89250b660c7c36c82d71bea34946f18df1016e232c49187c1150a389c59a8b531bda313c1d38b9b069228f424b8579083a26140b288511aae0b546028dff07fa20ac2998209092a2fac2278e0900ad389e18f82d71be2349436c8ad1159a32345aa8d9102222cdc05b88cb12461f045428b9b069228f42bc8e27016e232c49187c1150a0d2451e8d251a562b8464b8e57098a0e9c3a98497008610743c0851b109e138c5b88b6d16e62d9c6228e3496e326cc5b88b6b16ca311471a4e2790a239743168c77098a0e9c24b8e269beb0b5c71e8acf163221245258acd1a1e2c0c4028a0f119a11d456f81f315ba2ccc25083010bea08b44df87f30cde34d46d586830512163c15e84690dd21a143a18a1d07562c6c492831f0db2354c6fa80b71be6232c5a989230f822a146f688509be72b3c58c884914960af423486e9163612841808805141e1d0c34286830512163c56e81f30bea36ac5668d0f1606233423a8adf166608b469a866f0fe626fc71e86d9063e24941d58a1d1aa62e6c1a48acf163221245258adf03e62b7459984a1060217d41168e3d0fe6343c36c8df31a7a113c42881751cba0c94316886f098a38426f9c349159e2c644248a4b15be07cc56e8b3309420c042fa822d0fe61b646f9832510de3844262862d1cba21426f9cc3506922b3c58c884914961a0c144858f15be07cc56e8b3309420c042fa822d0cde2d545ac82bd08d22b443f98685191a38f45668805141e343c58188cd08ea34ac4df8d350e86287449286d902ea0bb40f4844f04ca2fec1ed8be717de37cc698820b136634dc5d583e29bfb2ee41b881d49bff334c68688c91b9537c62ec8df098af211c3c34e35959a25642608c6705ae18e426587370fb604ac30e8b3916662b8464b81bb1cb636a42698d3b12d61f144738a8d194a18244ad8e3518ae036c5e28db514ee09946ff857a9c4f1e04271851a9b2334ac69889dd03fe2dac4d94e59892a2fac2278e291cb137c63ce8df11b22367e6cf8c609ca30aa451b4b699a8a17b4325848509b21d12708c0b71196248c1d38497083a2614708816498d702dc46589230af21b9c20e89851c1a05941018a330656384616a822e9c7f1dcc3d74d539aae0b5c6fa80b71196248c6a98b3516962d4c62783a71c7e2f4c6088c15182e37ec23887d7127610746a286e70c9615e426c8c530e8a2fca71fc349092e10744c2816505aa08bc437832502ea113c69e82af1c7d354e5688c8d16aa2cdc5ac8ae1192e354c59c8bd31822305c6fd8471062224ec20e8c311c461b9c2bc891718ee1ebc24a8773089e28ac0ba8aa7064a1af47088e589aa70d2472b84c51aa52fce24285ec9beb2b342ec879d1bea06ea72bcd5716723014299820917ba125449d844f18da05d46198325043a384402b4e3f9a562b341d38497083a38fc69b89b31c0634c41054e119a7611cc4738cc30165366e6cd89c89be337746ed879d02ea0994481859b01e20dc412a81c1177207526a9c3a7092e107405b8e3f1c06232c49187c1150a28f43a985e300852e0668089329beb31846d48df5064a0edc6cf4df59046147c25f4d9f98c6367c1d64c6399a2318a71fc0b71196248c3e08985150a059451e82d50ea608bc021886f0dca0c9424781750c2608fc227806b17f625f460c4de79ace1d9271ecd57159e212458c8a4b15be07cc56e8b3309420c042fa822d0fe619bc6d582bd08d21ba418f81bb1c421e7471e82d70bb202dc46589230f822a146f38bf717062e6c1a48a3d0af2245c104853312f613141d38497083a38fc16b863909961cdc3ed812b0c3a1b6418f81bb1c421e742ec80b71196248c56689590982319c26987c1150a37d459b8b391cb616bc1d6898900da055424f85811036240a71fce5d10a1379e71e884915be07cc56e8b33159e2c6452584a1060217d411689bf0fe619bc6d58de71aae0c7c0dd8e210f3a0b5c2ec80b71196248c3e08a8515be07cc56e8b33159e2c644248a4b09420c042fa822d1a6a1b645668e3f166a313c1d38b9b069228f424b8579083a18e44c284cb02ca1cdc3ed812b0c3a0b54117832b1466080c71682090a6620ac1fe8d0d1b3138fe61a831f037638843ce82d70bb202dc46589230f822a145668d0f16062b3c4248b191496201450788cd08ea34ac56f81f315ba2ccc25083010bea08b469a86830512163c15e84690dd21a143ba80ad0e86287444b842907560d840a88aad163624942d988630db22b446468b55166e2e6c1a48a3d0af238fc61a8e210f3a176405b88cb12461f045428349147a15e45ac8d191a1e34f436a8a2916e22dac5b28d75188a2e046a94e3f9c7e335c0dd82d71736)) (q (ReplayFast.packedGroup 6 0x1b241db855d064a042c4118251024a147c25f4e599a5a385a6cecd9d18c137ee56f81f315ba2ccc64b85b3188a2c8c30a828909fa08b469a84330602002428885511cbe34c44928863063e1b646878b551bf621544df8e591bb61e4c50785070bb2311c3ce8d3d0376240c71080f11bd2367c0e08255076e0c940ba8dfd13dd311e6308d2b0f26283c283843306020e646234e5985ae2de40dd83111b5235343ce8c751c7201226fdcadd192e2ccc2d98c45164610cc180855f1606343c5678acd08ea31fe25c863d0425311e5998acd0bb21e740dd89031c4236a40788de91b3e272412a83b70006036c19282a90c12208c456851f151a12fc1408d25075a26cc67d8b7316ce27f42f58dc89cbf325c56e8adf0b6607cc6228d31166602dc46589230f822a1472f8c4d0c1e144411689e71645397e64b8add15be16cc0f98c451a62397c1888be1188e24ec05b88cb12461f04542887313822f6c5a183fd01fe1ebc3b98a2b154e13645ef8b3313ce08b430785510c9631fc2388c110691380e1da86e496d32d4c6088c15182e11c43eb8b691275313643989c1166a31345a98c6b0af228f41a48c11182a305c23887d7127622ec3b987cd145624b446b4c4d83d61ebc13180ff189931ae6f184d90e8a12142a88b3518a6353472bc5ed1bad378e2a884670c9622ec61e4e55840628cc72a4c4795be07cc56e8b33192e16cc5918615051213f41168d350a22154469886d91a9a31d46234d3196662d143378e3d964608b430a87ab09f9397e6228b3303e616cc56e8c971cbe36ac2fa84fd06020a2443a861516462d0c59b4e5f9cbe12e431e82129cbf31145998b0303e624942d9831f0db2343c56f8add192e2b445678acd1042310c6f08a0f119a1d0c23a8e270602201c43a8009191a2d5472f8b89176a2edc5ff893b1c7a34c44ee8de3016e232c49187c1150a2ccc69a89e7137e2c8c28885511cae02dc46589230f822a1443989c103d6022c02c8d2b17a6304423883110c9613645538a2b01861dcc3d78263122e15e463586e71a4a10744d98e0d1a7a080c1048a3317d617a46d64e57869228f42bc89170f5e1dcc72b8a2b016e232c49187c1150a28f42bc8917050e0bfc316897b098a0e9c3a9849700861074104831107e6380a6f1c22d09fa0a2430a8b2316862cda71ecc9715ba2b7c713830110ea2ccc71e8b331a6a279c4df8b230a2215446f183491cae37ea71ec22d09fa0a2430a8b2316862cda72fcc9715ba2b7c5998e5f192e2b7456f8821188637845078743143a2ccc5688d3513ce26fc5918433049a144418084690aa2201c43a8009156e323471e8d3117ee0a1c17f80b71196248c3e08a850c5a13141d38e59069228f424b85790ea6107448b80430f5e25ec1048bdd12760c443b983f31c0628aa71ec28705fe38f41a48e45016e232c49187c1150a28f42bc89170f5e2b3431684c5074e351c24b861d0f02146c4bd81bb04122f74271893b06221dcc1f987ef1c5a354c4284e5f845a17d427e8301051221d430a8b2316862cda6dfc4d91877119c32588bb1875362e6d6821d064a118409981129b97334c6e54df39a521df26ffc9d51bfd2dae7108d9e9c6b0ed44f94e4999ae2ef41588235016e232c41a8639083a125c1d386a307fa02dc46588350a8605944ea8dfe9caf35341884dfb816e232c49187c1150a28f42bc89171a5618b44bd84c5074e125c20e8781130a146c0b282d50412138c708886f06560c9451989bd144a1ff442d4e27966617d42198dde98ff391405b88cb12461f045428a3d18ee15e26f1cbcf1c792fde6a683109c071fbc55384d90c9611c47018beb10a225f46fb4e59816e232c49187c1150a21cc4e081eb01162f4c6088c1708e20c4449d864b00b213645538a2b01861dcc3d78263122e31ac428820917ee3962722cd4d0621394e3f788509c7b02dc46589230f822e745cf8bd31822305c23883111276192c26c8aa714561dcc3d789170af231ac373841d0f02383428d83f7064a21a44278ccc988b355c62281bb15be07cc56e8b33159e2c644248a4b09420c042fa822d0fe62de46d4879d009238f46d58e52988b355c71e8adf03e62b745998acf1632212452584a1060217d411687f30cde36ac0a885b3063e343c16b8df1016e232c49187c1150a21cc6228b3516a6313c72383491822305460b84710fae24ec6a2864b09b21d1424285ed18a615e47224c459aae343c18f85b303e62c644248acf14961284180815105ae37c471e8adf15ba2ccc2fa822d0fe619bc69a8dab057a11a437483ab16361b646228acf1632212452586830512163c56f81f315ba2ccc25083010bea08b43378b5515a21fcc15e84690d0a323471e89bf159a343c5818805141e233423a8dab015a1d0c4928d251bc631fc262862d1c4e37e405b88cb12461f046fd8cd7056217f4461851a98ff02dc46589230f8231fc1d380d10bfa230c28d4c45966e311472b84c50c5a14cc72e820917da39244284e579c8e2e6c1a44c45966e0b5c6f88ae1192e311472e8e230692391c2628e5710a1311631684c51c8e2e6c1a44b718a8605926c8c96b102e33e46f5cdeb0af5378e6f18d909be317646f8879d1c4206ea713c3491c47388c1884dfb930a059431a84130a36010c3c08021092d31fe4c281650c6a104c28d80430f02) (q (ReplayFast.packedGroup 6 0x17b4515893b1d46375a712c0b71196248c3e08a85147a15e448b87af0c5a31dc2628bdd0aee0e9c49d84970ee610743f7898510a2059460280571c4a251a74ac551016e232c49187c1150a313474d841d0c7202dc465883504a22fdc31684c51a6a248c3e08a85192e3a541908ea5016e232c74d841d0c7220d412889230f822a1443989c103d6325c5e88bd51c4e098c59b8b39199608244738577127234ec17c8d5300bd3a961a48a3d0af21d4c48b804312f62cdc59c8ccb0412239c2bb89391a76017c437832508c204cc4954e9597ee18b426283a7016e232c49187c1150a3a541a48a3d092e15e420e89170c7226143d7897b106a059412882d504122f7449c893b062208bc3b9832b145628cc553820309b236643258d0b08e130de2628d9f1d2230da698cc15182e1f5c188893b11761dcc2338d309d472a9c6098ea189b21f5c74fc8bb08cd3a762a8828705fe0fcc1884d9f898a2ef431683fd17b2367a724c0b7119620d431c841d092e0e9c262862d1d2239744288c051c9230de6368c369d372fdc31684c5074e1b9c24b85790692245c71387ae9d3333441048939033e264c02f8e979cc60712740c2d507fa30246868e809d2b02dc465892317a62f5471387af122e15e4373841d130a38340b285cd091e030416a8e9389de2f0409b4d5790ce010a730cd2f1cc137762cd8ddc9bb707046ed4df99bf2008261acc350cd531861408c60989f355c6274cd799ae0ac25decbbd0d453a466ab853298fb355c63e4d4f9aae353a747c3591d1b36541604e8b929227f2744c6e5076a08fa743cd57166a313c5cd83491bd210fc7348a85147a313461c860f1b5530e63a98867008530ee2a88c3a9a9b15442088d4d0bda28ac49d8c3911ae304c705ce0b1259356659a8d5898b3355c59a8c5898df28ac55383109c67083c30e84b7075e200c43e84270a92367471982f70f3a17942ec82d71b0e356c6374e8585ae3a0e2ec879c9d0300ac6e54e7f9a02302c68589331b320c1473ec3b50b9939ee4568e7989e6000a5b3cd390e762d9c0fb4e77902e066c2114b718fb61cdc265841316e139d62538a4e9b3f0c446f8c93b07e62fca6f9cae115ba2b3c6d58a2f0bea13f4180828912aa01546f9852e9ccb12446e889cc9bbf0e9c3e08a85179e0d2451e84970ea6107402189850b420592713cc11182e11c4188893b0c961dcc698c4d9188b2a9c5154e119aae2cd462783a7092e107405b88cb124626140b282d518a62da45a58e2d1bfe0ff4415853304122f743ec8a8110de1b94192848f0c26251c60c89f114721dba726c41d1c9938b605b88cb12460e9c24b841d130a059416a8d011c5a25f46858933023a13741928a3301ce0cac3c38e171c221f4c0354e5f8ee624ea733ce671cbe34cc64b8add15be16cc0f98c451a622ccc18f8d0f15c206ec6f4843f1c4e2d1c6ef8c4d150a39a469787f31cdd389e64b8add15be389c18088751a662ccc5708e65192e2b7456f8e27060221d46f88b43166d37c664b8add15be389c18080091a622d54109863d09723784507850703762e6c1a48de9087e39a45428a3d0af2245c3d7878910ea34cc5998b230c2a1444144855109fa0a1c6d582ff1cd60b5c6f885d917662ffc3ce82551276388459b831118da1dcc6cf84c514562b241d38753154e123c24b80430d7a2ad43c0894906ca0c8c6bd851b0166066c66186d31cd939ce0bb8dc89ce337947344e6f958a08b4163860b0289377e5998dde9cdb32e43924e6b98ea35341884e699cd2322c2014e6985ae2de46d4879d191601226ddcdbb016d381e70384609ccf02dc46589230f822a1472f8c9715ba2b7c2d981f3188a34c45998e67189a377e30785111bbd399e64b8add15be389c18088751a662ccc5708e65192e2b7456f8e27060221d46988b331cce02dc46589230f822a1456e86150a220a242a884fd050e36ac17f8b371cd202dc46589230f822a144398c11182e11c4188893b0c9613645538a2b0ee61ebc48b857911c61b9c021841d130a104c0b24e698692391c51e84c50af218b46368d4d1bad399e5918b43166d399669787f3045a051423482c7158a332c59b4e0b8fae22ec3e64e5f992e2b7456f85b303e631145998ae11cbe34bc3f9822d0bea051427e830108d20a2443a82c70c2a2c8c5a18b371cc32d1c5a580049cc703346fdc1530779397e62281f30b66218c18f86d91a1e397c6fd8b4d168e2cd464b8add15be34c45998e63169a2d2c5a38b3315be2b7464b824d0c2a1444234828918d631341ea84fd150a32ac1168cad1a6a398456685d90f3a06ec6d48e211b3e0edc192851f1046382c42784be9cc30b5c5bc81bb1b5238e4024879c9cc72c8c4f3822d028a183c2348de3189a0f5426c8a8519561d1465684851cc617643ce81bb1bd236a4710843f1b3e100c00186c90552157428f88ad0b62027413a8e609cc70b5c5bc8bdb17be2f840dd83fd041224ec6d48b9b0bda1e741a4897b1cc601226fdcdfb1686325c56e8adf0b6607cc6228e27060221d459b4e6381fe1b244e0855d065e16c438c809e9cc3333c0b24d539ae621ba716cd010f8226145428165147a38ec68587530b9a010c247897d060a24ca72ac6c90aba16c42bc8a3d150a09d40b28e551c7537f624b841c988f37a46d48e211b3a10fc1d6840318c6) (ReplayFast.packedGroup 6 0x3c1673281ba988f183c1164f0383761e7478181bb0f3a2dac1db8325104636a47108acd188e147c18684be988f06ec71983ad0f3a38845b583b7064a05d45cd8da91bd209545288d4b1dfa323c57a8b330c1e08b469a8ac9091e251c55a8765146613743098abb16f233ec5a98b25188e2f8c74687c1150a37b460c8851071a0abc2078d4301223722781cc4d150a1f046234ef396d60edc19288231b5238846f4843f1abe1b24779855c988f36a45bc82d7159a311a779c10b1de60942780cde9087e357c364855d02163bdc1284eff978a3be277ecbfb17fe18ba746cc0f17c62ccc6808d0912663be46e74ef3959a049428f84be9a972ee448180f106e2376c0ea4efb83762c945668e33075a334467d8efb1de2352c5ef8939033e264c16b82c10bb20edc3ce83251b52208c7794d4b97360d246f4843f1abe1b242ae85b1013e1c6419789c103d6352c57a8c8f1666183c1168d351ded352e2a88e9d0fde352c13182089df737a421f8d5f0d92157471983ad19f633445cd8349159a094408587c1150a28f42bc89171df62e6c1a48de9087e357c71983ad19f617846218cd1164a20842d782c115920ef424789bb156a251c066805706b220b46a18ef51d1a29446f48b3305ae176412a8dc9178a34842f588e49df7214472e8c7512f60b5c10485d9033e264c3ce82c11b520edc18683251046147c25f4d779a02372473b8d431aed3be669085eb11c93bde71983ad19f617846218cd110423bdc5e38bc917963a4c3688a25064a28cc230876509aa24644794ef7959a0b5c2ec879d1c4236a45b58125076e0c94411851f097d3bd65e38bc90ef53bce28f84be9baf19e46eb4ef19d962142777c51f097d39965cd83491bd210fc6af86c90aba16c404f8719065e27040f5808b0aa239945fc893b00b2301442880c306222a9c6058d489ccb1b242ae85b1013e1c6419789c103d638cc1d68cfb1d3a154474682511d9621443f78ee1150a09d46a587af04c6245c10488e317be39940cf82d705aa17640b2879d0642355c74b4d4b94e61dcc061893b1a960c42746c6c90aba33442a88bf702161f045428a3d1dc215e44288c770b5e12547464eed980a2142746ce8d1b593a8e74e8485082217b4515893b1d460c42775cd2f077d30f61438c311a8a30f276fcb35189e0e9c37384970af20d245b48c529c33214433c8e1904123a444158edf07f93ba659a80b71196248c3e08a8518a615e451e8b9b06913b9e6978ac49dcb219c02183211da93b8e42888cb12461f045428ebb17360d2451e8c770af13b7e3478eac9dc315445fb8e9d10e627040f5808b0fde3b846088c1708e20c4449d864b00b2136476f4ee1869228f42bc8e5f922e31dc3d78bdd1cbd3b7e55380c29dbb15c40e94edb8a42205a76cc7370fb604ac16b8dd7978e2f245e58e931bae135276bc6b3106a1cdc31c87db083a04ac64082d69dab25340b24ea7875a3a9c7654ed398ce13044ac8bad152212fa768c325146626f45128e9317163b3e5fe8d290ff93b367118349092e313c1d34e6599a224e44c9819f1cca1dea765ccd10cf216bc74680569d8b3b144284ec998ea15e2763c62d098a02dc46589230f822a145cd8349147a1d4c43380429d4f32b467a8ea69c9b393416b4ec597aa2f4433c811308c20c94368821d1d2625fc02b4ec381a2335c1d38349098a388c3164ec18c7220d41284df198661af461884710622303c6f84bf397e624ea75fca77136e151a75ec5471b1b363433e4ebb8aee386275cc903103616026f5c0b308e230c435e4d919a422f146c88c3108e224cc6718dea9caf10445158745154e121472b4eb79a6e250c42587d69d6b01ac1f88a8a9d2f38846d48d9d024a0eb402f8cd11d2d3ace3eb8c1317c5364635e80b3120636440784ea5966629bc02b8d4314ee16bc2118ea5075939ce59980c1128e3a4c53780571796350c53b85af05ae108c1d6812b1d4b3a9440b4dcb9a0a1cd46e54ead919219e47568dac9aa702dc46589230f822a141a48a3d0af2323c57a8b330c1e08b469a8a51164a3abc41a82511aa63abc26587370fb602dc46589230f822a1451e8579166619e470c8c7704123a4426283a7092e10744c28e0d02ca123c16a80c1128e3a4c537805717962ff46a185af05ae24ec1d6812b0bda3674242896b1ce60bfc1f983109aa7214472e862d18ea31dc2628939074e125c20e89851c1a059424782d501820a0c117886f06560c94519886901ce080c6a94e73986239cc2384eb18f4233aa70cc9390fb2386402f4eaf99ae08d431c8543083a059424b82d5074e13143168e911cba082442884950fb2015c756ce1b1501383605b88cb124626140b282d50dca203c2e6822f1c1a174c72c4eab81823aa6701822e9d4f181440b4d538aee3a4c71d8b8b172a34b470b8ccd08de0c5c4954ea592d636726ebcd730da1389605b88cb1246261470681650b9a0b5424780c11d25373e6a18dc89c930c3402f4e959a6a3a545a78b51054a2d7c74e84850aa20a1c17f80b71196248c3e08a85192e392405b88cb12461f045428873138207ac0458bd117a62f5460a8c170fae0c4449d88bb00b2119c26c8aa71456030c3b987af122e15e4373841d0c72383441a83f704a20c9442884611b9d39261a48a3d0af239241288b371672239c69d8e250822))))) (q (q (q (ReplayFast.packedGroup 6 0x206c1b888ed03a9354e3f98e691ca938660dd8da908ba0c7c0dd8e33075a2dac564848f156a0edc1928abb017205d44118a511a96388467d8efd1d860c7c0dd8e33075a2dac1db832502ea38845cd8a511a963bf4564848f156a1d9451984dd0c262aec05c88231b52323c57a8b330c1e08b469a8e671a221e3c4c3851119f61b6464b8acd1c320c7c0dd8e33075a2dac1db832502ea38845cd8a511a963bf4564848f156a1d9451984dd0c262aec05c88231b52323c57a8b330c1e08b469a8cfb159a2d647464e1996aa0024180815704d6386400f8dab16462c643178b331dfe3a3440b8dc91846354c3024e19837638cc1d68b6b1592123c55a8cfb1c313b0e0dd8da916f22b3448180f10a3e3bfc6ed84bf102e04341f68b5503aa07442ee846917ea1ba45f18b39166d3b1e180800916a9354e23c87b89dcb245c2bc4e199a962ccc77f8dc9052a1832746cb791666147c77f8903097e205c07886051bb632c40ea85dd17ea30645f18c071d19363e1f68d8e9dd3215c0ea4ee38bc23444599878f0c1e3a564c381e7045935ae2f08d6a9e0b047c5914d0f9a4226dc4724e679cce178462188211336212442a81f30b66343c18f86d915ea323c5998c971e0a399c2f08c431042266c2aa885503e624942d98d0f063e1b6457a8c8f16663a547718b5116822d8411685f5060221d459b4ee3964a3b8c05b88cb12461f046478b33150a313457a860f045a2cd462783a7016e232c49187c1150a2d4c6f68ee916d20d2451e84970af21d4c20e8639130a20d41288ee51c313b8e0dd80b71196248c3e08a851dc62bd46478b330c1e29441168d53016e3b1c4658e230692397469a8ec3046a060c5928acd10a23be476b82510cf23b6426586390a86107424b83a7098a3a4476a832102ca058c10489390fb21dec70d8dac9dab132c31c841d092e37e443380429df3232c49187c1150a388c1a48a3d1d8608d44338ef91daa397442886790c3a2c9459984c51d22082449c87d91b5a08744a38325091e208c2308ac912562dac4b589031036160424f815500da3b4c26989891d4d3b561d38753092e010c20e8321130a3b5277cc34904a220d431c8543083a125c6fc8043064225340b24ec7816e232c491862d098a0e9c763832117360d2424b841d130a25340b24d539736323c57a8b330c1e08b46a98321016e232c49187c1150a0d2451e85791a6a29445928ef9167237dc7628e5d1cae214433c8ebb04123a4426283a70ea6125c021841d0f0218e426587370fb63a5c2d783e5075a37c40598ea502560b5c5e38bc91d5239ca752cd9d16663a944b5813b0552181c75f8dc9102e11e43024e979cba214475d867917ee35146478af51666183c1168d351596294456680571d2e08742f4894702760c94519848f05522aec26e86e5001a181c02f8bc9024a174c16b8eb312b2146c09584c118ce134c3e28a8d0c12036c4e48d911a8601ac4698d8a9b2325ac5fb8d451666372453b8d911d6a1b4c75b4ec58af2245c3d78b330c5a31dc2628bdd0ea624ec18880430ee63aec42887ef07e60bfc6198287186235142388c0d1a021f5c4818ec5033e195c1d680b31c3e39dc6908537136e33dc75e4ec5927215dc02f886f064a1184099892a9bef0d2405b88cb04a220d431c841d092e0e9c6fc84c5008618b47488e5d041221445ee87d9127631b417f8c3108e225f46fb4ef9964a1ef4137830110ea2cda771c5511dc23b8c69980b717ee2bd46478b331df2232c74d841d0c7220d41288923130a2fdc31684c50f822c945428d351d8a0d2451e87531dc93be611685f512a20c045078009099a2d545b38ec69dc702dc46589230f822a1477085511d36107431c883504a22fdc5928ee29d2b2bd464b8b330b66399c2f08c431042212459185110aa20a1c17f8c8f03e6185414484fd045a09342348ab708660c0443a88551a1e1b645708e951df22d3c5a880c7054a36ec48b87af1a620d2461b8e469df32b8436c8d0f0b6607cc73385e11886208442a8af5192e2ccc4248b230a2210cc1808875049a11a455b8c8f0c2a0a2427e822d1d2a154400480b71196248c3e08a85189a2fdc5aa8e9b0c5a10743c084c5130a2e6c1a48a3d0ea63be4190886700853be636c8d33191e07cc57a8b330c2a0a2427e822d1a6a0f443c98a0f099a10cc1808a11100e1b1c73385e11886208442a892515a22b341cf8c8d02ca34e431a851b01ea2a7c5b188451a4a175a782cb9b06923c145a78b511df22d4457a8c8f16662d045b0822d0bea0c0443a8b369df32c8c3c986150a22283c1448ea30a0e13f41168d35054a2d740dd8de91c6610fc1d68d5f19f63be42ec82d7178e2f245e68c751caa15e47384ef99bd22ccc3ce825516d637245648bc5091e2ad46a58ef89e0b2e6c1a48af5191e2ccc7828efb037637a421f8d5f0d9215742d8809f0e320cbc4e08f030bb20b5c5f08c591ab224ec2bc85ed147a121454287450f8213647808de31a6a311a782cb9b06922bd46478b33192e2b3459184330c2a144418082890d8e284444984fd045a3c145a48b4b16a631346f18a8509b21f043a284851a9a06ec6f4843f1abe1b242ae85b10216027c128871900c60cbc4e08d5905ae17643ce8e211b522dac09283b70bae0c9441184bf1a26298c28d8d75126208445818d370c41) (ReplayFast.packedGroup 6 0x357c364855d17360d247818bc917962f8463a8579147a2a143e0810b04a220ec26a8c2b18313c0e0dd8e33075a33ec66888f300060aa44568ac9091e2ad41db83250c2602e40ba882310d22d445a78ea30c5a13142a882871bd23b5421f8d5f17362bd46478acd05ae33342ec879d06922ccc48180f10a3e376c25f8f030f822a1451e85790ea6245c3d78e8b045a254450785070f12352c5ab8b511dfa3bfc49d88170ee628ac6c78ee903aa33642ee8273013a0c4460c8d3f129234cc553811900861af405985ab198239b2745c753018e010c61c8e8a9def38640dd831f1c660eb47338acd1bc23bdc2d383df1232388432482850f3a25642ec84c105ae319c5e38bc917962f3426987c5151a182406d8d831aa53bde7338de11c322e6c1a481bb1bd210fc6af86c90aba0c7c71983ad19f6334447983b7064a21a477b855108ba18fc666825102161f045428a3d189a39ac2bc4ef7863e06ec71983ad19f6334447983b7064a118441188691c3215445cd83491bd210fc6af86c90aba16c404f8719065e27045668ef7105a2ec47328bc917962f842df893b04a23bbc0858e6b1ca9399643181bb17362eac18f8e33075a33ec66888f300060aa44568ba504e6333c4fe8de91daa0edc192882310d238642a8843f1abe0d2457a8c8f16662b3416b8ccd0bb212fc3ce8f031a961f042838a85141e28f462689511d362fdc116841d0c5a261426281650ea60c8443380429def0c7c0dd8e33075a33ec66888f3076e0c940ba8efd1276208c4348e191bd22e6c1a4843f1abe1b242ae85b1013e1c6419789c115ea323c5998acd1dde3bdc2838a0f12a208b40dd831f0db2399277bcb33063e06ec71983ad19f633444798ac9091e2ad477f8de91daa205c25c863d1c321b6457a8c8f1dee31740dd8e33075a33ec66888f3076e0c940ba8efd1592123c55a8765146613743098abb0172208c43485511bd210fc6af8b9b069234d47808d3516662e6c77f81bb1bd23b546c78903069210fc6af86c90aba16c404f8719065e27040f5808b1276016418e82d7199a176428f879d01e2376c0ea85dd06220e6c76181bb1bd23b5477f8817166637243028e8d08f22d6408c8c3b108202ca62ec22d0bea25441808a0f001214345aa810d1b920e14109860c9def06ec18f8e191cce1b646888af5191e2ccc4c38a87141e2544732822c9b0715446358e6a9aa737a476a843f1abe1b242ae831f1c660eb467d8b9b0692083c30e86d915ea323c5998579147a2a143e0810b04a2354c1168951141e141c76c8d8303a5354e6f4843f1abe1b242ae8b9b069215e451e8a850f82042c1288d351aa63bda6f0cd1115ea323c5998c97159e208462185e11bc2317425083010e3617d474a4de18bc234445998de1141e2a1c4c381e70b4a38f272ac7c10af237926accd5906222a9c1048a2b1df31dcc1314f038d921574085812504a13bbe364855d189a378c54284d90f821d14085848504a217b46ac8ccd024a3bba780cbc717922f347358579147a2a143e08d531e013a360dd8de91daa2e6c56682d7199a17643ce8e8c9c3306ec6f48ed5063e38cc1d68cfb087e357c5cd8e670db22bd46478b33192e183c2888a511dc608b462188211c322d845ae8b23023e37240c28f030b4e2464710879d0bb20b5c5e38bc91796320420e8ef91dfd3c0e0c281bb1c660eb467d8cd111e62b242478ab51dfd38667338d1115ea1e3c4c38a510a22183c18f81bb1c660eb44318cfb19a2083c30e86d91c321e742ec82d71b0e097464184d30f8a2a3430480db17723c0c2d388f3076e2b240018325091e0aa405c8ab5115a3b645d18ba91a3a215c66c82729e072e6c107861d1b0e097464184d30f8a2a3430480db1772320420e8bcb17922f1c6478af5166608b471983ad19f637a421f8d5f1e062f345e48bc7191e2bd4599822d1a6a37a421f8d5f17360d2462c8579147a2a143e08f010fe63a1c72a4f039e0624641428ef91db13c0e71983ad19f633444798003055222b4564848f156a1d945198a25076e0c9405c8d8704ba320c26987c5151a182406d8c8f15ea2ccc1168b9b069237a421f8d5f0d9215742d8809f0e320cbc107861d192e2f2c5e38d351206206c77f88ed1e06047c591801f1d253c0e40b8dc90c0a0a5423c8cb103aa224442b8cd904e602744a4804311c631d472b8df10dbe02ca70cc1bb1b521174647833b192e2ccc70c8b4d168e32ac61e8b35063e218c0dd8e33075a2dac00182a9115a2b242478ab50eca28cc26e83b7064a184c05c8175173629446a58da91c422bd4307822d1a6a144467d83491dfa3c0c08f8b23164a3bcc3e08a85147a15e46298e570d7a240c078851f1dfe376c40b83ed19723ba40ea80b319aa336466d85dd0232027460c895f12653c0e5cd81bb063e38cc1d68b6b076e0c940ba8e2114a2352c77e8c8f0676325c5998b4d168e32ac564848f156a1d9451984dd0c262aec05c88231b522de416b85d915ea183c1168d350a2233ec5668f0316462c64317890301e2147c77f8e8d1bb6205c6138cb10bba0752769c7c102153b56107896b04aa36a42ec8b7905ad3b66599890310363bfc4768d8f03a93be669a86c90aba0ea43aa8ab5064a28cc2478461144a1b9426a825102162614117894d02ca1fcc7494d8f9b1e205a5dccbb91206)) (q (ReplayFast.packedGroup 6 0x2cac4c38a0b1d32397477888510a863b640b24dc790a233444c982911b8e23ca6d7cedf0fae304c1888daf12753b365ac80b31dbe2ccc766884b19860c1c0378b3b16453b66668894d0b5e0b041de89bb019a0b545404e99922e02dc46589230c5a25ec26283a7092e107431c8985106a0594128894d1d31360e70c80b71196248c3e08a850af228f45cd83489c93067c7244d5f982e24ec2f68d5f090931365a88c4c9c2b127c70a83ac9c4724ec2f684851abe0d2424b841d0c72132c39b87db025625ac22488171c463bfc3098bab064a260c4fe4e71930637be1f080b89abf30546af4e238f52010c2248e230692125c20e863909961cdc3ed812b12d635e440b8c19178a38e6228867c9de3386405b88cb106a183c3c78e67063e344457a8dab0bc2310c4108b2b130e282c4288251180a3bc26acc51b000a129c5624c79999e25343584d5f9c462d3c5a887d7062235145b4c3f3050e0bfa711cb691c4535ee6128c18988b245c4bd87af04122f7449d8311188a1dca76ac4c51d220822635ce57127617b42428de9058631ac74e4de99cc22b146f88cc5016538ce6648ac49aaf344457a898f1b56261c4a88617150d386618f8e191a2e11246ab85d905ae06ec71983ad1bd23b5440b8cf519a235ec55a848f15920b043728bc9178e01243d48b9b06921b646af8c751cba16bc4284d5f8d9215742d8809f0e320cbc471804310ce08ba6bdc817178a35ea6abc79d037637a47198e211daa0eb440b8c6319ea2f14564848f156a06144724e19863e1b640dd8e1916562cc44108c430bc2355c6f48ed5102e2f8449d8b9b069237a421f8d5f0d9215742d8809f0e320cbc4e08bdf18f21dcc6ac84d917922f1c71983ad19f638e43078de31d3a1fbc42881851dfe2ad42d7848f0dca1dea71cce33075a33ec66881851dfe2ad42478ac905822bd46478b33045a34d43f98e3918ea39742d788509aaf06ec6f48ed5102e38cc1d68cfb05ae17643ce8b6b1592123c55a81851dfd38660dd8e191bde355a63ccc7903d538e66f4843f1abe2e6c1a485791ce238e26f7cb7516fa37ba70ccb7716fe37be7428da89aaf06ec566831f1c660eb46ab864912b2130463384d30f8a2a3430480db1c421e742ec82d71bde0a1468c8e191cce37841ef8b9b069237a421f8d5f0d9215742d8809f0e320cbc4e08d5909b22f8449d8e671bc22f245e38ed5063e38cc1d68cfb041e187436c8d1115ea323c5998903103623b40ea8d8317962f1c67d8d1116661e3c3078a51130e08b476c81171a6a1d545198a251d25360e6f18e9d090a360c2f68c7511c639a41168951141e2a1c28389871db2282c55a8043091e219c372822e9cd337a421f8d5f17360d242bc8a3d150a34d41528e691c71360e364855d0b62027c38c832f138235642a882870d7a13646f18e9d0c962f8449d8bcb17922f1c36c8d831876238c2388d011aa6045c5058043097a219c7558e929aa7399c6f082f5028e33ec668831f15c2344457a8c97130e354c38d8a87156a0c04507848f0b5214943ab8ac903da0b0458d8d3b0b5e248442880b30fde32d4513877312e21ebc64e80ff11ce0ff26abcd571a960c7c0dd8e33075a33ec66888f3076e0c94434845d1999352e6ab8d4a97731364233864b117630fa6accbe112762f7c0f58745090a17b46ac4d579cce37840dd831f1c660eb467d8cd111e61d945198a251c322bd46478d5717962f1c6888b330f1e183c4c3822d022e34d47494d579aae316463a8d83169e3a8a6abc1bb1b0e097464184d30f8a2a3430480db17922f1c18f8e33075a218c67d8cd111e60ef44dd80cd00060aa44568ac9091e2ad41db8325017238645cd83491bd210fc6af86c90aba16c404f8719065e399c36c8d1115ea238c6ab8de9087e357c5cd83490af228f454286c90aba16c404f8719065e238c76a820f0c3a2bd46478b33150e107c507828912a20cc41168bb91db2347444888571dee3364021809d064239a26abc9871416355c1174d4b9cce378416b85d90f3a0c7c0dd8e33075a218c67d8cd111e60edc1928869199a000c15488ad1592123c55a876514661e6c2a78abb017205d44118e191bd23b5421f8d5f0d9215742d88b9b0692344457a8c8f16662b3448180f10a3e376c25f8d4b0a0e0cc45288a0f0512254420f822d130e282c61382a5169e2d44751862d098a3a2c7814c2786921b242ae85b1013e1c6419785510a3e000c15488ad061a3bdc02188e318d62fdc63b4d4b99f633445998d4b1dfa3bfc6c78ee903aa336466d85dd013a34fc5fa8a1517c62ce401586df020a01fc0c78bb7184d354e6f08d2b1a222bd45998acf130e1c6c543841f0602283c1448955073225441988d8f1a1e010c6d5881f0fd634a41184f03947a2a1413a8e6902ca333c04e4ef79292219c4fe4c27984e18ba70cc1bb063e38cc1d68e67159a386477b8b4f16a23a8c6f08f030b4e0f7c48c8e2113261924142879d12b217642608c7705ae319c5e38bc917962f3426987c5151a18246a980da9e07386477b8b51169e3a8c5cd8349037637a421f8d5f0d92157418f8e33075a33ec66888f3076e0c944348f0308ba333463a8579147a2a143e0810b0c7e0942781c31f037638cc1d6886319f6334447983b7064a184c2308e671dee378470c8b51169e3a8c5ab8de9087e) (ReplayFast.packedGroup 6 0x248c3e08a85147a06ec43186d9159a3b4472e8e57120634944818e5d1c3202dc46589230f822a141a48a3d03762c0c5668d33129a29ec36f8867008637e43a98497189e10743c08639130a146c265883502ca1cdc15287db1be22fdc0598d45198a36e416b812b0c3a206c2c0849f02aa01b44c484d318ce13044ac85eb030a383428f845d07520c941ad81a7114234dc4288c05182e1f5c32f86d31a56214412886791b1a04ec154800d1c19349676684d3131201b40aa849f0b02206c30e8e6d00863afc4284ed19a6a02dc46589230f822a141a48a3d0c5a397c2628753008626dc4338ebd1da20a942388c3105fe37b475f88509da302dc46589230c5a13141d38497083a261463a8165173e0b5463c8d2b13063b440c04e319d4618b46a384c50c3a1d4c02188671d9a134c4c48e3100d92d9616a8c79150239444564e2597962f34640841d1c49354e6a7847118620bfc1f98d5305ae04ac3ed8737099618e420e84971dbe0e9c6a584c49aa731641884e6d9bf21d4c24b8db91c993b3663384c112b217ac706851f078627f44dd836e9b7313147488db89c1b061477f4d8d90a229bc6d68d431a7601ba75fc9b71a422f1453b8d8d1d7d37b63f783f306222d4c6f64df38692360c70c80b71196248c3e08a851cce218c36c8ae115ea323c5998acd1a7237cc1a481bb063e39a41d68d831c32399c43186d91a222bd46478b330f1e183c28883b9159608b46d58d35018e0c842f08c4310422cac4c38a0b052a02ec2ef8b9f1cba395c4818e0d016e178462188210692335c11a8c61151a182406d88cb12462bd464b8acd129a29ec36f81650a8626142658835083a17f439b825119023b7c28d87db05ae37c474d812b0166351430e8daf10361b4c2c088ed1d9a127c68f82f502aa0754036898909a6319c260895908023bfc31f812506f60f0c25f89bb0105383642880b71196383420e8497074e13147488eae9c1b02dc46589230c72261441a816504a219e47068c0505aa123c060894702ba3a4c5378bfd012205dc60c4df38aa2313474e8ea3050e311431686bd09b21314233864b074e22ec24b841d0c72261441a8e6f1be634d4063832108e205946858d99040628cc0c085eb18f137ce11685f512a20c0450786c707322a1c2668e5f0fde2f4c6ab898f163a37cc4288d2b180a39b45a78b67103e354c018816516ca265c2418d25041539b660b87d69aa711c434d847102ee39fa60bcd21178a151404882af0af629bc722cdc300192f4e48b897b1a22178462188211656261c505825110a230145e94eaf90a230145e982511d5e20d25e9c8511d760822698cc7315692e7e05b88cb124618b463a84c5074e125c20e8639130a20d40b2825105aa2534706848f01823a4c5c58b95150208bc5f58c76972b333c437832b146e0c9451982a910d2039c10188ad1c7602745ca8d2d199a298c70b4b9d929a333c1db876500060ef41928a33055226ec0738203115a033471d809d045e34b40cc8e169cd3360c48b87af1c3202dc46589230f822a1418f86d915ea323c5998e69173a2e7c6af8d310c1e2f4c1168e45182e02da734cd831c3202dc46589230f822a1418f8e691d46360c6478af5063e38641a48d531cd2397405b8b330c1e08b473688cb12461f045428349147a219c4a680431bf21d4c24b84c5083a3a444c28165054a313c78184c51d2239745fb8d451cb62b242478947076e0c943098b5904122f740cf8c1910a2302c0bb83589cb71f5c6068c1308e224ec61882ff1a9539b66478af51666183c1168d350692386405b88cb12461f045428a3d10c60c7c36c8e6d1666183c1168d3519a217843f988510b5e30141608ac9077a123c4dd823f128e033475f8dad1d6a3bd402f804317e237e46fe8e5a9cdb310c4108e6d00861d4c2628e911b8e03344dd83bd1e05391663a8cd116360b041db83bd064a26ec43480cd199a392463b4c179196248c48b87af1abe18b441584c5182e24ec3b98c1117aa2f3c6688b1b129a219c16080430eca2b243a98a33091e1b9c5128947083a26140b282a50fe611c461882ff1d261a3c63b83fd166a0c441f987ef1c4f2144602849500ad34c62a88c4d1a622d3c7134bd39abe18b426283a701a208d46c189170f5e305c49d877318222f545e98bcf1c320c7c36c8af5191e2ccc307822d1b56031c190847118620bfc7228165129a389420e8edf06220fcc3f78ed910a139166478af51666183c11680c71c3202dc46589230a862614778841d0fde3b7c1f983109d4715446268ea3169e39126e3c209033e017c5f88851180a371a75ac02b1a1f1a3c5404e6d978a26dc7368c6307be343c55a83c3091e26ec2a0895d13fa2eb475a4e6d936e2f145648003091e0aa455a88ad1a1e2eac4fe4f0398c6309e4c98208989f2cd46274d4b98da367a64ec76514661e6c1db83250c2633441fe8bd9005630243478c191a1201fa734cc751cd13af66908bc50a6e12f475e4b1b833e31da755cc63132631da6a9cd831c3202dc46589230f822a1474c8551189a30ec6c18c75063e39a261dcea3169e2fda734cb971732061477f83a9156a0c942478869159233343248c629cdf2ccc69986df129a02cc0b28cc5064239ba74cccd7046a3864733831f0db2344457a8c8f16661e3c307822d1b560c842f08c431042))) (q (q (ReplayFast.packedGroup 6 0x2fdc6a28c5b0fae38844b58d4f0bda12146a98c0b1d1f334442885af12fa3a3a5b5cda916d6000c15488ad1aad38866688817021a37244288d43180a16bc7474c5b981a304c2388c5b0621314e3e08a85069228f43a98db9189e39b46478af51666183c1168d35159a1b7c6fe82a51be202cc6628c5312d636a47108b6b16ea0edc3b283251466208c4de8a2508ba147c25f8105024a3b3c7494c5394a20cec6478b33192e2b4440b8d8f19721814655810d19362d5438681d10c161dd2757cbd31c3202dc46589230f822a141a48a3d0c5a351c26287531d5e34d46c18c53188a136470c80b71196248c1a4862d098a0e9c24b841d130a2f4c3e08a85147a1d4c0218d471be606ec7338863063e1b6457a8c8f1cbe19bc3f9821302ca0b545ce8e991dc61544770864b08e239fc4be88509cbf2f4c70c80b71196248c3e08a85069228f431684c50ea6010c69a8d8318a6311426c846710ce351c30e8e5f0376218c18f86d916062b3462685e1188620845958bd31c3202dc46589230f822a141a48a3d0c5a13143a980431a6a360c6298c4510ce351c30e8e5f1be606ec431831f0db22ccc5668a511c220a947378b2b122e25ec5998eab0eca0ef451989bb09ba03346e38c771bda392417f8c331b520a1c618896b1a8a11c440b8c0d18161f5c0868d769cdf0eb46ce896b1cde37b443388511b5611c46188c051666136435e864b1a8a3bc43eb89f1055e29bc09d82a90c0e01ac5d385469c231784621882116562bd45288bd31c3202dc46589230f822a141a4862d098a0e9c24b841d1a6a26146a38d831cbe37cc431831f0db22ccc64b816505aa2e7475583ad1b3a25ac782839f1c22205c2f08c43104234d4599839f1bda1d2417f8301186230f4004847116aa39fc0868dce9c231d2418088070012214440b80b71196248c31684c5074e125c20e898502ca0b543e08a85147a1d4c021886716662b446028e11188a32345aa8e2d021a11c473b8c310d7a02cc1f28d071b99313674e88bb0fde313448b897b1d560ef44dd80cd1b8d31361d68c4d169e1f5c481881b0b02127c0aa806d1312134c63384c112b2252422e851f1d1601942768dae9d5f360c72f8c53191e2bd4599822d0c1e3a743f78c4509b21544325814508d20b1c2fa8301100e010c30e862d098a386405b88cb12460c7c5708eaf191e2b4425e8dde9d5f3abc1d6804308ce22ec4338c4d169e1f5c4288c0513e20abc537813b0552252430385469aaf147c77b4eaf96363aac564848f128e389c63b4dc59b8a23c274ccb31102e25ac5b54c4d8aa2192c02181bb10c62b342388dab10a136be45089831d370f841ad4c53966a314a778cc05102e04346e48e771a8602cc1f28359128e123c37288f100be12a45fa8c769b57219c4be89031036160424f815500da26242698c67098225644a4851f0a8e383c77b4e6f902e0bfc6198287186235142388c0d18161f5c0868d771b9239dc26e8d43016628cc681858501c2195c63b4f0594a214445ae8b611e0a37225e9c3491be6360c70c80b71196248c3e08a851cce218c18f86d91a222bd46478b3317a60d2466b82351be6360c70c80b71196248c3e08a85063e2b8457a8c8f1666253436f8e6f1cba395c751860f14a208b46d580c7064217840b28c430a86261441084cb1de210745958737075a320476f8e9b0fb6367416b8df11a8a04ac0598daf12d639dc08688169cdf25343e08a85166618b426283a7092e10744c28e6f02ca0c84116860f0aa2313414386bd18892f4e5e98ea30f1e183c1168dab1a6a031c19085e118862084595898714160a547128e99075a39741a489231d5e39744288c05191e2bd459989230f822a14751860f045a34d452889030692335c11a818303762b3416a8d571a9e31f476b85ed04a212147568ebb1aa6342c5f18d9915760f841fb4d57999e3184546860901b63674599861d12d6206c6c78dc90b0223b40ea8d1f093e0554036898909a6319c26089591732117428f837b172a02741178a8113060c34464832502ea2aec77e8be29d5f05944c2841d092e0e9c2628e911d5d2f4e6f98d830376386405b88cb12461f045428e67063e1b6457a8c8f166618b472f8d47098a0e9c24b841d0c7220d45e98e19016e18b426283a7092e10744658923130a360c3e08a8510c634d4063832102ca333c6ab8a2f0bc2310c4108b2b064234d470c8e6710c61b646888af50f1e261c5058b9e9aaf15446268c4509b2192c2388d0b1b32080c519818118f22e8404e4bd3845a25443078a0f189a3a7454387ef17a6355c598881712d636741d68b6b16362b2424789471c4e31da6f9cb9b1be6386405b88cb12461f045428349063e39a41d68e311cea397475189031c3202dc4658923191e2bd4599860f045a1fcc6fe8d350f822a1451e81bb10c62b344288ebf008639b430e881b0b02127c0aa806d1312134c7664e759be6386405b88cb12461f045428349147a0c7c73483ad0376218c566862d1a8e131430e87530086219c76684d3131201b40aa849f0b02206c4814dfd929a219c0b28043130a37e46fe4ddf9bbe16842388cc9158a00146968e749c6337cc70c80b71196248c3e08a85069228f418f8e69075a06ec4318acd1c62360c18f8e69075a37cc57a8c8f1666183c1dc822d1a6a0d2470c80b71196) (ReplayFast.packedGroup 6 0x30646a78bec9d9b0eb46ce898912d6134c76688169c8f067c45c89cc97db205c4b58da917da000c154851f115a27f26fecd331bfa25347194db9891e2b24160819f0411354e2628e9117ba08226a7cbc50cfa053c4724d7b973638641a48d7b1b061ea405b88cb12461f045428a3d1cda010c2bc8d471a9e17b42428d531816240c64484491b72205c290881b0b02127c0aa806d1cba06ec431831f16d6391c26989891d1e0eb2723ce190692335c11a8d7b1b061ea405b88cb12461f045428a3d1cda010c2bc8d471a9e17b42428d53097a323c5708b111c8e395c63e8d1710c62b346338c83098209744ac851f1b0e27f416b81810a8204ac519848f0fb6080c55a823f0e6e388c2a38a8b09960e9c1348c1b0bc618e42a18c4f1b3217f40b28df10a3631ac2a980b29b73323c5708e191b062c443d483491af6391c05b88cb12461f045428a3d0af2351c6a785ed090a354c73680431a2e3af25b8cbc7179208ba723c0b71196248c3e08a85147a39b40218d4718fa15e466b82351a6613e42098c6b1c8e2dc46dc812b05ad2fb66ce83ad19a20b046318bed1da936b61928abb17c535ee30e8e19016e232c49187c1150a0d245668ae1063e218c0dd8d831af6240c40d8581093e05540368ea305861ea45888449191e36b470c80b71196248c3e08a85069228f45668ae1063e218c0dd8d831af63a8c16187a91622112468b8c8f193a0c7c43181bb1b06112463681bb1c322b3418f88631b0635ec72e84491a2e2f14621867d14ee2142636c81712d62daa64ec0430ea613145de8c4f18b63a446688e5d193a08245ee819f12760b046368ac900060bfc24782a918622ad445684711bd22f1433e817710a137a640b896b1b52147c6f489fc9b5b0eb46ce898912d6134c40b8de91d9932766688c9d07fa00ac1604de98f822a1451e85791cae34cc4a686df1bd237f2621ccd1156a123c56482c10b5e21426bdc61d016e232c49187c1150a0d2451e85790f52112431684c50ea635ec63b87a900862c6c6bc896b16d535ee1d68d9d12d6205c1a48a3d0c5a13143a98d7b008538e65e289031036160424f815500da26242698c670982256428f89fd13061504192848f0c262ad471c8c189af7219c76684d3131201b40aa849f0b02206c4814d7999a21ea402184491a2e205c5e282c1076e2b24192848f0c262ad46bc8bd31af619f26f0c187140d37ce6908bc5156a251c2bd882d14dd31de5ee8c7697a734845e288e507e215ea6c1cb9b1b053abe1da88f09b07323c57a8b331c3202dc46589230f822a146c18eaf1d46183c1168d351cba2f4c1a48a3d1be606ec431831f0db22b346f08b2b1662208442888171886178433787f31bfa36b41d68d9d12d6353c73685ed008612146a98c890a4236aa6f0cc8f15ea2ccc70c80b71196248c3e08a851b063abc751860f045a34d44818e571cba2f4c1a48cd7046a060c178802d0cb237cc0dd8e6710c60c7c36c8c97159a378477182131c420eb46ce8c530086219c6c782a51e0a38944b582d718fa214c09585210fb6206c39b85810996127c2a1815502ca01b416a898909a6319c26089591732252428f8b9513fa2d94117898317d60c944288abb11922f8a6c7cbd3063e218c70c80b71196248c0dd8df31d5e360c72b87c1150a3a8c7338de1191e2bd477182131c420eb462980431b3a2ccc307822d1a6a294472e83491b1e25ac6a785ed090a354c6bb8c890a4135de02181bb10c62b346d588509b1f219c72b84d912062ccc5668d8f103618746a785ed090a354c6058d771dbe31647264dad90a2301466885af05820edc56483bd064a123c4dd8abb128e03346d68eb500be3bd45fd8bf117c532261a48cd7046a060c178802d0cb224fc64487db190238726bbcc0d102e39746f88bf71a8a1f5c0868d7710a239dc26e897d016628cc68183e50b0a03826c7cb331b1e205c4338c61151a182406d8b030b0223b424f81d502aa01b44c484d318ce13044ac894908ba147c1b8837b13fa260c2a08325091e208c1ad80b90a9e08fc25f88a10bba151c186884f09da34fc6a1818f1b9209a40868db698a73184546860901b636746478af51666183c1168a51120639743e08a85069228f464b8acd0ea639b4627861d12d6206c40b8f051b1e16044768df117ee316c24f81d51a8a05543eb806d021a26244288dc91cee134c6028d430166319c62983e509820d644ac851f06e208744a3837b064a123c05c88f11dd2336c0704e21991e2bd47338e19016e232c49187c1150a360c7578ea31dc6084c6f08b330c1e08b469a81c717a60d2466b82351be606ec431831f0db22b8464b8cd11c42323c57a8e671c3202dc46589230f822a146c18eaf1d463b8c66882131bc2395c72e8bd3069228f46f981bb063e1b643a984c51d22314c6e380cd13760ef461388f29c43010c4338b6b1c420a945af8b611e0a38944b582d702561f6c39b84cb0c72150c20e8165092e0b541d38b9d177a0b047408d3b0056239a710cc8f1cce386405b88cb12461f045428ea319a23784599833b1cae397418f86d9192e388459a8b47169a3b7c61e8c591956107435e82d70c72132c39b87db025625ac40b8cb9016624841608ac9077a123c4dd8947019a3ad41fe882b1d22389c1044e219196248c3e08a851d46294472e83491666)) (q (ReplayFast.packedGroup 6 0x334c03f4ecf9a4e1dea6abcd11037d3a6e5ac8a949b9332f46e44e0d9616147c67b845d030a17ac70688a11d360ea2629cbc518a5310e6908c429c4f2ccc1164e8f9a363a3a77fccf71dfd3bd66938ef496e3349c5b84c639a36318a71dcd2f1c753a8e6a08ea2987b345476a4db1997e36c261fcd41187d3a0667b8e0c9c4b38942104b5f96be3a0440589530b113a0674081c913f61622740c4ab020e202a5afcb5f1d0212ac48f880a9d03072404d858896bf202c0a48588984f2f1467b8c529b8f13d46888bcb178e1ae46c24ee982ca26144914db789e6190a6e4cd2100d209f43024d4b999e352a581cd1d10ad39de5c68c689c3b34742744d8999a2346c6c44c59980a2512619c3b50fb9376628d89230f021f02569cccd07c221a26d1c69d05ba13046d18ad3159e37626d1cda318653786401887d084e3782618c183189f08d466bccd701a20e9c62782ff18620d226eecddd1205320e1d384969dbf3b7c5ee835d190611341044edf9dbe1c2c49d4edf93d6320a6bbc71915b7027c741c5b11d6b15743648c5f98be10fc75a4c7582ce32266448d5f18e9320e1ee867b02961c6404f85b10aba1b240dd8c5f087e07744e480db0c122a343e284d31906097474189031bba100c21f4c5f80921e742018c5e9b5336a43ce85d916fe0b5a633c1bb16ee319a6d4c1bb16ee36a262fcbed05ad3a763a28e9d09b13a0e6c382d696fb2df47418c5e96fb2df416b4d5b83762dd4633cc3309a6319a62fc1bb16ea36a2617cc5f185d2dae5f58b6b0bc92fae5f58d5b15b62b3c5ca4beb95ae38945214b959512312a712ce25172a03944c083ba972b2e5447a88c701c92e5600089a3077538967128b95000219541dd4b9591ea0e2c0724e2581ca05fc1dd4f059a820afa628cd8704ba2dfc5be870114ce25cc6288a429b1f2de46198c6709a606ea629cd210cf93bb65e58bc71dd9352e6978bcd178e050c68388889aa720e43248e5c989f13146278d531a9624ea72ecd1b19a2344472e88ea9c43344433c80a500ae327433f4ee38d2a0eba632cc65056d36ae5c38b890c5d37a668a8272988732f40868b290479376e0788dda9c2f34b447d8e1698db2e3460281bf06b232765f281da9dab1efc67089fc98d7299c3134df18c16142a711c9491122115a72bc7c112453a3e58b8242985b30b41884dd3816e1f046e94d4f982a2b6416b81bb1b521e742ec80b71196248c3e08a85147a0d226dccd2b17922f2c17c4d599a36318a776cc0510b535165a8831116ae2d3c3eb8c191a8a184c143832505fe07f41f98bc30fde3bb25b5cb0716d6043c3e28a8d0c12036c4e480f1120531d631684c5074e034411a818305e200b432c893f10a61f6c16b873718ea132c2bc86390dce1072619c0fb098224444ac8acd185d367e59a8bf71bc7316c6a84e9d9bc63a72687c5d904a938ae71586409b3b349c5404b6b872a1f8415b4dfd978a34844724ecd97962f1c605869b10b538ce107861c97db2de46d481ba987f01bc65288b49863305460882871862351461f4eb59bba240a63ec4f3079539766b188f298932ccc6908b291972131c6244ea38952338c4e54d47980a0abc0488a6e9637301415789f114dd31de66888f31ac631a26bccb711aca31a26b7c3c31ade31a2736cd11171a1ae46938b711aca06fa6bdcd2f179a2f1c71d8a8b18af315c1014d839736360c3d48ae10db20c7c4318e190376345c2248b111af639b402180b71af231dc6bc8d8315c21b6418f8e19162235ec1a480b71196248c3e08a85191e2c6c6a38ea30586351c72e8c7d19a2335c11a8eb519a22f1c5e4822f019a26ec5f683bd05813ad616b812b0fb61cdc26586390a8610742fe8497074e2ef45f682c1076e0ef419289bb15760334540805f1d6a0b541fe8be302ca38cc66384e3000a129c28d4b1b9b061ea4570831f10c638640dd8d1708922c446bd8e6d008602dc58d8e5d03763b342478dfd102e25ac5b54b1b8f52010c46589230f822a141a48a3d0af22c6c4b58b6a98ef0eb446589230f822a141a48acd18ee3a8c3b382c31206397466b8235191e3674687848f0a821b945b882d702561f6c39b84cb0c72150c20e85fd092e0e9c6cf8c329a1f2b344818d9d19120d2466b823516ae323c599823f1bfa205c290881b0b02127c0aa806d1312134c6338c83098209744ac851f1b0e27f416b8181115a04ac51982a90fb6080c51b8737099618e42a1841d0bfa125c1d38bbd1a1e35646578cc91b7205926acc4371a86151c45985a10bc635626e5c96b102d30ce4fe8c7902ca001456284a7069a146a6cfcbbd16a233246638cc102ca367c1fe82d5186630246e580b29ab335640b24db98b423662687cb4110a20ff44648d0e9b3b367430e896b1036205c2c08bc5093e0554036898909a6319c26089590a3e27f42a0848f156a36e433e4e39850e1af263bc8cb12461f045428349147a15e46ce83491a8e25ac40b861d18ee2d5c71c4bed8b5e21426dcca7710a13b366688ac9058216bc4284dfd978a2ad433e8a7710a135e66c187a915c20c7c4318e190376345c2248b111af639b44338042963731dc58d8d789cdb02dc46589230f822a141a48a3d191e1d4c73684c50c5a3a8c1618dfd0c3a240c40d8581093e05540368b57159a3b342628e9119a236e46a98ab502ba) (q (ReplayFast.packedGroup 6 0x1bf40c88cfb1fb20dc46318cd9076e3f6e6f78b029fb3192467d8f851cf637a2739ce731c563f5e7ba8da09fab33f47c14d8999fa36227e9cad115aa3f465448f809aef2e6c6bb4fcf94a22d1436d85291e2e32947c94fcd99963b825dcc55117713f2e59a8e139eda384a7e4cd4916a635427e3ce911ed53f166cd8e049f8729442a88f4f1a9238e40128cc11b613f060278d6a9f7f31447914fbd9ca62da45bdcb7b1aa93ede7158e4b1f6d3eee5c78b911bd13ee671c8deb16f730346a84c6b98d62dec375870102d92dee5bb8b7b18953ede30e8eb89f6b134428f8e8d190a37a27d9ccf51f093ec667a828504ee3e146208dfc9a5f3dd46d04b9d9a4e34bc5ce4b659a4e25345b24c879a2a321a63bcd1b18ed37fe59c8c011bfd3a96033850512b2290c2048ea49d2f019c28289590dd6013474b4e239a2a33c47114faf997a34841f686049c93349c7244fad96321eac3418a4a9f57326c30587750e192e065ab815314262e027d4cc9b01b2252c3864fa7993628042f7870c9f4b2d5c42384dd17013e8e42387f101893b8664c81c71dc13e8664d82250e193e7e58c82bd14953e765ab811d17013e6e5ab86bf17013b5610f8d150a3e3b526cbcd1b19fa2e346688d111242365c1604e4799a2346c7234e7f96ae1a6c73f4f999a7e063a638cb171a3631c27cbcd35179e18927caccbd1a421e127c9ccbd1a4201a27c8ccbd1a42108a7c7ccbd1a4208f27c6ccbd1a4218127c5cd190b792f166908bc50af53e266908bc513853e1e6908bc50371375669e8dd497a334dc5e8865e9f0b334468d88f29b7b346c6de4f839a3633441604b019a3633441604bd59a3633442c34dc19a223702694cbcb1a522f543fe4d2d9a5a2c045274f8180ce14144ac87011d4930be544895913c630ba7bfcb250f5605f43de4f7d964a09bc3de4c45967213cc30d8c449ef72ce41da825318893de659c88470f3631127bbcb39087a311263ac90303aa31d434a875c9bb7240c6ed81d49dc7240c63a8ee29c6f0eb471b84270a9131861d68c6101b618226f0cde103753dd60dd82f707293dce0dd84d30acd3dc615b866302693b7e18888511dbe0e6c36b4b6996d20c425dec3fd008620ac4714c8387fa0d245de8c829a1f0ff40218bbd0ea5380670083fc9c27384c1fe4adb8692146c56d8a3d00c537e61a480431bf2125a6fac349098a320a6f2cde5069135de6bb832f06913ad60b282511d6a26140854e839d0609d40b24c4f82ca313c6fa4c3198621acc1284ed384a23b4c75a4ddd85ae205c6878ddc9c970b5c725812a9c17382c2384e9f81661f5c74f88409c7338e40594cd799ae17f428d4f6f8f02146a77cc93b1df2082261ac93b10a230d42f64e3f9c7e24ea7b6c97b04113a4674882089ed7010c26287529913010c48b88e29db7322476d4b378f56290459b4b238f5618545914f698c161ba459b4cab8c160f546554f678c1600a27b2c60b014d3a6e0a981011d3530660a9888718312f8e0a9859717c53ac60a98eb09787054c26d8bc29ec7054c5634f6182a6196a7afc4f303b22f8a56cc4f313c22b62666c4f30ff233327aec4f306bd3d6e279847e9eb30ed41e48be29eaf0ed41bc4f55876a09c27a9c3b5101d3d4606c890d1955389e06c83291c4d3d3e06c8a449e9b036411b4b55940223f45aa4f4b9402035459b4f4994021bb27a3c59310862f0a62ec5930ee231727a2c593036233327a1c593134d3d062c98a749e7f0f840118e9a9e7b0f843098c189e770f8427381289e730f841ad8c5c9e6f0f844118ad89e6b0f842a74f3387c207a2798c3e1034d3cbe1f080e69e5b0f844de4e5f8d820c2472f4f2b8d8221d459b4f298d82201a793c61712a2389a6d1ca430dd610240b64c6b94861bac6358da29e4b211c4b28c189e47211c0098be299d7211c4ed8cea9e43211c2e58bc29e3f211c3708ccc9e3b211c44c4f1b908e12b278cc847036936c64458db09e2f1d9c6d84f1583a22d52789c58f16a93c4624d8b369e1f0cec6554f0d849a2c8a785c51116453c260a28e269e0f21b47134d758c1e389a584c17b1611344e29e8b089a9b0d0460c4c478a26306277dc0b5025130de4828be29b7729c462e4e1f81062b6275bc6751999362e46b8a2a9b2307ac4e04eb3919602da739c9090b013aa623d813498c32a346304e978a4e3a5a752c9731d2f111c6174dd79a221b94247801509ea15fa6bccd271af13b2e68d8eca9d7b34e475e4d859a2236126bdcd391af53bde68a8ef69aff34446bf4c799a2a31e2695cd2b1bad3b1669780049bef34e41b94ea79a560be266acd2b09a93bce695883a9d0f34442bf4e3d9a22271a74acd110cfd3a3668888ea9d8734ec3574f019a66099a68ecd1d0259317658588a09cab34742ee4eef9a82152a732cd2f0a2939ae6a08808987334bc4444ed99a5e057a72dcd2f06853c0e69c87209b1b34e44594d259a2a115a768cd1501393afe69c85469ceb34e45454e319a4e1062734cd2715012e7e693822e9d77349c02f4ead9a2a1ac276bcd270bed2b6656c84be9bbf35045474daf9a3a096a745cd3b118937366a086869c5b35040704c8d9a722a7a6e7cd390b6d3bc669c83e89bdb34bc0e64eab9a820dd2737cd410e49384669c873a989b34e40184ee19672239a74ccd11130d397e5ac884a988b) (ReplayFast.packedGroup 6 0x354462d88651dd20a1482f8d4aa09330347cb504b9d6640247648d5f190210748088ee317c22fcc74e901d19223ba44a6904aa06f031c5178c5b1ad640dc6a85063980a3b2a82fcde71f0939b665c8dc91f2635440128c5aa07f40fc6998e6ca07f40fc82f8bed1736379472b8eb3041e17ac6e550459736415e6f28eb920b3395c30e905b9d66083a81fd05f1d9240fc82f905b1c5621847ef505ba0be416c5828d3317da2dfc6c38f751d5221846d18dcb041e415c82c503f9ff240fc71585eb1fbd40fe81f80bb17c22fcc74e905f20b62c1c5828d331b1e2dfc6c38f751d52368c5788d75186a323c11d85eb1fbe088c70a8cfb2089417e10f905f1c6638ac7ba8ea920b62f847e58bf31d3a2f7c7488b35160a40fc6bb8b7f1b0e2f6c6d1894920c62ef282fd05f1a6639b282fcd771b2231bc82d8b05207e34cc5e48b7f17962f1c6c3905f209241941078b9b0c3a37948038da312923fcc0d180bb141640ac76985511d3a394c33c8ba1174e3a9c1418e031c6a3b5c63d83e515b61cbc71c50699a6a16846ba8c911d05401e7548eb9200d419e5f28a6ea0cb3acc72b8b9b1bc9418e0d180bb2055412682f905b160e2c1481f8d331b1e2f245bf8be11796361c5f9904d1d3a395c5288eb3041e187475c8e2b1eea3aa45d38ba31b462cc45789061065621bc6be8d731de63b4c08b90391a6a38646ba823b1946088c8248e14a0c32f245e38b9ea0bf416c5f08ec917e63a7481f89491ff2068c05d902b20023aa47ba8ee31a66412a815ca5116622bc48158f92a0b33acc7648d5f190210745f08bf31d3a416c81f8d3315e24164829905d9a6a16846ba8c911dd1415e5e48bc720ad3a6e6be8786a0b7087c82d8e9a9c673f2c808904d1cae38ca74dcc511fae38ac2f58fdea0af415c060505b98a2416c7e59011209a395c759820f0c3a3ae47158fd6a0b7411c5528f7118a23f5c82d8e9b1d923acc72b8b9b1bc9416e107861d1d7238aa74dd0011abe31447eb8e2b1d7218741078eb31cae3794640841d17c22fcc5b48d771b2231bc81d8a51166240fc6998bc917962e945d38ba320b235ac4a48ff91416068c7608c351f223e4c7798679021a0fb465c898b1aa231d4616882f02323a6a82ccba3174e3acc5e48bcb178e045c7608ef30506415e7018b9ea0732f2c5e38e92a0a72f2c5e38e92a07f087c81f905320aa3b8c7548f751c563ae430e820f1d66395c4a4821f20723aa45cd8de51d923dd481f8d331ff2402482550559aee364481c8c6f17c240045988af1200a1e3c38d8783150e3a747a48bf312923fcc6df8f931f22328c79380c7145e3b1c0868d6aa0932f845f98b691f263724824504b97c22fcc6bb8d9118de38ac81d8a5120963e4c61a8b2d1c6e33ec822504b995a32e465b8c2d1c6e2484820505398a23f5c71590531d66395c8118ee3207e087c81c90471aee36446378c511fae38ac81d8a51154a3dc48008eb31cae2cc46998bc917c22f1c7648d5f17e6320420e89491ff240247c98cb9196e30b471b8ba1174e412c667903d1a95412e77489971ede248463d904b1c61414e107861d1d714146768904f99d238b2826cd5f1bc9412e7288092a093354462d8c35004a16bc6168cfd2081411e7718de0a07f40fc71585eb1fbd41162d79040a08719e466a504197922f1c8068e30a0772f8474e8bf31d723b2430e820f1d66395c6f28c11182a2ee281fcbed17c22e6c81f8b9b1902107410f8f751d5240045d08c511fae40e46998bed1b1e2f845e68bc70f1e401458e8b2f165635ac81d901d145e32a464a8c910bd63f7c6e58e15041e3acc72b8ee920463b245f9903d1a9638ec616869b114a3c5c6aa503f9d3a2fcc7648de51cae3acc10785eb1b9540f667d8d3309be3904768503ba07625247fc503b97362fb46f28e571d66083c2f58dcaa0732fb46288be11f9640446af8bf31bca3a7472b878f1d66083c30e8eb91c563dd47eb8ea92002401459885eb1b9540165788b07160a2dfc5bc8e991cce401281bcb29206b04347c8503383e23712818c48b205f332478b502d968a3c5a815cca31ae940a67c98b2d1d723852813cc15182240965b4901fa03e3552811cb9b1bc940866f58e39203f2d3c6a8501d95f228bc6ba501b818e35d480ccb211e2d405e59489271f2140562d58385202735446a4501197be2f6c7fe500f97962f1c602885a9be3056c6f88dbf10f23e4a703ce0719a940367318b009b7f15442d583851b7d402e6aa8c2d0f6a340c0f88fa50b0a38b2804cec917be2f6c2d583851b3e3a447004dd38c3a37946e9820ea00f38ac7ba500595c63a92801cbcb178e301442d500196fe361c5bc8e979b462b4456a8ad71d2d3ffe59a8e9117793ff659a8ffb9d2238027fccbdf1f8d3fde7288b709c673acc7198eb89feb37947414fcb9aee2f7c5ed8fca9fe735dc5ef8f6d19113be65e68bc71a1639926c8cd9117be2f8477c4ff1850a2f52622cc0900fa31127f7cb99172e3c7a7f6cbd71c013fae36d85ab1e2d3fa635c8e8c9fcf15145e24fe593262f527f1c82f18593f861f68f8e9fbf3b6c75c4fdd984630ac6fb4c6797363cf26adcd8f1ab6319c78f4dc59c5a37141ac4d2d8cf2015a794c67914dd3c067738ec51e02129c1b08f291a593c067738ec5094e3c02645cf7318c9317e6458c5e9fb3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f847648bf31d3a29448088ee316d2411c5528c511fae3dc471590011fbe2cac736907b18ae30b468f83ed021a32b465b8c751aa238dc08c8891050a07c45808d931ca942966818fa4a14741e44ce8ec918a23f5c7158eb90c3a083c7598e5717c22fcc74e89cf1abe320482a8b67189a1cbc69b8f6f184e0d340c286b91e720ea2850d09d1dd1427e8218ec0a13b41e47648be117e63a748088bcd178e352c61690911aaa342c4a68c38a137263c8004c57a0f22f847648bf31d3a294459490091f25422e759891b1cfe3ba283eccf918a600346e183e506b141ee83c8be11d922fcc74e8a5120123e42848c6db168a2a5c848507997c23b245f990111ff241e484a8c34a13342645b4509199823c5a83ccec917c241e461a505d8d7213b471e8d8d1ada142274dcbcb178e3a6c7495079a0f2219c7fc5081965239b283ccff9180a41e4764905517da420482e8eb3041e424483d8eb3041e1874803900120223b245f08bf31d3a29445b48b311cda41f4616507ba0f6372a840cff920222f847648bf316d241545e58bc721023b246af8be10fca35f45f287871636422a840ce93097a35545a78d511636370c3039080a0fb0f9483e9060a0bb2f845f98e9d1d4e2be46af8c81083a41545e68bc720ba315c774509985d209a480f5095a12a2da262bcebf18ae38ea84bd09709be142461c8d8d1a1613b46a650979ada3a52753caf91d4d424e8008b2b2009402e6aa8c03201540168029000a0f33fe483c8ec917c2424c61a509592fa27c480f5093a0aa42465c68ec91abe2f8435c8dc71c7a1d6c0ed8f3d210b2f9458d508398523632821d043014a06246b68e3ca0f33b247fc907917c2411c5528f712002420c8428c34a10741544338bc9178e2e7c2488e031c8208fc8415089a1122da2847cedd030a3e22846c3e506b2386c76b508b9d7e12f460c508988a214dc80f50879fee181c75f508597c23b245f98e9d14a240445b48a77114e3f7c6168b311cd9420e61e8bad1b1942062768d8ca09f413c756507f8c7e335283ece1b06b141ee6028be11d0233dc75e83a9182e319a83cce2b1fae314274dce9b1d7d41de67a8c52a0eb083c6e550418b5e219c8204c119d7218741078eb31cae37946088c15202541ce646881f1d8138d65f08fbd186a3f2a5d3cbe1186a3fca82fcb9b1da5405675c861d041e3acc72b8de51822405258eca51203a32a46518f931f2a2c745b98feb1bc541ae048817706c640827decd771b220e142d58fbca02b305480a5027a04e415a769cde51da541960cd8d031859410e5e48bcb014a410a62ccb8d17962f1c62c5055843e41548328d6b20d6417c5cd8de51cae3acc107861d200e400475c8ba3174e2e845d28d7717922f7c5f08bcb17b617ac4a490231be22cd45a88b531f963a445f98bbd0e8a3a745058a511da630d46248ef31c6a3ee40c48c9519fe1b7c7208ed0a0e305dc7924df19ad62cac6bb8d911b1e2f245f08bcb178e31bc6f88af117922f2c8378ff314163b4c77987c7050635f4701903920c234d462f8c911ae937c674e8bf31fe6282c7698e531de6301433c81890f8e262c7a08d7d17ca25146968bb51a7616bc3178e151a3232dc6f88e8ea0df29446b58b2b1cae3acc5838b051b1e2f845f98b691cda30b467f8e190476088c70a892120194156835905f1736379472b8eb3041e187480390550bd6408a836cc8f1ae940fe833898a9e533014794506ba0be31447eb8e2b1736379472b8eb3041e187475c50658bd6419482f8b9b1bca395c759820f0c3a401c8008ba3174e2f245e5902320aa263c08b8ed31de60a0c7018af917c225247f98bf31d3a418462f8ea799221fcc6ba5065a0be31445cd8fd71c56379472b8eb3041e187475c4ef589ee3b9a811cbed1b96083c75990231cad416682690591d71417e82f8ef520ca3a9c83590010bd62e8c5d38ec91abe320420e8be117e63a741dc9011207e2fb45e48bcb1b96083c75989491ff2282c7608c351de619e46028e350f8e262c6548ca31922359c5f28ee900ae29bc6a58d3b1a863bbc616506ba00e17ac76d4e35980a2f245e58bc71a563bcc69a87c71aea35f457d89449d4f419482f8ea72002263c4a48ff89d4f401c2f58edaa0cb3bd45838b0520be2f847648bf31d3a1e3c8328af11d4e2f847648bf31d3a273c3c78d5f190210748088b69207e38d480e8a2f192238445b38d431aa2316c54b8c35185a17ac5f68d8f1db6372c7ef9007041e40147598b2f1dd238546a581f1180a0abc49a8dc3081d38d64a48ff89d4f35ac5958e991cce2b8c11d5065a0be400480385eb1db53bd682f8c511fae38ac2f58fdea01b403477a506389fe0d8c1ac504983e23fc282fcec91abe320420e8be117e63a744e78a5120222da481f8bc917962e9c5d189491ff2402482f90371c223bc4815856920023aa48038f750c3a083c7598ec11de61f1c6be8d671e3a412c6b59053165231247c88c2d16e6352c8248d50a0bf25247fc90091d92357c640841d17c22fcc74e8a511dc6411c5528c511fae3dc471590011d722cc430e8f93041e32b465b8eb31c6e417c5058ec120c630d282fcec9202231447eb8e2b1d7218741078eb317c22fcc74e8a5120122cc47c98ee3196e38dc6588c75195a2da47368c2d1f22273c6af8c81083a40fc7088c8d16e6) (ReplayFast.packedGroup 6 0x30b46d987771122352c61e903d9c82137a6e9cdd3200d424e6288f751fae3aa48494f6fa0022cc48024bcf979e37948344feb968a3faa84eca511f263e446528cb9021a3c5c7dc4fcf882635ea854cbc9178e412e4338b9e9cf739ec631507b8ffe29ba5bdcb69070a16ac5bd4d93965a32dc6e4503797c23b248088bf3206e364c8298c34a0332f847648bf3202230d4829cb6902ee024480f504796d21a9c318901ea0f342446aa4d939d9241545f08d9320f230d47f1cc050d7235fa83ccec917c230d4764901117c22fcc74e9079206e364c5c68d5f20aa1ae471e875b157a35f47768c1f1aaa3cf48488fe29b273b245f08c351b26411c6b59053041e40dc5f08ec917e63a74528901116d240647158fdf1652420483d8c2d021a20bc6a850199d92357c640841d1d6640dc83c8d3917922f2c5e38f751d5240045058ec10cf218fc66a8d2b0f8e0a0c60f8f1d1c063e5c4a68b9e9b27411c6b58ec917c2364c61a5047a0a6083c83c9047154a40644c790011d523dc48259006a03340dc6a1907917c23b245f98e9d14a240445b49047154a40647158fdf21523dc48008b311cda3f3c6168d550f6a30d280cd053041e3acc72b90371a8641e45f08ec917e63a744e7878f1abe320420e8c511b1e3dd47eb8ea9203240745178ea7200a40047ef8c951c2231347748b2f0606427470a8f6f069a40f281bd079206e35ac819898f213e416c7648be1206e35ac83c909f1abe320420e8bf31d3a41548238aa51ee2401c80e8ea70c3a3254107908f1d66137c850505ba0024154613800d18fa39da84fcec917c240dc6b59079206630d42e18d5f1902107482a909f171a416c83c9055206e40cc6b585c31d922f8461a909f171a2fb4804889f17e63a744e7901116d231447eb8b1d1de234cc6bc509fa06e35ac83c9033131e411c552900120a63aa47b89007041e412e7ba904b1db5416e7158eb920861874760905a97db3b246af8c81083a2fb46e5820f213e3aca819cbe11d9230d482a9033215640447649037211e137c14d8be117e62da474e90791ad62bec616909118b635446aa8de3171a3bb48218d351d6a428a57dd0ab20662e3482a8cf918a6003463e86b91d1940ce81b8d6b20f22f847648bf31d3a273c5288d5f190210748088b69206630b48488de318b635546a88afb1c563ae47ef861d1972083c7ca908b16e6323257dcec920222f845f98b6920f240cc6168de3206e35ac74e8bed18a23f5c57d90a920e940ce7648be1186a42ac5c6907917c23b245f98e9d139e357c640841d20222da482a8c05206638ac75c8fdf20861874804820f1d663b0435c8e3d157a076c6be8be51dda29bc69a82af20e63132819cc5117c23b245f98e9d206e35ac83c8fd71d4e42ac6028b8d1a72357c640841d20222da482a8bed20861ae471e8abd03b635f46b38f1d17ca3bb46a58a6f1f2e3ba41578eb31aa2083c75a90091b9541ce40f8d50a1572f847648c35206e30146b5907917c23b245f98e9d139e357c640841d20222da482a8c512156423c26f831b20e64154855908f063630141f28358a0e730b48488de318b635546a88a6f0cf241cc75acd6b20f23b246af8c81083a2f845f98e9d203a3ad464a8ef98d363be2839cfd71c563ae430e820f1d66422c8394eb5939e28bc7538c4d103e3ad2855d0371ad641e45f08ec917e63a74528901116d2411c5529053041e42ac81b8d6b20f23b245f08bf31d3a29448088ee316d2411c55290331c563f7c80490a91ee240045988f93195a32dc71b81f1201940ce829820f1d6640dc6028d6b17c23b245f98e9d0f1e357c640841d18a2363c7ba8fd71d5240647539001200a3f7c7748b2f1a0e385467f8143206542ae6168de315f638ac7ef8e6d21522cc47b8900095f72f847648bf320223a7483c90371ad642446aa8eb31abe320420e8c511fae3a9c73f8ee8a153273c5178b1d1899406683c900917c23b245f98e9d18a23aa46d09001145e40aa81bcbe11d92415463f903720ce30d283ec8e119a940de5f08ec9186a415463f90371d92404483c907d17c22fcc80c8c2d211e0a6c5e58bc71d2634d418d8b691bc63a744e78d5f190210746288c052152351c5378afb1a9a19e434d90ab1d823ba42b4891b1de142ae759820f0c3a3ae48038e2b20023f5c5058d7519223ad283fc67920fd42a65e58bc7180a2514853c29b0fca3b745f28f89105a29ba80cd03717c23b2482a8cf918a600346e18c3518af30141f28358a06f41f483c8ec91abe320420e8be117e63a74528901116d22fb45e48bcb206e3b245f08c350dbe423281bcc2d2102372c7ef820f1c563acc7ba8ea92002282c61a8ec1180a19e4537821d1ae618fc66a5053a0f22f847648bf31d3a29448088b6917da314430e8dcb1d7240247159053206e3f5a829cbe11d922fcc74e8bed18a218746e58eb9200e38ac800902b1fad42365e48bc7180a423283ecbe11d9230d463f905520ce41f26f1ca97133a378a833cc0518b235fc3f282e720cd41f67648c7f20aa364c847829b092241e45f08bf31d3a273c8088b6917922f1c83e8c2d20a634d462b8d33173d41f6602907c98af2d9c7088d51152e316a6c9d07917c23b245f98e9d14a21e3c8088b691b26424c8038edb1652402483d903718ae04346528ca31aa235d480c8c5a9b27)) (q (ReplayFast.packedGroup 6 0x2f3c74986d10fca35f43c38df709da319c6a88c0b20ca2e02837d06f1fe535165f98ff31ca63f745788d43206e2e6c6f28e571d66083c30e90451aee36446378ba71ad6408c82a8d8f1c0a2f2c5e38c051d1215448248d450a0e2eec7498e9b0fca2f9458d8ea103362efa6a2c5511a862ca46e48faf1f1a3a846d98d1f181a13b458d82af1a92087479f8025023238e25dfc3231c712eee81b8d350b423c9c6e3cc911fe9412665c8cb7209238e470a8dd103e20c6c1ac4e89a06e2e9c6028af11736379472b8eb3041e187482290231ad62ca482a8d8f1c0a2f845e58bc714a22f3c749829b0da21f946be8f4317ca1e1c58d8a6f1bee319c4168919175a2e046718cdb160636cc7448fae95f3350c6bb8d91174e35ac82a90671ca641545d38d6b1a86419c5f08af9206e2e9c5c686b91a862e6c81190551aee36445f08dc71afe35545db8bbb177e00946a28c2d09f2417257ccc351fe53f766288fd7206e41147155061850a397284dcd6b1a86419c7de4ba7a06e408c82a8d7718a2363c5ef8be117b62e9c59a8b5116a63f2c7198e911abe2fcc8268e2b1ba61d1474e8e571fae1e3c7598ea7041e3fd430e909b17c22e9c7e58bf31d3a1e3c7198e2b18a23f5c81b8d5f1ba6408c8309037174e3f2c8268e571d66083c30e8d5f17c22fcc74e8c511c6638ac7eb8ea71fea29448118d8f1c0a2f345e38fdd16522be469a84131c76137c7208e231a861ae482a90969c473e4c6588ccf1c4636ca57ccb2915f2294482a8d8f1c0a2f845e68bc71aea325465182271f5e3e346d98d1f1c4622440c089831ace38ec4878c670d72389a830cf6f2002045c8308ed2a1372ef480e8a2f213632546518c35171a1ae48218e3d1da62af46b38d4b0b863ee42638e6c9c4f13b479c4ba7a06e408c82a8d771b2231446378ba71c4e40dc822903f174e40746518c951d4e29443c79037204641546c78e2b1eea3aa45cd8de51fea395c759820f0c3a426c6888b8d0d7236e45c68d771b2231bc1c285ab098e3ee471e905b1a9536e68148c5f190d389e74e903b1c563dd47eb8ea91736389c4c785c31ca640046dc8ed29c4f2e6c5178af91aee3644637903b1c563dd47548dbf1d3a15447138b9b145e2be481b8bcd178e141c7a48f4f1e4e1ad46548c95192231347088ff51a6e0c0c6998adb069a36c463d8d490d56342c6b38c389c4f35ec35c8e531b7e40ec7158f751d5235ec5c690371bca395c759820f0c3a154482a8d8f180a38f455e801503b635f46c08be51dda41247ca90291c4e2d5c5dc82af0b5e015a713cd49181a1a6c7508ff516e632446268e27014141267028cad197232c465b8e391b66412470a4d7b9ede40045988d7a9b632d146d84d7b8f062a1c7a48d7b1e4d416e73e80149cdb34444e78a511c2240a46998c86a137426c7b7503fa06e31447eb90451c5536e65c690429bcf39dc64e8358974f35dc6c88ba71d3a394c6bb8d9118de2e9c81d8e2b17363dd47548be11d3a2fcc7f98de7206e41548508c05210a400408b8ed3026619e481f8db8973f3d247834e899b1e32b465b90411c2935ee6518f92974f40dc63f8ba7208a38aa5d3cde7206e408c82a8c5117922f1c7ba8fd71d523a9c5cd8de5174e31447eb8ea7206e2e6c7fa8f7520ae3aa448990551fba2f3c11390011af6045c7444ba79fe62e9c5cf8be117e62da475381e714a22cc48158e6d18be350c8468c2c973f40045c686b91c7a00547018c5f173d3a260998ed2a0c32e6c81b8ea71fea415420981331af634d48158d431b1a3a2483050579736415a6f3cd771b2231bc81b902320aa31445f08de7206e41546288be11736416c81e8b8d20163fcc5f99059186a38ac6028fd70d722be47538e3d1fea1d6c55e81db1afa2f947668eed1aaa319c69a8b45055e35d45378ca91a863c5a81ed0371736374c3c7902318a23dbc7eb8e2b206e3ae430e820f1d66379472b4de78aa23a7481d8bf31ca638ac7f98f751fae3aa45cd8de51cae3acc107861d210a40047b78b310e361e0c5438f491bce40f25f6c7f319223c9a850c9f112fa2ee281ecb9b15f235dc6c8855118de40dc82a8f931b923a8476384ed0cde00947938e3919220c8c7fa85a11af5379e57c90371b1e38145e68bc7195a328c65c8cb1196e3c9c71c8db31c2a34d43f9832303e23fd471d8de71fe1402e81b90551aee36447ee90271ca642165c68be117962f1c35c8d851c7a1d6c0ed908518cd3f765c6903720aa31445f08bcb178e38ac7eb86b915f22f3c6c28e3d0eb62af46b68e2918ce35f4284806510b63f745db808ea0b7416c8059037173640f282dd03717361e3c84990571c5540f675c861d041e3acc6f28e56a06722b461e500392fa404a825cbc9178e412a805d03720462ca45cd8a5120aa31445f08e2b1fae2be47538ff520162e6c81b8ea71fea2ca482a8d771b222e342d09003173640dc7538ff514a241545b49033169e354427682271af5400e7299003053635b473b500b9fe62fcc61a8b691cda30b4805866f1aea32540a18d4b19fe40f2805cbe117e629445b48e6d185a363c62d8d511b26372470a8cad194635d469a8143201540f681e8eaca13f358c7c2509797362f845e68bc7199e089c84b5033973640dc6f28e571d66083c30e90551b1e38145b48d55181a35446e48cb91962) (ReplayFast.packedGroup 6 0x363c7b7903720ae40dc5cd8dd320022f346bb8d91174e31446c78be11c563f5c8028ea7203a2cbc7fa8c951c2a33d474087550752359c6a58ef918ce41a45d38c05182d41a68348e529edf3a7481d8e2b1fae40147298b2f180a385467a8f6f182e3afa769cd4b1df238e46a48a971b613afe0bb8bb8a0d341e46165015a02a3b5a7b7ccf50b5e3dbc6294bbb8b5e0d625e6cba7206e31445e68b9b1ba640045dd90371736374c8008bcd174e41545f08bcb178e41a45d38d771b223afc7695069830a41a45e58bc7001a1d547ad8dc320f63a4a834cf8908a214dc6338c470da23a4c5028ff697773fcc82c8e2b1fae2bc45dd8be117e62e9c769905318692eee740903718a241647158fd717c22fcc74e8b9b174e2f2c5e3800d07523d6c6e18e931a6a35d46488ff50d36319c6a38c349d7f422453b8e52979b35dc6c88c6f174e40dc82a8c5117c22f2c5e38b9b1ba640045e681851d7e1e3c5438e9d20762fcc7158ff31fae2bc45dd8e9320d20a6a75fcbcd1ad640dc84990451c552f366bb8d9118de2e9c5f08bcd206e2e6c6e99001174e41546288d8f17c21e3c75f8ba71aee3644830908914ee394a75fcff317e641647158fd7200a3a9c61a8b2f1fea06148298c051c2a3e2467a8755182e36147924bcd9d3a2fcc7f98ebf179941a676e8f891d7f114429b8bb8a0f72e6c5d390371aee36445f084bd1e4a351c7298e9d204e38ac81b8c511fae2bc45e7507d97922f2c31f907c9da72e6c5d3903720aa31445f08af3022e3b4c83d8b9b1aee36446378ba720aa2f245e581331d7e04cc5cd90691f9d3afe74e8e53180a3afc6298f8919c62ebc4578ef3177235cc7ce507b9fe62fcc82c8c351d3a38ac6028fd71d4e3fd46138e7f001a1d546e1907b1e493e7625e8f9c9d7f30145f0800d0eaa3b746e1850914de37dc3ff84bd1e4941a681b90451c553f3e81b905518a23f5c5e78ea71f9e3fd25e6d0371736374c8008c51207638ac7eb8af120aa2f345e39069150e2eec5f68ff5044e38ec6b387871d7d41a6628903b1c563f5c74e90371736374c8008ba720aa35dc6c88d8f200a2cbc72981851c2a30147c4800d1b8616bc1ac4d858d36342c7d25061a06e411481b8b9b1ba640045798ba720aa31445e68bc71c563f5c5e78ea7030a3fd47c487551ace089c71d4f6f9c8a0d62853cc05174e41545e58bc71ad6429c74950159ca2003264fcca1193e3c2a5d3d03720aa35dc6c78e0517be2f845ed9023174e35ac5949015166a3f2c7198e9117e6413474e8e5714a23acc107861d1ede1ae45c69061206e2e9c7b78b8d202a38cc71586b917c23f2c5f98e9d058631447eb8745209a357c5a98b51169a2d2c5a39023197a41545e58bc71b0a38f46a48abd1aa235f47498d350b4241a47fa8b1f16263c3c6f68cb91a6641747dc5061977a41846b58d4320ce38d27b7cbe1202a3f2c5f98e9d14a21e3c7198e2b18a23f5c3a290371abe374c5ef8e9116a62d4459a8ba71ad6408c6bb8bc917962f6c8008f6f1c0e40dc62890151c6638ac7eb8be11f962fcc74e8d5f1ba640048268e571d66083c30e8d451a863a2461a4e07977a31245058fb9186a3b4c1f28c050cf218fc7038d2ca02b40545288e9d174e3f7435c8d771b2241546bf8c051ca5405681b8ba71fba2e3480a86b91f7a2e6c6f28e571d66083c30e90231ad62ca482a8d8f1c0a41867c98cad196232dc6d990611c293f767ee9037202a38ac5cd8de51eea3aa457c8d391aee36445d3902317922f845e590011af6282c769863f1a5640547158f751d5240047de8b9b15f23f746bb8d9118de40dc5d390231ad62ca45e58bc714a240ac7c88c491a6a031c190810d1f723a4c7fa9035018134ae74e8e53180a19e46958cd50f8e262c5f28a6f183e3c940328a211be140d673e8d4a9af73f7480a8e2b1eea3aa48008af11f7a2be481b9023174e35ac5948f6f1af61c6c3c180c71e9240d47634fbda02a38ac5cd8f751d522be47ee8d771b2231bc81b8ba7204641545e48bcb1a863ef41c285ab098e36fc84d8fb90f1e40047b78c57141608747698d7320fd405657c8fdd1aee3644637903720462e9c6b58b29207640545288f931f223294651810d2036304257cd03720462e9c6b58b291b1e38145f08b9b208a379472b8eb3041e187457c908115f240dc5cd8dd31aee36446378ba7204635ac594905517c22f2c5e3906f15f23f7481b8b9b1bca395c759820f0c3a41146bb8d911a8a3a747298fdd206e41145cd8de51cae3acc107861d15f235142a88af11aee36446378ba7204635ac59490551b1e2f2c5e390a1180a41247c981510a0e2eec7498e9b0fca35f45f28787163629bc6fb8ea11a7a34dc2f18323021a397c56d86d31c7141be80086b9171a35fc6c28e3d164a1d6c55e8f3d1afa3a4c69a906f1f8642747c98551197238e2840cff317e63a745b48a5121023e4c7c88c2d195a32c465b8d1f021a36cc70a8d51112204641428e55052639e46ac506f89f24176174905c9a8b2bc481b8ba7204635ac5948d8f1c0a2f2c5e38a51179e3e4c7498cb1196e0a6c6d98e151ba20a14631502f9d3a40bc6aa4af9a06e2e6c6e98d771b222f8457c90011a8a2be47ee90371736374c8008af1208a37945d390231d3a41bc5b48e9d1a863f7481b8ba7204641545f08bcb178e))) (q (q (ReplayFast.packedGroup 6 0x2e3481a8d9b17322e5c7e98c4b1b163b4c6af8dbf17322e5c7e98c4b09a22e346ab81db1ae23a026dfcddd1b7e13445c68d5703b62f9400a8c730eb63cc46478b331aee2bdc64b8cb70a3e087c7fa8c5f14f62c4c83e86df0fe6390c12f901d17da2e7c78485071a3e2ebc7c98d931e72350c2638bd11d3e3ca476f4dbfa06e3182673cd1f1f192e7e5cf8f8c99bf087c66f8ce71f6937c65898c851f8140d67428c651b36381281bc21f1aa534ae6958e19206d34ae7428c651b3638126bdcb431e1538f65948e3c95f32a6c4d28f229f7b39047684fdd9fa62e52744cd1b196e40a26a2cfd31895381e6ab8c37802a35b46c08dbd033e30da71acbff17f6023a797cbff17f6113a833ccf520cd3a0e41c8d569f8320e474a4ded832233bc7c24b1390ce30f2763c3850b563b1a724c4911d76392461bc02b186d391e73c8e471f0600ac7af50679bfa003455a8e791c8e3e0c0158f58a0bb3b6473286351cb1385e7428f069abf357c6f28e571d6636a45be8ed31c2e3a145b58d9b1c0a3dcc6ae8fd3172a312c64b8af717ee147c6328b33191e41746358b8d09a2087c8338c7f1da5419e6a980651d1a318475f875b1bba38a479c8b2d196e30ac853808f18b62c645a28f0aa0bb357c6f28e571d6638146328b7d20ba2e5261dccf11875385e6af8de51cae3acc6d48b7d1d0a2dac6cd8e051ee635747e98b951896385c632905d18d62e3410f90671abe379472b8eb31d0a366c10f8b8d08ba3a340ed8d711d0237747fa8d33157a38146328c8f1666325c5fb8ed31626429c5968ded1f82339c6728ccf1b8e3a0c3f980110dbe351c5f94fc19a662af410f8b8d191e2ccc57b8c9717ee0b0c7da8cdd19be338c67f8dc71f8234cc4f382e317e6351c62f4fc19e162c6479087031f82302c79790211d0633143f980111dcd419e6a98c60a0bb357c6f28e571d6638626f6cc6f08212c4e7428cb3196e376c6ee863b1dfd385e63f8ed29f932d447e44c3b8dfa37a25fbcbf716a230ea797cabd1ace1d6c7978e651c2e3b6283dc74517e5384e1878e129f3b32cc7ce4db59b6a41ea58fc5e906b13e764d68e8e9b0b301424a80569da73b4c7598ef31cad3ebe1f68d851f5d35ce72c8e5a9b4f19247c24d318a3e3a046988c3c9fa73f4c56b8da69de72e6c6f24e0b8c923eca6c5cb9b1bc9427e5c6909f1aad41f6548907c97ef3a742a8841117e62fdc6c58c0f18262d4c7054c3b8aa230ea5d7cb47169a32aa7e7ccd920713afe1508ebf1d1941865c6866918d141ee5c682a118d23afe63e8cf7001a37f2834cd49004a38e277ccdc30525352e37e9038a00b34c46f44fa399363e8a5ddcc0517753c9e092827f1e6d3f167e28c649b4b36946324f079aba3f147b94c898c92318a6e3cbff17f23c82769ced31b8e31947a68e049e9313b42288d8ca1272a247524dc79d0a366c7028b6b1b522df470c8b951fa63dcc6ae4e3d99623eba81cc37b160539ee28f86491cf630f2769d0371da63a146cd8e05171a1ae45cd8de51aee2dac6d48b7d043e40e410f8e851b3638145c686b91c7a2af400a8c731ab6219c76a50399ee635747e98b951896323c57a851f1fea354c7468c610eb62af40ed8d7d1e3a35c47408ddd2072317c4a686df1b8e424c5288f491912097c1908f0699133a745c686b91d1a32243ad5093996e35ac5938c8f1f1a2c4412f90931aed3b4e6328f4d1c09424e6998c8915c2351e74e82c31cc23b9c6628c2c9b8f2ff45fc8c0f1f2e179a644cc8917e6371c79b8a911ed9371e644830d1ed941f61868f36a073087c35c8e8d0eb637bc28f8d6b1a3e0fb46ed8cf106f63d6c7da50a7968e2d347874bcf833635425decc0506b131967b98c64a0e33e346c2c7691f1d354e67d8d529fa73f4c6d34ff5843e3b546428e8ca06f3a145b58c6b1aba366c7028f7298d73f4c6354f4d9d0a366a7ffcd7717be2f6c7ff500d8b5e40325e0cbc1081d41565a18ee0974f0c846ba4bcd979a3f2c5f08c35174e41547a68b8d1ac13d365d38cf71e9a2f347e58d5f206e2f845f98e9d18a238cc7158fd71d4e3fd45d38185180a41546fe8c170eaa0ea463381771b093d3681b8f6f20022f845e68fcb17e63a743c78e331c562f7c7488b35174e35dc6288bdb1e9a3f5c8388af1177a2f3c53b90a6979b2e9c5e690550d723a040068c7d1d29358635c8e811ac238f26dbcc5f1af13d6e66c8b0299ab33dc7408d3118f13f365a18fcc9adf35bc613505f9d2a32743844dd39ab2169c7464bcda06e3dbc5d38d771b2231445e68dd32002282c82f8b9b030a18fc66a8e53204e38ac7eb8e9d20e32bc45cd9037131e282c82f8be120e200341d48f5b1b6e40e483e8d3518ce371c6ba50719d022e9a66acba720aa2f245f08bcb0cf233540c487c713163b745f28f891a8e41c27b7cea91eea41147154dd39aee364481b8b9b1ba640047b790930f1e2a1c74e8e5318a235dc6c88c6f207638ac7eb8af1173640dc5d38ed3001a3d6c6e190391a8e34d45dc8dc71e4d3b4e7408ba6a1273dbc6b59093206e41147154dc78d36371a7a6d0371ad6424c8228e2a9edf40dc5cd8dd320022f346bb8d9118de2e9c6288af31ede1e3c5438f4d0aa240ec7158fd7145e2fb47938ff51952325476984df1dba3a027b7d0371736374c8008d771b2231bc5d3905518a2) (ReplayFast.packedGroup 6 0x320420e8bcd1a2e37a4854861d041e3acc72b8de51ffe3fe48088be117e634cc74d86df185937a66f48d6b164e3e746cf8e2b18ea0dc48088bcd1a2e411c6b58b271f3a367c7158c7506e22f3468b825f1db640645b850479ee240042948edb208e2dc26f4cc2d1976378c74d8e8f123602bc7748f8f19aa3b6a5b8cf89156a31cc8124d9f979a31447ba8fd71d52367a812c8911879367e3d490009d372f845f9901116d22fdc1dc8bdf17b632ec6f18eef1d22330c7004fff8c3a083c7598e571bca40445fb83b917c22fcc6b58b27162e320420e8bdf17b63ffc74d8d33082613e47748c2d197633147778eab1d222d8c7008d9f168232fc8124e9b8c3a083c7598e571bca40445f08bf3186a2da45e68d17212a3a6c25e8d55169e354458d8e1b16e1317e7698d4c9fff40445f08bf320fe30b461a909909f24232854cbe117e62f3462890071d7238ac7eb87a9089242a46288eb91c562f347eb87a917ee056c6b58b271a2e363c702818519ee3a040068ab51ca230cc6398fff17ee056c6c78e0517922f1c4338df51a763b5a7ffcff91ffe413462f8bc9178e34ec7674c5f9f3a36cc4488c3d17ee0ee45f08bf3179a345c69986df18be37a46168cd91976331468e8d3f1d5542a681190111ff2219c854907f185a30d484c908ca1532fdc0ad8d6b164e363c7028f9d1b6633c485484911c8237d65938f9d1b66224477b4f559eaa37d482b8b2d196e4114715909b1bca2e345e68c511fae2c445868d1717922f845e38dd718d235e46db8ff3002a34cc36f8bf717e6380c0ad8d471d9e34ec6388ae118ad375e5e68d172096219c6eb8ba9092137d65f08ec9186a2f847648bf317ee40445e68d171bea425480f8ff9185a2e3473b8abd1afa3bb462c8c1f20f137d65e68d171bea0f946f34df59bea40445f08ec917e62da45fb8f55179a345c616907f171a39dc55e8d7d1dda316469a8d791a66420c5968cb7077229440cd8f8f16de30fa841cd512106316a812d02515db2bb45748f0aa04b3b245fb8b1717a2056c6388bdf17b608ec5708ee11d2238026f3cc051bcd37d67aa8d211bea3fe476180151c06412a7aacf55179a31445f0902520463b6c8088ec917e63ae47838e2b1b96083c7598fe31fae2c447c08e3f1f0240445f08ec917e62da45fb89cf190210745e68d17171a301474a9043210a2f947608ff914de170c6f182af1af235446998bae9c7f30b468886b907ca31b27c0cbe11d922fcc5fb9011179a345c84a8ff9203e30b48488d55171a39dc60f8abd1afa403a80fcb69105e1ed480f4f3196863cc2812ce951ae22f3468b90251ced3a565e68d1703b61ae474a5025979a345c3ad9025030a3e22812cbe102ee02446334ec3979a345c35c8e94975339045d44f55979a345c5e48bdf178e2f6c5c68c691af200547018f551d9e13fc7614df59b1e385471b8fdf21372f3484d8c50a10733045a280251e2d300e5b48bcd1a2e300c6aa8b4f1aa2420c1578708a107251c6e18eaf0c0e420c7514c039a06300c6e2507f97be2f6c1878ffa98af315c83f823a97372e6c59a8df51d222f748128f809c272e6c7c04d779c2635da721ce431aed37e65cd8df899072e6c6414e539ca638fa71bcee31c6d30665cd8c18988f2e6c6234d4d9736353279ecb9b1e793c965cd8f249ee337847b8501b973637d2637cc6f1c7d37965cd8de499032e6c640507f98a22c146974c5798a22c1c6974fe3979a345c7f1509b84be34ba76fc25f1a5d41ae71f8c6f20d6394c8238c2c9f93414c0bb80911f913a7e5a88b531f712f4657e8aff1e1d415e6c790571c293f3655c8fcc975f207c6e74f098d1e3de2622cd0d18892e7e602835897db09dc5e24f3199860c3c1e38ee09b7f2c9c7ce4fbf9f7e38b2752c83f0cae3a8a5cace97172931563d48ba69ce733ec5804ef599260044662891b1de92fa65da862e9e0b3c145f48e2c9c7719246de4e7d980629ba7a9cf531cfa396471d4c6b97d631aa56bcd5d185638147b95007a00e40027c0cdf517e618b26c8cb7d1b52312c7e98e851e0d2d7e59a8fff1e5a40d283dd07b1c7e2d7c6374e3f882238fc5ee8d771b2240d47b68ee49c7f35dc6c890351c7e3b926f0caa51dc6378256acad515a22a2456b8f809abf2df46d48fdc9f7f3de42c24fb7960e3edc6974c2b9b36392c6e54f2d9a1e3dac7a6cbd71d212ea65d48c3c9da713b46c64ce599ca37a26a7ccb31bb540c65a29030982b3c2c1008e8e97472e346348ba31aad39866e183589fc332c47f04f019cc23c02765ccfb1d9540d681a8c151bca353a5b5cb8d1d0d3ebe6588fae9a9f40d46a78e571d662df46d48b6b1cae3acc6d48b7d206a30346098acf1c2e3f4c6258ed308ba01947a68c6b171a147c10f8ff51d1a1d6c55e8e291e5a3ce46be8f1d09da2884615894d20fa34a40478f971f7e2edc6af4b6b972a3f4c7428a8916d639cc5828c551d49357e347885a9e9b395c7598e1918ca3d347024ed398fe3b4a6b0c4f51d29383e5f2836e9de7366c6305035a06a3acc7798e56a06b2e5c5cc9035172a3f4c7428f069ceb30f47078e749b1733a46f45035973640d47598de51cad40160c28eff19ee4012695cd091ef140d681a8d2b1c2e3a145c68d9b17322e5c7e98c4b1b162e3409e8d609b173774596903718c140d66958e171d0a)) (q (ReplayFast.packedGroup 6 0x2f8272bce151ee62e645cb8d5d1a8937966cf8765076e3c846f78b891ff63c7a758cd2f190f2e645cb8d44a10b394c842900f96a62d3c6078d54a10b367c5f0901b083a38bc7254f9f9a5e3f72786cf9f1e193b5e6ae8c6a9ea7380c7a984e31dad31de1348d0319fe0c8c7824b7f97723a745eb8bf2986b367c74e8bb91c2610747178fb717d53f765cc8b971fb92ee674e8f6d18de303c6098bb89edb40d459a8fed97b22e747f68bf29a531f6445c8bbb1b2b36546de4b8ba1223a747094b9397d62b54597830f197631c418f90929a233c646be8bfd10b5417649a82cd20b9320e5ee8c83166a30b47094c8397ae320a617cc6b1fa60c7c1118c2e9f6b087c7da4df18cd237c2636cd1118d931565788c549f5f2ca47d74aff99f62c02849ce2521253ea65a68fa89f572bfc7d54fa7969a3e9a7d0cb4d1f413e8e5c98fa297fb2ff45c58d289dcb3b9461a8f6c97e73b945f98f6c97c330d43164b9d97e618b268acd1517392d9668a8b649a6317ac6984d4b99e2352a7fac4d11fe933562f58cd49adf0a846b74dff9a4e37fa62acc9118a92e9e6488ba6a05711248154fe196523f827e4cfc90e893f465f58fd0979b0ba4191894909da181c6c64bb38f5235d27adcf5b1da13fee5c88b9316053d3680d8f4d19052f6681a8bd917ba3fea7aad01b0c5a3a446aa8bdd17e53b9677290359b3e40d26bfc5af1ce53b2665c819b18853fc66778ff09b3f367c7648c051afe3d546808bb31d92367c5e68d1717c239dc3ad8e2918ce31fc35c82af00ca023a7aacec9180a367c5c68f551a2233445e68d1716fe33ec73b8c77157a076c6be8f1d1e422f9414286b9210a403c1458fa314de307c7cb8ccf190e10d47584ec997c230d47648de51cae3acc1078c511e0e38cc7158d9f17be426c75f8d9ea137372c84d904b1c85367e6cf8e2b201a38ce7198be1186a394c76490269b3f3d545ef8be11b3e42a47fc8f5519f642a45f090231d020ea476e8ec31d79408e8118ec9208230d27fcce431ff241ec5f98c3520b2408c7e4800d1b862eea6b2c2af1e493b0e5f0853708a2319a6bfcbcd1a2e1ae46bf504ba09635947614fe9971a3fa275fc185171a1ae475f504d99723e3a82cd0591c5642a474090229af732646bd500d9eaa33ec8064f559eaa41347648f6f2002415c111831f18ae4114715504d9eaa31448268f551b1e3fe46c38d9f1c563f7c5f08c5f20222fcc5b48c35179a345c8298c27001a370c640841d1d7218741078eb3211a3ca46168ec11bc6170c7aa8d8f1ff2361c6cf8e2b1fbe2f8462f901117e62da461a8bcd1a2e414c613800d1b861d5467b8c81083a3ae430e820f1d662fdc4e78c051e52305c1ac8ec11aa23c941f2881f1cfe30b4774908b211d41367b79057209a41148008e571c563acc7eb8e190446315a846cbcd1a2e33e4629800d1b863014831908ca11f13dc6e7505397c22fcc8298c349b1f40445f08bf31b1e425461a4d8f9eaa363c847904f17ee317c640841d17be2f6c7e58eb90c3a083c759908708263ba47e68e911c01423e70a8e372152423c7ef5087979a345c5f090871fee12f43038ed3188d3f2e7aa8e2b1eea3aa47e59000a09f413c7aa8d8f20763acc107861d200e3ae47158e15063e315a81dcf551cae3794808903b16f23ae47f98ff91b3e361c71b8edb20fe41aa81dd04f1eaa363c81d8e571bca404469d8be117e63d546018e571bca404469d8be117e63d545e68d1717922f1c67b8e3119ee34ec43390149c633fe46cf8e3720fe30b436f8c53001a39447184c039db642a471b907f185a30d467f86df1b0e300c7fc503ba00e3ae47158e15063e315a7f9d01117c22fcc84a8c3496f340445f08bf31eaa38ac6cf8ff9212a30d26c3cbcd16fe361c5bc852904be3fca827cd3b17c22fcc7aa8bcd1a2e363c5e48bc7209e385471b90571c663ae46cf90a91ff23b6c67b908910ce38c42488e411dba30f45d58f86a11f3d5471b8d9f20ae3fe45e68d17211e3af280acbcd1a2e2f245e3901518a5413e69d8be117e63d545e68d1717922dfc5e38d8716f2088c74b8f6f202241fc6168c35203e33fc36f8e31092203347208f63209d3fce7b88e96a1532f346288f751fae3aa4224900098bf31447aa8bcd1a2e363c5f08c5f1eaa42a262fce151c6e415c7198f751fae367c7648ea91ff22fcc80084491fbe42248478ebd8a1233dc5e68d1717c2219c75e8c5e9f97088c18f8c56a1532f245e390a91f963b246378f6f20023fcc8548ec91ede40047e58c6f1ad62c9c5e68d1717be367c2948e2b1fbe409c81d81851d0233dc0ad800d156a0ea46e18c3318e63d5c6bb8f9d18ea224481286df14f6401466c8b031a3a169c7ff8f989fe73fcc74d8d3b1bd22f346288bc917c22f2c5e384491fae219c7158ed7204e0cac066886f1ca635f45f28b1b1d2612f479e4de9a046219c6f44e9b979a314474d8bcd1a2e37d40ad886719ee3a0475e8d71177225747a44df59ad6363c7028de51cae3acc67b8e81041e2ad430e8c731be93a6e81184491fae41147154de9a02a3a027ffcc291e7135de7e58bdf17b634ec6bb8e5320d62ef2854cbe117e642a430e820f1d66395c6f290111ffe41fc6168c35203e1b7c8464fffa15218741078eb31cae37947ff8ff917c22fcc8088b6917ee29440ad8d6b164e) (q (ReplayFast.packedGroup 6 0x3b74679901317d9363e6838d5f19e639ac622883f1ff9357e6a7814319222cd40a18d4f1c9a38ac7a6841d1abe3ba46498f9e9abf353c7598e851e0e2b7c6af4c9195fa39347158f751d522cd47a6841d160e323c64890931dd2414c7598d8f1c0932ce2f88e2c9fa73dcc6ae8c8695cf1a6c75e4fc5966a3d3420e8e2f1c96372c7e24daf95ce36ba6a7c6df19fe2cd47a6841d1c5e392c30e8e4d1c562dfc6a78fd31aba3f5c7b98b331c0a38547128b17202617ac8538cb31b66224431d8f87156a31cc61e4fd39a9e3f4c7128c651fba321c67f8cd91b0631aa712ce4d166a3d3420e8e2f1c0a38547128c2a98771cd432b8ffc9eef321c28f8c3c9fa7321c28f85eb1d022ad46398c3c9c4b2c5c59a8b7f197a32dc8534c2f985e088c18f8e249a9f353c7398fd31d6639347158b351e9a10745bf83b71eee3ba461d8fd715a62a2473d8af51a2e25245d38f2c98772cd47a6841d1fa63acc7bb8ee91cf21d8c1db8def0eca30ec6b58d4f19a233fc5bf82c317b22d2c5a38de30ec622b46a78cff166a2dfc5ec8cdb1a0634146238ffd0b8a264c7518d4320260ba46128f2d1c3a3fe47028c651e7a356a6f1cde31c5a39ac7d48f2d1a86404c7928d01183a2c7c691883f05fa3ff46ec8eeb1ef1348e4568b3516fe3e8c7fc8b8f1c0a3c7c79e8c649dd7265c6918eea9e7b315476a8c6a9ff32cd47a6841d1c5e392c30e8b7f14a23fe46154f779cf21d8c3b28d4f19a233fc59a8bd91a0e333c7168e6b1f523c946808c1f1f460bf46b94ed99a0e353c67f8b3517b23f947fe8c09188a01f476c8f770ec61a6c7d48f3c987730ec5448d4f15a60edc57f4c3b9fa63acc7268e2b166a3d3420e8b7f18763f5c7628ee9182e345c4a4908e982f333c67f8ead115a39ec7d24c3b9a9e33fc61d8e05182e3f4c6a78cff1d662cd47a6841d1e523ba46678b011cf222b47688ba11d59305e5af8c17192e353c67f8b351e9a10747178e4b0c3a2dfc5ec89b7185632f48538cb117ee36ca60bcc171bc639ca847d01d1e593b1659a8b7f05862d2c5a380110fe63b1260bccff1c862d4c5a88ce91a0634147568d491ffa0dbc6a88f631d4b17141748ea297ef2fdc3b28e791bc61d8c6818d051e4a3ff41748ea497ef353c7f84de3966a2f643b28e790ec638b47d482691e49353e4d28a9b1ff93ca659a8b7f05862d2c5a3801109ee3b1261dcb3516fe31946438c3b1e5a407468b8e7a9877321c4a48e7a9fa72df46d48e851e0e3f4c6258c3b1bba357c64b8b3516fe32f48538cb11bb61bf465b8ef303223ca436f8c89076e39e46f788ad06e23d6a61dd0131d0a3c1c6af8c971e522df46d48fd31896366c7028b3516fe322c59990a70bd6314c0068ab51cf230cc6398d891876353c77950139c862d4c5a886a70c62404a794cb3516fe32b467c90a7197a3772846c55b08e63ff2640cb3517b23b945f08bd71c013426604875b157a076c5f28b1b1e7a25f46844ad397322e5c5694fa597322e5c6664b1f97122e147904c07980e2c7c684cd09097a3e92829cacd1ee635747ee4b9595122e645cb8b949daf3dcc27a8ed6a023195c5ef4c5f9d7230d40ad8e051c2a36fc6d94e3d986a294471e4dff9d6637fc7744d879ef6251a6c7ce851b353ea67168c211cd536566ca83589b6336c47d48f50a08b1d6c00a8def18af31cc61d4d739e36359c6b95035871a0d625b1ceef16c63aaa61bcd9f186d381e6cf8e069f6f367c7db4d919b3e3642796cf2d20692b5e6cf8ad69857367c6154af99b3e2be270bcd9f1c2d419e6cf90669c8f367c7234e499b3e39227f7cd9f1fdd343e68790349e8b367c7a24ad39b3e2b4a7b5cf6b2069392e6cf8e4a9b5b367c6d64f239b3e3c8a7afcd9f1ebd3d666cf8f5897c7367c5f14eb79b3e3ada700ce01206933366cf8ccc9e3f367c78f4e859b3e3a126eecd9f1bb93b666678c4500fa24d476c4ebd98163e925dccd9b1c0a322a675c83918d93e8e7d18cea9d3b1f645f94e3b923639ba7daccf11f6940de5c690369ac70a446e08d631c753f6e4ea8f789a57302c3478d2a9a97301415780569f6b0dec1b8851f171a087c7da8fe899b32e347fa4c3b86e230ec66c8d4a9f6b3ed43ad8cd91fb530d661a845d1d3a2ee428f8e531d7a2fca82bc2692149400628f8b129d7b0c3454887d91b0a2f9470f4f09981234147844e45855e3f9c722840ea0f7367c7f787551d0130d66cf900d083a38bc725861d1d7230d472b907b1fde1d9261acd9f201a10747178e4b0c3a3ae4715904b186a3af45d1cd9f1fde2af45d14c359b3e403420e8e2f1c96187475c8e2b1eea3aa461a831f0446424a7b7cae1212541ee83d8f6f132636f27b7ce9d17722fca82cc4491d6141ee5dc8e9d2083067c5f94ec385222fca75ecd9f201a10747178e4b0c3a3ae47158f751d522e5c74bcb991d2e312a80bc2df202d408e6cf8b99172e3d127fccfe11b6540365dc900ca153323c12f901c9fdb3fb481a4b7fa06a2f6474e8b7f173a3802726cd9f166a3ae47a68e4ca04f370c58d500d9d3a384a7c4c861115e3e22825cb051d613936726861c9c871d147b68c6ea137367c7e08fee9f8f3f1c81a4ffd9ffa40d25efce91203539f65f0901a9f37367c6028c0f12fa12f47cd8dc31ebe0d645f38e7c9c672b4456782df04be344a628ce53201e) (ReplayFast.packedGroup 6 0x3772799cf3320fa3c9c6ea4fe99c2e04f47f481db1ae23a0270cce5318a235445b44e179b22385c6358e191d0a31946cd8e049dff3f241ac4d91951236426f5cc2d1bd630b45ab8eff204137ae6f58c0f17392c0e14888b91b7a374418d8d849e3742543844c878c3a3ae47e2cc8b214e38ac70a8d2f0c9231ac5c688391c0d429e6078c1319993f7661a8d6b21223d546a28c351512350c6b58bb31fba429c64587b519063db47ef8e0518563bd46278c1f1f8a3d347988cc320aa385469d8cfb1ce60b5468a4fc59ad62a241e38f4ca14f303c5f0901a9fbb303c0bb8fdc976730d45778a2f191e2eca7b6cb4d0a523db27eecbe120353dde5cd8f4c9dff304c5ce4da596d22b967fe8d509fcf00347f3818515ca311a599cb331b49391e5ee8495180a103c3da882f188d2d1e68182691c593e8e67e8cd117ba37342e2883f1e4a34047d14fb19a0637325bfc3b91869395e4e78c349a8b0b0c61a4b4d94a230d259ac15b1869414e3c78c3497232e3c5c88ed09e073eac6554bad864630f45d68f02a0ef41dc5d28bc4988306dc54889ee9b533b742f58c269d072e347414daf88ba06144f74c3b8c9236f2666cb9b1e993f9e3538fe69def33ec5cc8b9711223bdc4568e791bda3332617cc2f18d5416682c8f6c9fa32e145c38e8c979f001c720876312923e9428f8c3c98df40845e78c6e9c9b36cc61584491c7935266078c131aa2352274fc3810c9a3cda846cc3514a22da46168ec91aa1415e6fc8c8320ae3d52721ce4b0c393ff66068d54a0d330141ac501f9692407a637d06918dd41ae5a4906a9d8f2d247634b7b96922dea817cb49205d40868108c6ea1332d2484c50899692422284acb49212935565a48d549bd737ac6374d499a9231ba788cb491e213da65a48f68966f2d2459b4f2b96923caa7a5cb491e952d565a48b549e2b2d2478a4b6996922da27d5cb491f553c4e5a48f129f733ee46374e399c7231ba616cb4918592b963188bc497db33b45f64e3b998a38ea7b6ccb916623e4a6b9c66f205b33048164c8399063a4480d4f5596923d52637cb4918dd32067e38bdd1e492d265a48c811ae631aa62bcc3318ad32066408f6d15ca3ff45448e43211a3a7c7268e2b1aba3f447eb4f6d9ffa2a247b68c3b19023f245a48e43211a3a7c7268e2b1ae631ac6ae8fd71ee636bc6568cbb1c2a36a47c18c4120ed35ce7fe8c3b1ae60c6c6b6813d1f813ff66b99023063535ce7b68c3b19023f246b987d911923ff27e8cf731b5e32ec70a4da98bd630ea5a4cc3b0bd6390c7268e2b1692412c6d48fd120a6381459a8f4d083a38bc725861d211a3a7c5a68cb51b6635145bf8e5697132e245c38264969b30ec5a48e4d166a3d3420e8e2f1c9618746a28e571c56412c6d48fd120a638145a68fb11b652dfe7d88c3a9a8b39347158b49209636a41118fd09b5330ec67b8b491c9a360c7158eb096fb2df46d48e171a8936be64b8b351b5e2dfa5a4ca89063e30ec721908d1d3e2cd47a6841d1c5e392c30e8e4d1c562dfc1dc8bd916922d1c67b8d831fae31947028e151c8e22b40068eff0bd618ec7bb8c531b6634cc6a18cb51cdd30ee59a8f4d083a38bc61d8ad71fba2b7c59a8f4d083a38bc7218c3b1856423474f90a7197631847258dcb196a376c56b8fc5190e06446318e79115a0edc6f787651ace3c6c28f8fdd15ea32b46ee8eb316fe11747ec83711f6a3cdc68b89491eb62c0c72a8c6b142a35d4796810919b62fd462a8e591a6a3ff4774807d1cc93f1661d8fc4a14f2cd47a6841d1c5e30ec56b8fdd192e2dfc8538b331f8a30ee6408c3b1aba3dcc7218b5316a2393476f8b5f1e0e2cb470a8ae519f6357c6b98b1b20053c1e61d8d5d1ee6390c8468e9f19723c1c5728c911c4a2bf456f8fd09e0f30ec76f8b5f1e0e3a14721908d1d3e32e459a8f4d083a2dfc52888671b4637fc7268e2b161a34ba6ffcf931a8635cc2f489471fde380c5448ebb19260c346ff8ffc9abf0c6c6e88f829b4730ec6ae8f731c86423474f8cb9197a2cd45bf90a71c4a325c7398a891fde1d9276fcf071d0a3acc6ae8f731c86423474f8cb91c9a38ac59a8f4d083a2dfc1dc8a5116922d1c2638ddf1cde34ec699891b1dd23b7c5968e151ce60b546d14edf9dbe3e4a6d1cdd1092239a2648ce4d166a2dfc0ad8d3b15ca31c470a4d7386b21c246008d72987730ec7ee4d73892a3ff261dccbd1c86423474f8cb9166a2dfc64b8adf214d3de603e8f7895cb0a441c68ffc9b5f2ccc64790a6962b2c547c94d4f99fe050c716508da11a2b7c6a7508d9a9e328c57e8fd1211a2cd47a6841d1c5e392c30e90531c0a36cc5a6cb3516fe1bc45a68b4915ca36ba7e8ce4d1c563dd47548b351e9a10747178fd0a11b423461d8d731c9a38ac6a78c911d613f468498fb71fa12c5658a8f8e9897368c6254c3b9876357c6798d4f192a2cd45ec8d071b1e38b47d48e6b059a24d462382fd1cb2307c72d4d739a9e2b7c5444c3b9abe33cc6a78c95000e39047688d4f18761bf46488e4d1c563ac2846d08d190130ee61d8d4f1ae62b7c5444d739a9e32546af80071c8233cc2c28d071ae6011c6928d1720261d8c6228ffd107e3d0c73c8ca3166a3d3420e8e2f1c9a2dfc5288d5b1c0a3b6461587271cae2cb46738e549ae7359c78d8d731cb2146461c5013800e))))) (q (q (q (ReplayFast.packedGroup 6 0x3dcc6ae8c7d18d5426e6308d6b1896372c6178ef298c33dcc6ae8c6b18ca392c30e8e4d185e318263ecfd3151233c46c14ed79fa62a246328f731aba219c66c8c6b1dae33c46c14ed79ee6357476b8fd310ce33646358d6b18ca392c30e8e4d185e318276bcfd31c963b5c6e58ef31ee635744a49001115a060463e909b185d3b5e7b98d5d189631ac76b8fd309a22dac00a8c732001312e7e98a8918ca323c57a8c4b0892399c6ba81e720a5312e5988b2f18953a7e83e8c3d1e4627dc74f8cd318122f0a7f3ce0117b22f5c7724be1a14e406c59a8be09c8b429c7094c4b9856318270bccbb1972385a5cccb99172e312a666c47317bd2bbe5778cff214e39f46028aef17be12542398ccd081e370c8538e7d15de2a246c18b2b1c8a31947f38fdf1df133363da882f19993be618f8e1496572e9467e8f831cf2374418d8e4717bd39166fc8a89063e3ebc8538e7d180a2bbc7228c7506f61bf47098cf30a522cac5b4901f16f63e4468f810d1aa20abc08c8a6f1df23952722ccff1c2a360c6454aefa14e39f46418df915de282c722899d152e369480d4e459bf22cd46028f6d15120c7c8538e451c9630c40928d2d0636251c6e88e031876384c74c8c55189e0b547674e9999163a6470a8fc91fbd2bbe6418df915de267454b8da520352bbe5448df916562bbc6458c83063e3db477a8fdf1c2a2f7c61a8dd106362d3270dc1251a5a386c7674e99991638546d48fde9fb734347ed4ef59bb236a459ac7d917bd37668538fc91c252e4e1e3905495df2bbc73387a920a539165448e4519ee372c67d831f1de5391630e8eb91c563dd47548a891b06322c6978e051b36372c7228c351c2a2e4c7a64c359ce62e961488bde9c8b429c3b28e79001a39145e28ba5184d39160bb80911e493c5e0cf8bde966732f46e58b329c7736bc78f4b4d8fb236127b7cc83211a00947fe4bd585222f525e8cfdf1fc231d2576cc99164e0c3c65d8c7115da3b845e88f6ea0b32d3482c4b15969a2c525bfcb7f1c7540368068f171cfa350c0128e451b9541365a6904ca05b40b461a4d739ae630d25b1cb7f16c53f865a68fe09d6737647594bd197a230d2764cb4d1d91405e5a69016a15342a461a4b93966a2e4a6bdcd7b18692bb65768c34a06340c461a4d459a8a3bd282ad05518693cc67988c349f9b3f3461a4c5598aa30d26dfcb351b7d3a265a68e889f5f2d347d74c9f993e30d2780cd451e01364e5a68d92a0532d348144feb9fd630d2848d0911869407680e8c34a05740ac61a4ea79d4e30d2770cee1186935d66ba8c349dd33ba47594c43969a310a760cec11d653c3e7878c3496cf3c5c61a4f0b9e1630d2624cb4d18913a3e59a8e8e9caf395c5b34c71966a31c27cacb4d1f293e4e5a68f929f232d347c84eef96fe3bba7c7cb4d1f1d3e365a68f8c9bbf2dfc6ef4ee79a8a3b9a6e7ce571b9d3aae5bf8eaa9cdf2dfc7374c4d9cae3132829d0531d312d265a48d9f11613ab645687631d5a33a47824e85986a35048468ffd004a35ca5bec51f1c3d358e41c8d62993b361464e8e82994f32946538b3e9bbb35146528ca31dcd364639a8f089c2f372c7794be38cae1cd45f14eb39d66385a6d4cc0506b236a418d4e179c2e2e946c84e179c2e36446ee8b7d1d0a2d345d88065171a20e47468c7d0c0e076c5f28abd1a3e3fa46a98ff519be3bcc5968f8f20e2350c6408d43064637dc25e8c6e99033dac6408d0116ae302c7908da5032a29bc6284c8199022af26c8cb4d166a30d470b8ddd1b222df47428839192e32f46ea8bb5176e2c646ed8bff16523ebc71e8fe10e5a345c6a18b551de636fc56e8d3b1d1a3c2c00a81db16b63abc5f2840f1ca638646aa8ffd1ed6423467f8323168d2ffe61a8ddb1c2e37746c88b7d1d0a3fa46ea8b1917fe2ed464b8cbd1ad62bdc5678e071de62cb46bd8f0b168a279c2d2906d1a2e20e474681db17ca0054639875b1fea147c6998ce31e7234dc6e48d0916363e6c60c4dc99cae37242dd871f1b4a373c7b5506d986a385c6ee8d9116fa3a146ea8acf1ad62bdc7038ef3163232f45968d7b17fe38647008bd71dc92d5671e8d171aa5372659690711e59381e68b8bb51aa52b3e6ee8d911c2e2df47428fe91baa2c646ed8bff176a20e45678b2d1de619247034acf969a30d46b58af7192e2b445678cbd1e1637247c98f8d16b6279c0fd8b5520da344a6edce851bb62df47da8e169fd332c47f48dda9bab2df428f8dd5182a3dac70b8df116f9362e5e78e2c99c7338c6c54ce599ba339260ace1716fa20e460a8b7d1d162a447484e8b969a2cd47458ddd1fc2350c71e8d171c2e2df47428e1910722f046a18e1716fa20e46ee8d89169a2df470b88391bba3b246f581f118d936266d28b57004a37ac6c48765076e38a43178efd1ac92f067798dbf1a762f0424a8e90982b30545488e90982b0994714875b1b812f063178e290eb608745e08e8c9b4b35246d28b9c9c332f846098e189d173a146ed8e171f6a2df2795cf2b0e663a2a59fcc35166a2cfc59e8c149bab2d3461a8d911d0a2df464b8ddd197a385c6ea8b291f5e376c7f49071021a047c5dc8c8f15ea42a412f8f0b1aea3e4c5b08ec71e2a3df47d58b3f1e1d37566ee8d911d0a30d46b590a91b3638146454fe9996e3bcc10f8fd8a0e32d348384ddd9fd2) (ReplayFast.packedGroup 6 0x36946c38c1f183637646a18ba51c563ae47ef861d1972392c5b68c4f20462c0c5ef4ba598fe385c5d28d1b1c8a429c80f8c831ef237e45c58f55203636946c38c1f1bb2350c7e28e4b18163f746fc8eb118aa34525b6c4f712362dfc5b68dce9a2b313c7398cfb1a293f167028c831b3618746e58eb919723db47e28f9516e631345178c871d613f1612f8fc51d61385e7e98e05214e391480f8c831ef237e45c5901b1b4a37646a18d9b1c2e429c722901f19063de46fc8b8b1eaa307c60d901b1b4a37646a18e4b160e38ac71b8fdf19762cb48388d1f0b762dbc63a8b7f189e0b548118a891b8e0a4c82e840119c23f3a583cfd31c8a429c80f8c831ef237e45c58f55203636946c38dd91a863dd47548b0718163f747b6904b1fbe38545758b2e9c2f18746e58e171d723db48148e2b1c2a345c12f8b2d1a5e3ac48388c6b0b763f048228db2a047408c26f8d9895d71ea47584b2f965e2bcc829831f04462baa583cfd31d922c1c7ef8e1498173dd47548b351c963914853901f19063de46fc8b8b1eaa406c6d28d87183e306c6058d431a8a412c5cc8d69189e13dc48d8e571b9e345c40f8e21186135a616a8d99129a35a47344d459c96429c722901f19063de46fc8b8b1eaa307c60d901b151235146278dc7126a36626e3cdc31b8d2c1e7ba8ea919762c9c7a68f31061e2a245838c711995361e60f8c1b203e3de46c38fd31bf2170c641831b1ba216945588ee719062ac42d285e9063637446b38f4d19863b841878d7f1c6d359e7e98ab10b4a359c6e88c531eea3aa46fc898f1ada355c6fc8a891a8a36646274c539c96187459a8eb91e9a330c770830f1c2a30ec8114ee79862392c30e8b351d723d346618ee1061e385461d90229b0f2cd46c28bde9aaf412c5cc4d6d9ada2e340528d569ef342547224d0d9a1a3de2600cc011a1a01f46c38b9e960f2c1c7cf4aeb95d6424a76dce05197232d476d8db29997412c8494c939926075c6658ee698c718c467c8185178a34ac3aa4ad39d522b4c20e8e2f18c53dce7218f7495a72b4c7b98ea91eea38ac7ef8c531eee13b4709800d1c1a3e92709cc531eee429c7098f7315a63aa47ba8e2b1fbe42247c44c539ee62b4c7548f751c563f7c8538e131816218484490a719ee314c0068dc31cfa2cd477f4ad395a638bc20e8f3f1ee62d5c7bb84ed1292219c69c851f200222b473a8e5106aa2f846ce4d3995a638bc20e90a71cfa3dcc811831b15a638bc20e8b5716363dda5abcf73097a2b4c717841d18162d5c7548f75214e384c79f8d391cfa4254690831b0bd2408c82b8a891e9a2f7c7988d291c6d34867b98ad31c5e10748538e13212a2cd45cf4ad398c63aa279fcea91e7e2b4c68b8d6b1ee63aa48538e131eea38ac6908b591eee423460584bd04d242940c08787175934865b490a71a4235442768065210a429c7b78bcd204e39f2842cbd111224214811845d18b9421618d8b1b1cf93cfe20e8e2f1eea38ac75c8e4b0c39318e725861d1d7238ac7ba4ad39ad63dcc7548e3d15a6350c6318e2f083a429c7098f6f1eea2da47158eb918ea18741b88f3f1ad6429c7098f6f1b2642145958e369e7f354427681191cfa2c6c1578f3f0439318e7548f751c563ae4725861c95a735ac71e8b291ee63aa47c98cb712923dd47158e3718ea0a147ec8ad3076e318a7b9cea91ee63dd4590841d214e384c80d8df904be2dec65290a71c262dec12f901b1c5640748548ca919462a247f58f951f262b4c73e8da5165a0edc2dd8e3718ea2e947f84ca59ad62ca46524b219d523dd47158eb90c3a38bc7254ca59f263e446528ca3021a36940638d7516422d9a7b9cea91ee63f7c75c861d1c9638bc20e8bdf1aba2a4422e830d1d02147c6b88e1e9abb429c811831b169a39f27b9ce2b1ee9390e7218e2a9cc739cc7318eba9d7f26746d24e059c0a3f4e7e98a891d7e3dcc6ae8c4b19ee31ac6c18c8a9c87390c75c4ebf9d7e312a6e3cf4d17be36141e38d3b08e641546618dea9897312c717841d1ee635747e98bdf061a371c6358c651ad62a44577886715b3147c4a4845d15b240ca632cfd31c5e10746328e2f083a3d3480d90a717be39fc6f58e1321323ab2632cbb318c93ab636f8cff0cae3f4c1868ebb1ca225247564e7f9cfe3f4c717841d1e363abc7018fd3061a406c5448867213637ac32b8c771d4a2e6a78dcbb3191539fe4a38fd3151238bc20e901b214e384c6618b931c3234ec73f84951e3539fe717841d214e3f4c5448df915de2e2c6a28fdd1cfd426e6618b931a763aea6e3cfd3189638bc20e901b17be386459a8c9c9cff3d5473f8c4e976737e45448aef176635aa81bccc31725312e6258f731aba3f4c5448cfb206e31ac6c18c649a2b0b5468a509f9072427a61bcd2b1e45427e3248b8d213e33743248e8319a22af46e38c369897312c5c68fd309a2426c76b851f043e337c743875b157a00540ed8c7319c6339474f821f1fa6147c2688b8d1d0e00546398ce519c62af43ad8cdf129a1b7c544907d1b8e3c8c604868f1ef6232470c8e5320363dac616841d1a8a3ba274fcd6b20fa371c7918e9f18121a3c7bd4c4b9c963dcc6ae8c6b18963dcc6ae8c6b18ca31f46304c4b9ad6312c6e58c2f1de5426e7e9909b16d7134410f8ed5190a2daa84dce4b1ee63574635909b18ca)) (q (ReplayFast.packedGroup 6 0x2b4c5cb8e96a0a735ac60981171ca63b046028eca9b072cc45698cfd1d62360c224909315c6414a7decbdf12422b4c725861d1d723ef47158e04972b2b4c57b8af317293ede5798b291d62360c2248fb721253ef67f88fef0ec93816725861d173238147584d9789a2365a6a7cd4f0286333c7de80069a53392c30e8d291d763222694ceb91c2a30b46078bf31a52394a5d5cbab04c93aee75d8d3b1faa39e43b188ad20a13aee725861d1d723852644ce4b0c3a322475d8bdf1f7e392c30e8eb91c9a3852644ceb919123852828c51f20a132ce67e8921196532263248c891bf611745be8c0f185a0c345f94ebb951235ac75d8cfd0c923f4c59c8fcd172639f46578da70eca0edc73c8e290ec611747978af91e4638b46e68fa30b8a1e5475e8f249fa7192467e8f850eca37446c8831b1c022eec70c4ebb9c96187475c8e149f7f3efc6158e4b0c3a192467e845d167224847c28765076e3744248831b17763864729900f1e460c3483e8ebb080213e46d98faf1ed53efe725861d1d723852828ccff0dbe24848284d059812341467f86df0e6a3efa726c64919fa24847c287651ba23c2418d8e01177638626b7cb8d1add38be5c990929f7f1a3c7df4f739c5e3dca721ce2f1c863f5a5cccad1173138167028e2f1c99317e62f8fd29d67429c7594f0d97d63c3256bce2f15ad30ae7178c2b1c093a267448fd29b6b36d47024fad97d63eb273ece7d1dd1392e7178e4a9c2b38547e94ec19cfa3b02849cbeb15a2424a6d9cdb31c093e865688fa096132fac5688b08982738bc7e98e4b0c3a3ae470a4bdd9ca6403c7724bdf97be41ea5cecfc71ed62f745ce4c0f981e304c8104bdfa0d62f7a807cb691826403c6a84d4f9a0e353a751ce2d1d46340c6828f250b8a3d7a835d06b19ee06145e2800d0eaa0ea47288f5d1b8634ec5f68b39177a117466a8f231dfa2e0c36f8eba977b30b45de8e5297db2f647018d911ebe335622e851f20f93b7641f80731ca92f7e5ef906b1dba33547e98e2f15123b7468d8e4b0c3a33dc5938c5f1c062fb455a83a91866318a66accd51c0633e471a4cd59cfa3f3466a8ee89c6b11740c28bc5001a3d7471a8ab51d5e0ea43aa8d911ebe2a4432b8c411b5e319c5f78fb0964f2c9c57b8c97194e2e4a631ce2f1fa60614725861d17b2317c1bd84011caa20fc08c8b4918ce1cd46314df99fae31aa76ed06b19ee35ac7178fd3030a346c725861d178a00341d48edd1672317c7ae845d06f6100477e907d1ebd3b767178fd3156a30cc0c28e4b0c3a317c1bd84011caa380c5ec8edd107e04645a48ee51a9a156c6314e03985a3fb25efd06b17be192467a8185178a003473c8f84a0ef003467a907697bf38bc7e98e4b0c3a3ae470a4ad19c5e2b425f5cbeb1c5f38bc73ec41d214f429c73e8bdf169a251c70185e91bf22cd47f7830d1d7537e66fc8fd31e2e385c70a8eb90c3a392c7178c751ad63d346999011190642446278c751ad64044641909117be2d342f48f771a163d52627cc4f09ee2ae46ee901b14f63afc5bf8da49bf3219c6fc4d0b9a162b9a70bd01119063d346618d3319760c3c7778e171c0a31d46b5901119063d34661830f20aa20a47e68cbb1a663bbc5b18eab16862cd46028d9b214e14e42098c4f1dd2392c66b861d1c8a406c3f38b691b4a36cc6a88025201a33b46154e179bf23afc80d4c7598ea3f4c7a68bdf1a6640447bb8c831e2e2d3418d8edd1c2e40446418f4d198632ec1878eef16c62a5c6d2901a9c2f385480d8e17197232d47ef4e179d7e3ae430e8e4b1a6640446418cc31dde39bc59d8e1720223ddc6418ec9144e3f7a70bcda516ce21944a68c4e98eb219c6fc4fdf9fbe2fb463a4ebfa022320c54b8ebe96ff2dfc3698cd6a023429c8088e171cf9404636f90a71cfa2f7c8088b4d128e3abc7518bf517be333475d80cd1ca22f947234dd9815e35aa7cfc4491d613d4e20985a11ea53c5e78b8f9f214e37646e8831b177639f26eccdbd13262f7a7dbc5db20a53dc667e8b009f3f429c70b8e7c960b366c7024ad195a2392c30e4ad195a23ae47154ad195a22c147cf4ad395a63dc25f5cfb717d53dde8538e171cf93ed61878e8e9c2f385c7da8b35180a0b547bb8fd31bb2350c7bc8df91c8a407c70b8d6b1f6a2f4484682d5166a3f7c7ba8ea91906308c6108ffd1a9632fc66085e9043a3c646be8f4d17be2d045768b671c2a34d44c98e931e7624e45fe4f779eee306c60f8bdf1b0a0c6c2f48dc31e3235f482e876b1d262e3c5c28bfd1c363d12846cc831c8a32f465c908d202e3ebc6248ffd1a5e3e7c6608ad517d6325c6898fa715be3c3a5e8ce171ad6391480f8c831ef237e46ec8d431c563f7c5e88cbd211a31246118ffd1ee22cd4602805719820c6c6e88ff11e9a38dc5a08aec9f6b385c6b58e45203e3de46fc8dd91a863ed47158eb91fbe18748468e4b181a3ff46278865205e2d047a64fb59fa6350c6ec8f791bf2391480f8e171ad6320c80d8fb51c96313c59a8cc51906246c8468c49192533167ef8cc519763b6c70a8ff11ba20c6c5a68bde998b3f4c48d8cc5166a3bbc7a68e91061e361470a831b132637446de4fb59c0a366c30e8dcb1eda3ebc6248d2f1b663ac47da8c6a99273ff47cf8f4d10ca324a70bce171c8a429c80f8c831ef237e45c58f552036) (q (ReplayFast.packedGroup 6 0x2ec40474f41985a303c5f98e53092a2a445a6831b1e8211742274d059c0633fe67f8d050dbe380470c8c0507ca0d646e2831b19d2390428f8ed095b3392c5808c13165a2f7c5998a891a522bdc56c8a891ee62c046948cff16261b7c6e1851f1da230f46678d171cfa3a9c6d08c2e96272c0454484871c9618747048c1316022c5c5ef8b3315123fb45bd8f2d06462f6459b8cff196e346c7958dbf18be3e8456f86fd1e1e25245898caf179e0dbc5f18e2c95b337ac6168c0f1c0635ec5f9830d16022cb465b811f152241c47b5886715b1370e36f8cff115a06041b78dc31ec62c9c69d8ea317f62fe4807840f1ca52d9659b8f129c132c046098b2d1a5232dc7c78d1f1c12304c5808b2d196e3e3c68f8e4b0c3a3a2468b8b1515122f7c5998d2915ee2d945ef8a89182634a4725861d1fc236cc6798b01196e310c5968f8f1d7238ac58b8b3315ee02bc08f8e8f1e1630bc56f8d3b168a3f5c78a8da50dbe42a47d58cab1ed632bc6c54b6596ca2d0c6bd8fad1ec236cc2dd8b6716112d96725861d1d12345c5968cb71f1e33fc68f8d051ec238046d98e190b760f945b28da49c1330b47048e4b16022cb465b8f8f15122bdc58b8bdf1666310c7dc8b45023e3c2a704ce5316022a246078c2d18262cb47258bdf166634a457b8e031af62fcc58c849515222d3470487b096cf2c447898cc716cd2d965b290311cf93d8637e8cf30dbe341461e88ad03020dbc6e18f611dba3c8c5fd900f1ca60f943844d299a5233ac66c8d2899d730b46078e531d3a33aa66cc6df19b134a6725861d1d7238ac5448d6b18262c0468d8bdf166634a45808a891826392c30e8eb91c5628b46b58b2d196e2c5c68d8bdf166633fc6648c2f1fae147c57a8c8f1a4e2a246478af5165a147c67f8d6b196e2c5c1b88f7f1a2e398459f8f0f0dbe326c61e8e712071349e62f8db31a4e34ec5708e3d1f5e353c68b8b111cc239f459f8f0099932c045448c131c96187475c8e2b145a33fc6b58b2d196e2c5c5ef8b331d123e3c7f08c431bb2047c6d98e8f0dfa0f346178add15be2b8469d8d4f1fae3c2c73e8d0504be2c4459d8f011c0233246d24d299bd630b46948c2f1fae147c7078a89191e2bd46078c2d1bd60dec7bf87691ed6327c5f94e0f98be36cc69d8e3d1f5e345c7298f6b173e383c5894d29985a2c046b58b2d196e2c5c7258bdf16663e3c6ec811f1d1e2b747858b3b1fd9327e186886715b1398668286df1c0230f470c88ad180a0f947304f7f9ad62cb465b8b171b263e346ba8dd9023e2d747478f0b1e262cec7bf4c1397be30aa580cb011826327c694904119fa392c7dd87651bf6345c6c080151cf222b430e8eb91c563adc73e814317223c7c5c38dc0a08330b460790411ca62bfc6e8831b1b0a2fca57fcc2d181e410457f4d29993e2b4c7258bdf16022c146e58c131a52350c5998e97172a2cc4725861d1d7238ac7cf8f931f2232b46588d1f1b663e145988f9f1f2632846568f911f6e3ac4815801f19a13e161428f850eca3fec1db4fbb92423eea7fdcdef1c523fec5c48f1e99a3047c7854c9f9c962f7c5808b051b96304c6948d430c3a35ac5948fe1193e392c5828dcb166633f46688d4319fa35ac7f08b291c96187475c8db31c560a147cf8f931f223ac46508d1f023e0434578902b1e162d846a48f850eca0edc73c89210dbe3c2471488ad1722398c7918f1f17e236aa668ccd11d2d327e75c8e2b1b6633bc6688e971f3e3e4c7c88eb1023e0434578902b1f722d8464f4d599ab237ee73c8d811bf622b400a8fd099a32e346a18d6b1fc22ca46688e4b0c3a36cc1428d590eca0edc73c8d811bf637bc71488ad002a3f4468b8f911a3e3fec78f8b871b563bf46118f251a0230746f24b019a522c046cb8fbc960334a45808fd5185a303c7c18ec31ca53e0e7ea8e4b0c3a350c6b58bdf18563f846d98cef165238e43248f83076e37bc1b884011caa30846a8810d1f22345c7ec4b019c96187475c8e149b2f2f7c6cb8c2d181e2c043b28dd10636303c61690411ca6352c5a68c37204130966108c251ca9407e4f8897d20412c068208c3a9b2f365c6158a8919fa350c725861d0c922e641db8e791bde22b45809099203e147c7ad8db3196238647b590a91c8631ac59885291f252c0667e8b990eca117473c88ad076e38a46f786491a86392c30e851f1eb636cc7f08f2f1602394a7adc3711caa257c7ad4b018f6a20bc7924b998c923e127dece4b0c3a3ae470a4fd59242350c6b58bdf1c9630ac7f0861d08ba3f541db8e291bde1d9467e86491b660dc42008efd1dba36447914d299a52304c7de8b99185a303c8208c2d1ca62c046e8831b20d12c067298c1319a22e348348c0506362c0466e8f471b7a1f3c6364eb79d4e3ac27ddccfd16013f467e88fbb1d6d2e664908b991fde1d925ccccfd1601374e68b8dd29f7b304c7de8c2d181e2e647618e52973334a46098e731fde1d927decd291d2e304c7de8d6b172a2e644908e4b201e34a46b58c1319fa2f7c5828dcb16622ccc6938d83167232645a18f0d1ece393c7e68e7d1a0e32cc3b18e791fca3d7a6c1ce4b0c3a3ae47158d6b1b06045c7608f711c0238646028eca9733392c30e8b991d7238aa5cccd2915a6304c7de8d6b172a392c5ef8b051b962e648298d829ee33c243b28f709d2f) (ReplayFast.packedGroup 6 0x3a5c84f8ad304460c7c8494fe79c323f9a740cbdd1d0233541d4509fa13e2e8c83d509fa0f6427c70a507b9c2a2f7c83d8f6b1d4e350c012819b1f3e35245f98ec3132640d46de4ea7a0f63a9c7b58bd717be2a246a090371a7638a48078e1517ae2ce461d87651ba23c8c18d8b4c9c533dac70a907b1c522a246a08e1520f6392c30e8fe11b663ae471590a91dee2e727b5d07b17be397483d8ea720f6392c30e8a891ca638645ee8eb91c5635048548f6b061a2f7c5eb8d411c2a2a2481b8d3b18762c2c6e8900f1986326483d8cb918fe392469985391ae639bc75986d315c939767cf8e529d4f416474b4d419c2a41ec6a08d6a9c2b392c30e8eb91c292f5e83d8bd71d4e39747f7876497af392c30e8eb91c293a9e7538bd7201e33ec7398bd5071a2d225ebce191c022f5c5ee4ea79cba3a9c7f787649d4f394c5ec8ec31ce5397684f8e5c9f3f00940cd8ae49cbb39746b58bdf1f3e2f7c7538d43004a066c6a48ae51ca640d46bf4ea7951239746b58e4b0c3a3fb48078eb91c5642a47538d7f168a3cb2753ce191c022f5c5ee4f9f9d2e41646a184c7004a066c6a48ae51ca62e74725861d1d7238ac7588f9f1d4e39f42d78bbb18020b542f489471ea63c8a5a2d095206935ce6b58b95197a2f7c6b98b451c862c246358fad16622c8a714ca891ad6392c30e8eb91c5619246bf83b71ba238a418d845d1e5e42a45ce9035163625f463350a997be42a47b68df89aff16bc61d4c01871a300272ece5d1afe2f7c7648b291a86131c0128ae51a92394c5ce90351fe2392c30e8db31c7a2e346e98abd1a1233ec5ea8f229fe33b0c7f84b2996522f7c65c8e4b0c3a3f847c98db31a2e33bc1428d589cbb35fc5ef8ec90c9220e45c68e5d004a2b946a48e531ac62fca72ecb2917be32e4725861d1fc23e4c6d98d1719de397281acc050eca374418d9035173e29bc5f38f229aff2f7c7648d411d2e41646a1802515ca394c5dd831b1ba235fa82ccbdf1c96187482c8eb91c553a165ef8b371fda3a145844d4197be3b243248d41004a2b947298c050b5e350c6ca4d418c922ca45ef8cb91a82392c30e904d1fc23e4c68f8d171b6633bc6f683b71b0237bc79a845d0802395483e8f371b7630a44278f989c37386c55e8d091a223c746958fdb1f2d2b965728b68a0f741ec7058b77185641dc73c8b9896ef392c30e8eb91c2941ee7258b0520f6372a67acfc91fd941de83b800d19ea2ddc5ba8b990eca0edc324818508ba38a471d8dfd1dfa308c5d08c471e65382e7058c7f1f65382e7258b0520f6372a5eac99317a9311e0bb8091188d2e6667a8b989f673ecc725861d1d7230ac70a864919ea382c3b283b71cf2374478c8d7d1e3a38a4006818508ba2f4c77e9067174241f47938dad17fa3024347802b1a1a34ac7cb8d4d0432308c5f44fb39c96187475c8c2b1c2a41dc3248e791f652f7e725861d17be2ccc5808d291a86382465b8b2d1d123e3c58a8eb91c56380c5878a8916d62b746f58c2d15ee35ec80f8b011c06392c5ef8b331a52350c704861d1d1232dc5968f8f1d7238ac5878a8916d6303c6168bf3061a2b7457b8d7b1c723f846218a571b6635447478cf10dfa01cc6118c21184a34ec7a18efaa03f3eb47298b09203e097c7b54b0f996e2cb47c78b171d622c3c5868b11168632dc5968f8f162e3f846218f0b1af6295c7478b3d1e1e3c545688db09e2b3eac78a4f0b962e376408f8f0b1d1d2d0e6b58b431af63c347d68f6516ce3c0c2dd8b3d18e23e2c7474b6b8dbe2dac7018ad31c962f7c5998b011c1234a46a18cb7165a3e3c5448add16862bdc58b8b3b1e1a3d946bd8fad159a18747448e2f167a3c0c7218c2e9c5f2cb465b8e2f1d1e331c7c585bb1e253c0e5b38b0d0b763c0a59dce4b17be2ccc5808e091a52350c65b8b2d1f1e380c5448add15ee047c6bd4add965a32dc58b8d6b1bb2047c7478add1e172cec7854e039c06392c30e8e091a52350c5808eb91c563a247eb8eb104be42647964fd78dbe2dac36f8a891602382418f8d291a86392c30e8eb91c563a2468b8c6b0a3e3f5c61e825f030236446875099a1323fb2687ce011a1e229c70c4e0997be30aa694cd2917462b4c5808e97063e088c8494e2f965a32dc6388e2e9ed33da45b28b451e19304e111831f212534a65448d2915ee2c046098b2d1c962f7c5998e0915b220e467f8b391af62c64741875b03b62f945fd8e2915222eac83e4bfb9b5a2fec5fc900f14de394a67fccff1c052b667048b0118262cb47258bdf16662a246948af7196e2b646bd8b271c122c045448ad91a521b7c6e18ed4964f30b46078bf3164e34ec7298839023e12547c68d1720bd2b665448b01090e380c56c8b01182634a45968b171c962f7c5998a8915ee382430e8cb71a3620e47f68b371e222f647958b7b1b7e3a3c62f8f2d1f422b7c1008cf3080213e46b08f511e161d6c0ed8caf164a41f45f18dc51dc92b665808c131a522cb47258bdf16662a2465b8f8f18862c5c57b8f2b16ca3a3c5a28a571e1538267258b0118262cb45ef8b33151234a457b8e0915b2341459c8d7b16323eb47a08e4b0c3a3ae47158a8915ee390468b8d93185e2b7c7eb8f1316ba35d2720c6df1512392c30e8eb91c5630bc7eb851f08ba42a461e88ad130639047ae8cd50a123d7c7e38d8d17f6)))) (q (q (ReplayFast.packedGroup 4 0x427c6158b2d17be32ec68c8dd91f1e41c40128f9f1a922fcc64f8b9c9f6b3ed459b8fed16ca3e7c6608fe11f423c3a5cacd6b172a3cc45ec8f691a663d2c7f68b4f1b2638cc6aa8f2d212a2e7c603821d19aa2d22609cc131d2d3a167f68e851f3e2c5282ccc2b1cba41646158bdf213e2cb472e904d19762a245c68e8f1bb23cc47f35059a0b23a5a72ecc2b1cba2f7a615cc2b1c962c146e58c2f1a8635ba615cc2b1a6230bc6138c5f213e2a245ef8f311a8634cc6d44c5f985e309c6a18bdf213e317c1878d1a984f350c22e85eb184e147c1d4907d17b930be7258c2f160a372c70d8dbf213e2f7c67b82a11ade39dc67a8015061e3f346398c791cf936fe84f8bdf1b7e0c3c67a8d6e9c37386c5ef909f1976392c30e8b8d1ca63f9c66190551bbe20a48168ae5144e36d270dcdbf171b427c5ef830f1fcd36fe6b5909f1c9618746df8db4980b30145c68e8311921a3c70d4c2f985e38647778ad71f9230aa56bd09f15123bbc5ef8f311fd930be6178e969a633a5c617d09f15a6088c18f90929f932a2484f8bdf1e623f246d48d3397b21f644648b489ddf38645ef909f1976317c661830f1dde34cc6178d3115ad317e6158fed1f92346c69d8da89a37392c30e909f1ad6301468d8c5f19ee37cc2f58c569c3338647408c2a9c33) (ReplayFast.packedGroup 3 0x42547964d6b9ad63cc457b8bd91ed23fb47a58d931c663cb484a9061a0c219a46f380151a121f647ac4e8f98263a3c6158e4b0c3a427c5ef8a891d063cc47f68f9f1d12345c7e0875b1a662f6464e8dac9d07304c7478c2b197a427c5ef8ad31ad63a0c764801503b62f945a68e911672330c7ac8aed16823522748ce8f18263a0c0ed8be5169a3a445ec8c051c013a3e5448e5da13e30ac5968bdf197639745c6904d1d1e37647988fe69b5b30146d64c13a13e2b4c6098a8920b2427c6158b2d197a2f7c58b8b951512427c6158b2d17be32ec56f8f311d092b7e5ef8c2b1d922a2484f8b2d197a32ec58b8adf1f6a)) (q (ReplayFast.packedGroup 2 0x3a3c6098e891a2e3ac412f8f2d1bce42547f64cbd9826427c6158b2d197a2c5c5ef8e5d1ad6427c6158b2d17be32ec7648f311d093b265ef8c2b1d923974609904d1a86131c0128f9f1a9241845ce504d9cba3a3c609909f18562cb465e8bdf1c961874744904d1a2e2b7475c8d331c563ac46f38c491fda) (q (ReplayFast.packedGroup 1 0x2cb45ef8cbb15a632f48498c71061e2e345ec8e4b1a86131c8308f2c9c972b4c725861d17be427c6158b2d197632f48498c71061e3ae47158b8d1a76) (ReplayFast.packedGroup 0 0x609909f1856)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000012200040180049200010000010440040000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000012200040180049200010000010440040000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b45 : plus l z d 45 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 45 = true ↔ _s 44 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 44 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  have b56 : plus l z d 56 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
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
  have b88 : plus l z d 88 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ _s 23 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b104 : plus l z d 104 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 104 = true ↔ _s 39 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
  exact peel_all [9,34,58,66,90,102,106,112,136,153,156,159,162,175,176,186,201,205,208,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b45,b51,b53,b56,b68,b76,b78,b79,b81,b87,b88,b93,b100,b102,b104,b121]) rfl
