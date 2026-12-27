import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1193447346517305449837751713954)) (leaf 4497955)) (.fork (.fork (leaf 58384741) (leaf 4522453)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 4465183)) (leaf 46732801122309)) (.fork (.fork (leaf 99515801968661) (leaf 140202699514015)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 66527500509225)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4276601) (leaf 131405666967751)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4358521) (leaf 441898509007)) (leaf 4292939)) (.fork (.fork (leaf 464449839883) (leaf 33538661785629)) (leaf 47245819920))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 1119166712108022117865006071876)) (leaf 458812007165)) (.fork (.fork (leaf 4489613) (leaf 4555237)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4555259)) (leaf 4260193)) (.fork (.fork (leaf 4325729) (leaf 4489631)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 124808731320451)) (leaf 4407759)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 5021876)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 124807791796355)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 1188499817268455153417153937504) (leaf 114912858316945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 89619526868995)) (leaf 4276533)) (.fork (.fork (leaf 138003407790235) (leaf 4243741)) (leaf 599))) (.fork (.fork (.fork (leaf 4506095) (leaf 57596769)) (leaf 139103322218701)) (.fork (.fork (leaf 50601672770) (leaf 4374849)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 38521659407)) (leaf 139103053652125)) (.fork (.fork (leaf 623) (leaf 55040553)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 881482221023039860632889884708)) (leaf 87421443301511)) (.fork (.fork (leaf 631) (leaf 4489665)) (leaf 4243789))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4587991)) (leaf 35737953558581)) (.fork (.fork (leaf 4325683) (leaf 140200686117047)) (leaf 4260129))) (.fork (.fork (.fork (leaf 4276597) (leaf 2698708711537573147103288501221146424141955106)) (leaf 4407783)) (.fork (.fork (leaf 66527500738601) (leaf 732911281978543932467369508872)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 48933972287513)) (leaf 70925010313305)) (.fork (.fork (leaf 457201197817) (leaf 69823216607263)) (leaf 55827081))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4522495)) (leaf 101717107974313)) (.fork (leaf 4211023) (leaf 35738221977645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 70925010083873)) (leaf 4243835)) (.fork (.fork (leaf 4391269) (leaf 140202833862863)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 1005271996146404661023355322390)) (leaf 95111849811981)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 4465183)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 440556167885)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 4276503) (leaf 4563499)) (leaf 4268551))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4473305)) (leaf 4276521)) (.fork (.fork (leaf 130303739076653) (leaf 585)) (leaf 70927023825007))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 69825364353055)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 53332690051161) (leaf 822053844696854088489839919116)) (leaf 4473301))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 713101823203226734181090525200)) (leaf 58006419)) (.fork (.fork (leaf 124805644050563) (leaf 4309321)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4407687)) (leaf 4325759)) (.fork (.fork (leaf 100617059377319) (leaf 86322064891931)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 109411541508227)) (leaf 4399639)) (.fork (leaf 70927023611969) (leaf 135804653068439))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4456929)) (leaf 37934560485379)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 123709085556937)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 4211043)) (leaf 66526426865737)) (.fork (.fork (leaf 4571549) (leaf 1158785629363652716749034913876)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 54893079)) (leaf 4538839)) (.fork (.fork (leaf 141304224751841) (leaf 4587987)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4456857) (leaf 58384753)) (leaf 4456879)) (.fork (.fork (leaf 123709622509721) (leaf 4555257)) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4456911)) (leaf 123709622493385)) (.fork (.fork (leaf 4374801) (leaf 70927023808609)) (leaf 4227357))) (.fork (.fork (.fork (leaf 4243787) (leaf 48934106603545)) (leaf 4325749)) (.fork (.fork (leaf 53332555767837) (leaf 1262776220732490710621275799678)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 34638307647519)) (leaf 68725718556749)) (.fork (.fork (leaf 68725718556701) (leaf 61027123585063)) (leaf 4522419))) (.fork (.fork (.fork (leaf 48453926946) (leaf 443375084243)) (leaf 103915996995637)) (.fork (leaf 59928820162629) (leaf 4587993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 139105066262651)) (leaf 4555177)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 118209782145159)) (leaf 55056939))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 693292364427837482149534138376)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 57629541)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 55810695)) (leaf 72019286728707)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 861672762837914890463374573596)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4374829) (leaf 99517816152117)) (leaf 4407743)) (.fork (.fork (leaf 4325697) (leaf 926053502972490749277473914966)) (leaf 58384695))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4440469)) (leaf 35738356211759)) (.fork (.fork (leaf 53017886822) (leaf 625)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 100615985504407)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 443643552467) (leaf 119311441666201)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 452637237995)) (leaf 58186665)) (.fork (.fork (leaf 444985893593) (leaf 4260209)) (leaf 54335955))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 53332690001999)) (leaf 931005867666333555936184696888)) (.fork (leaf 100617059360903) (leaf 478410187567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 817101480593356630685620125706)) (leaf 51132727140365)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 87421577420827)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4424137)) (leaf 4522397)) (.fork (.fork (leaf 53332689936415) (leaf 58384705)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1134023806189564056888371396682)) (leaf 4309361)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 1049843277800703140339202981928)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4407727) (leaf 1148880900271092483464258715728)) (leaf 53330676293649)) (.fork (.fork (leaf 4227405) (leaf 4456849)) (leaf 136903762043081))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 56335047)) (leaf 4342093)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 58219437)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 53331750363153)) (leaf 140202833862815)) (.fork (.fork (leaf 31339638497305) (leaf 127005338427527)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 62129722662957)) (leaf 4506061)) (.fork (.fork (leaf 4587981) (leaf 58039191)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 136904835670185)) (leaf 111610833232003)) (.fork (leaf 583) (leaf 57826173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4571551)) (leaf 4473315)) (.fork (.fork (leaf 4538769) (leaf 67626072694811)) (leaf 4555235))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 42951385169)) (leaf 134705812644067)) (.fork (.fork (leaf 95115071037453) (leaf 464584073995)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 827006209981051255601953849358)) (leaf 24740152582149)) (.fork (.fork (leaf 4473317) (leaf 1109271653573455062323789299776)) (leaf 4522389))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 140203773255855)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 52212482138) (leaf 62129722695761)) (leaf 100615582834823))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 53328528777233)) (leaf 52883652708)) (.fork (.fork (leaf 4227361) (leaf 128107668906181)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 128107668971721)) (leaf 4587989)) (.fork (.fork (leaf 96214716899371) (leaf 140200551833759)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4538781)) (leaf 54494462076)) (.fork (.fork (leaf 96214716899367) (leaf 1010224360840251973481320742936)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 43756789853) (leaf 57072417)) (leaf 96214716899343)) (.fork (leaf 136901614297269) (leaf 55990941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4243757)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4358445)) (leaf 56138415))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 4309289)) (leaf 128106595147973)) (.fork (.fork (leaf 141304358969569) (leaf 633)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 226)) (leaf 139100905971885)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4243781)) (leaf 4243739))) (.fork (.fork (.fork (leaf 54352341) (leaf 95110776004621)) (leaf 4342043)) (.fork (leaf 4538777) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 476665144109)) (leaf 4391241)) (.fork (.fork (leaf 4489697) (leaf 4571575)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4227393) (leaf 55974555)) (leaf 99509896388659)) (.fork (.fork (leaf 4432411) (leaf 458677773053)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 70926621139033)) (leaf 52229017165851)) (.fork (.fork (leaf 4530727) (leaf 118211393151111)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 57990033)) (leaf 131407143362735)) (.fork (leaf 48856629288) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 451160662759)) (leaf 58384761)) (.fork (.fork (leaf 4571561) (leaf 66528037642341)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 4391291) (leaf 122610110881991)) (leaf 54876693)) (.fork (.fork (leaf 48051224604) (leaf 4440525)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4342087)) (leaf 54532587)) (.fork (.fork (leaf 58384665) (leaf 827006209981051255601953849414)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 58384681) (leaf 62129856716879)) (leaf 120407194820635)) (.fork (.fork (leaf 4522431) (leaf 980510172086854270676569718796)) (leaf 4374825))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 4342085)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 4440533) (leaf 454113813233)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4391293)) (leaf 87420906365063)) (.fork (.fork (leaf 69823216672815) (leaf 4276569)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 128108474425541)) (leaf 135805189939383)) (.fork (.fork (leaf 70927023349823) (leaf 4505991)) (leaf 141302345441489))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4588003)) (leaf 445254361817)) (.fork (leaf 62127843385361) (leaf 62128917192721))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 1129071441200555326253214793800)) (leaf 91818818592899)) (.fork (.fork (leaf 112706183635021) (leaf 4211019)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 467537224469) (leaf 123709622395033)) (leaf 35736342749201)) (.fork (.fork (leaf 99516339658901) (leaf 137997098901595)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 1168690358751333830316596068440)) (leaf 35736342732817)) (.fork (.fork (leaf 53330676293661) (leaf 4325715)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 990405230067978467210733617168)) (leaf 629)) (.fork (.fork (leaf 121509793800269) (leaf 55531042086981)) (leaf 141303956119745))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 119311039013061)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53331750395921)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 123709085573325)) (leaf 639)) (.fork (.fork (leaf 4473319) (leaf 931005867666333557036501762104)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 70926084087873)) (leaf 53778831)) (.fork (.fork (leaf 647) (leaf 53331750412305)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4440523) (leaf 70926621089889)) (leaf 653)) (.fork (leaf 99517816021045) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 64328208916533)) (leaf 4358501)) (.fork (.fork (leaf 55531042021381) (leaf 1138976170440675999679115264076)) (leaf 4325755))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 43433863553039)) (leaf 70926889607285)) (.fork (.fork (leaf 44) (leaf 4506057)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4538829)) (leaf 4424165)) (.fork (.fork (leaf 51407077454) (leaf 4522395)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 4571541) (leaf 4506059)) (leaf 58384685)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 138003542139035)) (leaf 4440517))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 767577834835439091427274178582)) (leaf 4424149)) (.fork (.fork (leaf 31339772813353) (leaf 136903762043093)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 136904298930391)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 4235779) (leaf 56515293)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 911196409186092210184164016176)) (leaf 127008023044231)) (.fork (.fork (leaf 4334095) (leaf 68726792429613)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 911196409186092210183895384112)) (leaf 66526426882133)) (.fork (leaf 119307280507029) (leaf 4407751))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 58384657)) (leaf 48934106505241)) (.fork (.fork (leaf 57729796874309) (leaf 58384671)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 460020114175) (leaf 127008962797667)) (leaf 123710025179351)) (.fork (.fork (leaf 4374789) (leaf 135805726941411)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1247918824308831417896466317432)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4210971) (leaf 48934106112023)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 841863304062557166928214507588)) (leaf 141304224555201)) (.fork (.fork (leaf 18143888236565) (leaf 58384767)) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1242968575345848894931856703606)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 136904835915945)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 70927023743041)) (leaf 53332555767885)) (.fork (.fork (leaf 99509359501333) (leaf 85218258296859)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 54155709)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 99509896388629) (leaf 4260223)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 62127843434573)) (leaf 4596271)) (.fork (leaf 4424129) (leaf 70926084186217))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 4456873)) (leaf 140204713140347)) (.fork (.fork (leaf 47832447049751) (leaf 1084509830141125496230477217846)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 452503003883) (leaf 66527500738633)) (leaf 98)) (.fork (.fork (leaf 4243795) (leaf 4588033)) (leaf 4276563)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 43354087511)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 134704738771141) (leaf 99509359386645)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4325757) (leaf 39058595863)) (leaf 4260161)) (.fork (.fork (leaf 123709085556881) (leaf 103916265447477)) (leaf 141304224768245))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 24740957921293)) (leaf 4555253)) (.fork (.fork (leaf 135805190037703) (leaf 1178586625400023222798062420060)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4260151)) (leaf 53331750412361)) (.fork (.fork (leaf 44535523123217) (leaf 51129505521691)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 69825498701903)) (leaf 141304358985975)) (.fork (.fork (leaf 44535388905489) (leaf 53332287234073)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4374809) (leaf 4374837)) (leaf 4407799)) (.fork (leaf 96218744217647) (leaf 66526963769431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 463107498759)) (leaf 121506572230797)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4538849)) (leaf 4227333))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 56695539)) (leaf 4309253)) (.fork (.fork (leaf 4456839) (leaf 141304224768237)) (leaf 4473223)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 59930430972003)) (leaf 66526426767385)) (.fork (.fork (leaf 469013799703) (leaf 72018481422339)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4473337)) (leaf 122608365592731)) (.fork (.fork (leaf 4506031) (leaf 140204577906811)) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 113810124955783)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 120407060602907) (leaf 140204578889967)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4292893) (leaf 127004935774343)) (leaf 4342049)) (.fork (.fork (leaf 123709890896077) (leaf 11545744547843)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4292961)) (leaf 57645927)) (.fork (.fork (leaf 57662313) (leaf 4211031)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 35738356146207)) (leaf 134705544077493)) (.fork (leaf 4522457) (leaf 39192829977))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 4276531)) (leaf 101716973494325)) (.fork (.fork (leaf 40132468775) (leaf 4374835)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 140202699579599)) (leaf 53332690001951)) (.fork (.fork (leaf 70926889607261) (leaf 4309347)) (leaf 130307497681093)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4440499)) (leaf 615)) (.fork (.fork (leaf 453979579121) (leaf 46734412161093)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 47830836387863)) (leaf 51944013910)) (.fork (.fork (leaf 95117218521101) (leaf 56924943)) (leaf 713101823203226734181224775696))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 822053845287203942044074016780)) (leaf 455456154355)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 461630923525)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 4325665) (leaf 673482904471784551806394269704)) (leaf 127008023060679)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 1188490447982663666200514658400)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4342021)) (leaf 457066963705)) (.fork (.fork (leaf 4276505) (leaf 4366867)) (leaf 44535120453701))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 131403384938543)) (leaf 85214231765019)) (.fork (leaf 112711552868493) (leaf 871577492225609515379708264480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4227453)) (leaf 4506055)) (.fork (.fork (leaf 35738356211743) (leaf 4342039)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 141303956283609)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 68727060930605) (leaf 66528305913909)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4473299)) (leaf 96217938911367)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 117110136348821)) (leaf 4506089))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4358523)) (leaf 461765157637)) (.fork (leaf 105015642808479) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 96210421866511)) (leaf 56531679)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 85221748859011)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 54696447) (leaf 43891023967)) (leaf 4325661)) (.fork (.fork (leaf 4456905) (leaf 871577492225609516479219892256)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 136905775440055)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4440475) (leaf 643)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 4424185) (leaf 1257824460501553204927940493436)) (leaf 56892171)) (.fork (leaf 55073325) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4424081)) (leaf 4424105)) (.fork (.fork (leaf 122) (leaf 127007486189767)) (leaf 64328209031237))) (.fork (.fork (.fork (leaf 4407763) (leaf 96210421899279)) (leaf 4391267)) (.fork (.fork (leaf 64328477483107) (leaf 53762445)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 54628696190)) (leaf 4424161)) (.fork (.fork (leaf 136905775554777) (leaf 69826975031351)) (leaf 54680061))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 926053502751125314043747418166)) (leaf 4440557)) (.fork (.fork (leaf 29138736029701) (leaf 4587999)) (leaf 4358465))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 51272843340)) (leaf 101716973658265)) (.fork (.fork (leaf 96210421899303) (leaf 4538773)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 475054334761) (leaf 1158785629216065251710269030484)) (leaf 45501833335)) (.fork (.fork (leaf 45636067449) (leaf 4571567)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 50467438656)) (leaf 53331750395977)) (.fork (.fork (leaf 106115691372719) (leaf 121510330736797)) (leaf 5218911))) (.fork (.fork (.fork (leaf 476933612333) (leaf 50064736314)) (leaf 1188499817268446144018875940960)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 51129237069837)) (leaf 138003407855771)) (.fork (.fork (leaf 109411004637315) (leaf 123709622460617)) (leaf 4358453))) (.fork (.fork (.fork (leaf 4489629) (leaf 68725987057749)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 51132995575877) (leaf 54843921)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 99513654517813)) (leaf 4571527)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 1148880900271092483464258256976)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 55531042054213)) (leaf 454248047345)) (.fork (.fork (leaf 437334549187) (leaf 4276581)) (leaf 470356140827))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 120406925860891)) (leaf 123710025162959)) (.fork (.fork (leaf 123709622493337) (leaf 445120127705)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 470893077275) (leaf 1188499817268455151218130681952)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 53823291506) (leaf 123709085573321)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 136905775325399)) (leaf 645)) (.fork (.fork (leaf 4522423) (leaf 443777786579)) (leaf 4555191))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 1163730740281207899548793618518)) (leaf 53332287299617)) (.fork (leaf 473577759523) (leaf 112711552966797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(incC true 26 52 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1138976170883411369896294056012)) (leaf 4555201)) (.fork (.fork (leaf 49796268086) (leaf 438945358537)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 601) (leaf 455858856691)) (leaf 4440531)) (.fork (.fork (leaf 58384725) (leaf 18144022454287)) (leaf 4325717)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 29140078338053)) (leaf 4309317)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 4407755)) (leaf 4325655))) (.fork (.fork (.fork (leaf 4588005) (leaf 708149458509379421723259224078)) (leaf 114912724066449)) (.fork (.fork (leaf 4588027) (leaf 4227381)) (leaf 48932092846103))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 41743278143)) (leaf 139105067245805)) (.fork (.fork (leaf 42682916941) (leaf 469148033815)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1025081454921766890906921844766)) (leaf 4555181)) (.fork (.fork (leaf 58022805) (leaf 87421711769627)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 53328528793617)) (leaf 4227353)) (.fork (.fork (leaf 58203051) (leaf 128107668906183)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 35736342749209)) (leaf 105015105904687)) (.fork (leaf 70926621089897) (leaf 70926889590897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 732911281978507899821858521096)) (leaf 105015105871919)) (.fork (.fork (leaf 70926889525313) (leaf 70926084087889)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 4292929)) (leaf 4588031)) (.fork (.fork (leaf 57105189) (leaf 70927023824991)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4211027)) (leaf 68726792233005)) (.fork (.fork (leaf 123709622509781) (leaf 68727732084829)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 56367819) (leaf 26)) (leaf 851768033450251791294591041608)) (.fork (.fork (leaf 76425118900227) (leaf 4473257)) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 62127843418185)) (leaf 51129237069845)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4342041)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 56679153) (leaf 140204578824415)) (leaf 4530727)) (.fork (.fork (leaf 4522497) (leaf 70926889590881)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 96216999387271)) (leaf 99509627953173)) (.fork (.fork (leaf 575) (leaf 135804250415303)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 1143928535577249675704961974350)) (leaf 99513654485013)) (.fork (leaf 56908557) (leaf 4587979))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4522489)) (leaf 841863304062539150880236142612)) (.fork (.fork (leaf 4292987) (leaf 55630449)) (leaf 4456953))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 118210990497927)) (leaf 58384717)) (.fork (.fork (leaf 137997233119323) (leaf 53332555702301)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4473271)) (leaf 4227373)) (.fork (.fork (leaf 4292909) (leaf 577)) (leaf 4407803))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 861672761804897222335639683100)) (leaf 46843117578)) (.fork (.fork (leaf 4358441) (leaf 473711993635)) (leaf 103915459813421))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 55417431)) (leaf 4440461)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 767577834835439091427274276902)) (leaf 4440493))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 42280214599)) (leaf 70926621139049)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 89619258433539)) (leaf 123709890961617)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 134702322327605)) (leaf 4301323)) (.fork (.fork (leaf 4489679) (leaf 57219891)) (leaf 4506063))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 40266702889)) (leaf 62128917192777)) (.fork (leaf 58399683) (leaf 131403384971311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 139104127590573)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 57056031) (leaf 14844950634499)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4489709)) (leaf 57088803)) (.fork (.fork (leaf 139103322218653) (leaf 130304812884013)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4407707)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 105014032031895) (leaf 58384737)) (leaf 4391281))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 51133264076869)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 4407711) (leaf 4506065)) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 5014111)) (leaf 4538783)) (.fork (.fork (leaf 130307497500845) (leaf 53332287348821)) (leaf 4358451))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4456951)) (leaf 439079592649)) (.fork (.fork (leaf 122609976598687) (leaf 7129)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 460154348287)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 136905641205941) (leaf 4268551)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4538779) (leaf 56154801)) (leaf 53942691)) (.fork (leaf 101716972740661) (leaf 134702322573365))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 470624609051)) (leaf 4506001)) (.fork (.fork (leaf 134702591025205) (leaf 1267728283084220674327277469824)) (leaf 4571537))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 66524816023605)) (leaf 98416693764227)) (.fork (.fork (leaf 4522451) (leaf 29139004465157)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 139104933028021)) (leaf 4522421)) (.fork (.fork (leaf 4473237) (leaf 64328745918563)) (leaf 55433817))) (.fork (.fork (.fork (leaf 42145980485) (leaf 466060649233)) (leaf 4358525)) (.fork (.fork (leaf 128108608643271) (leaf 112705378295877)) (leaf 42414448713))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 4334095)) (leaf 100615985488007)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4424089)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4522393)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 4211071) (leaf 70922862534689)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 467671458581)) (leaf 4407703)) (.fork (.fork (leaf 4391295) (leaf 106115557138605)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4407775) (leaf 4243717)) (leaf 70927023743073)) (.fork (leaf 655) (leaf 106115288703145))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 121510599237781)) (leaf 70926889525345)) (.fork (.fork (leaf 44964896879) (leaf 4292989)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 54139323) (leaf 137997233135739)) (leaf 57730333810761)) (.fork (.fork (leaf 4407767) (leaf 437468783299)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4243797)) (leaf 5014110)) (.fork (.fork (leaf 4473321) (leaf 134705544192197)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4587983) (leaf 119311441764563)) (leaf 4473241)) (.fork (leaf 53331750035473) (leaf 70922862583841))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 141304358985967)) (leaf 86322065793051)) (.fork (.fork (leaf 54663675) (leaf 649)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4563499) (leaf 101717107974297)) (leaf 136904298930377)) (.fork (.fork (leaf 4374813) (leaf 106115288703129)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 62127843434569)) (leaf 4587977)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 66528037642313)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4342099) (leaf 4489645)) (leaf 4571547)) (.fork (leaf 46734143692805) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 95110776053773)) (leaf 130)) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 53286355050)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 945862961526514563876414799934)) (leaf 48934106603603)) (.fork (.fork (leaf 127008828317795) (leaf 69827109511223)) (leaf 127008828055651)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4456855)) (leaf 114912858284177)) (.fork (.fork (leaf 130303739125805) (leaf 139104664461493)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4489723) (leaf 1238016210762704572061983604852)) (leaf 45631544647683)) (.fork (.fork (leaf 4243811) (leaf 53975463)) (leaf 141303956185305))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4440549)) (leaf 665)) (.fork (.fork (leaf 4587973) (leaf 42334217674757)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4538837) (leaf 135805324288227)) (leaf 443509318355)) (.fork (.fork (leaf 113809185431687) (leaf 99517815234611)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 116008879808643)) (leaf 99517413531813)) (.fork (.fork (leaf 113811198697607) (leaf 35736342732825)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 85222151577731)) (leaf 114912858317001)) (.fork (leaf 4473335) (leaf 127005875364007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 62129856700463)) (leaf 4342047)) (.fork (.fork (leaf 4407791) (leaf 1218209169838954549289179250796)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 4276485) (leaf 4342045)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 836910939368709853920291733522)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 17044242358287)) (leaf 114912724033613)) (.fork (.fork (leaf 4358513) (leaf 1247920940039705221737177874552)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 57285435) (leaf 451026428647)) (leaf 4210999)) (.fork (.fork (leaf 68727597867061) (leaf 4407779)) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1010224359954776731096469012504)) (leaf 68727329169461)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 127005338443943)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 931005867666333557035696324664)) (leaf 35737953542169)) (.fork (.fork (leaf 641) (leaf 4555255)) (leaf 140202699579551)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 119311039013063)) (leaf 29140078370853)) (.fork (.fork (leaf 55528894341157) (leaf 140204310323383)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 57730333745221)) (leaf 4456927)) (.fork (leaf 861672762837928402911926845516) (leaf 4440565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4391245)) (leaf 55530505150469)) (.fork (.fork (leaf 4506083) (leaf 4243829)) (leaf 4596271))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1084492905179650891422031331382)) (leaf 124808194449539)) (.fork (.fork (leaf 140204578660475) (leaf 120406926254107)) (leaf 4538835)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 66528440148023)) (leaf 55401045)) (.fork (.fork (leaf 47834058006599) (leaf 56875785)) (leaf 4506085))) (.fork (.fork (.fork (leaf 55450203) (leaf 51132727140421)) (leaf 4522491)) (.fork (.fork (leaf 70927023825015) (leaf 4292895)) (leaf 128108608643239))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 53188935)) (leaf 4538821)) (.fork (.fork (leaf 53565813) (leaf 4292891)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4374811)) (leaf 4440573)) (.fork (.fork (leaf 4489725) (leaf 4260113)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 112706183602245)) (leaf 62129453998121)) (.fork (.fork (leaf 141304358985951) (leaf 812149115899509319876720754696)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4440477)) (leaf 140204578889919)) (.fork (leaf 458543538941) (leaf 136904835899593))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 95119232573485)) (leaf 4432411)) (.fork (.fork (leaf 136901614280873) (leaf 4440571)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 54712833)) (leaf 70926620958785)) (.fork (.fork (leaf 66526426865689) (leaf 118207768879239)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 58384719)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 128107132035269) (leaf 125908377215173)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 139105067032699)) (leaf 123709622509769)) (.fork (leaf 4260169) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 125906229502117)) (leaf 69826572574767)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 457335431929)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 85214097530899)) (leaf 4456961)) (.fork (.fork (leaf 136904298930329) (leaf 136904835899561)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1143923699357457876775989264462)) (leaf 4497955)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 693292363247137775041065943048)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 450892194535) (leaf 140204444672215)) (leaf 4489675)) (.fork (leaf 4227429) (leaf 44535388872717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 58384765)) (leaf 4587985)) (.fork (.fork (leaf 4571585) (leaf 66524279136309)) (leaf 250))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 4456935)) (leaf 4227413)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 99509896421429)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1183547452611514839356069363806)) (leaf 4210967)) (.fork (.fork (leaf 4243837) (leaf 141303956119769)) (leaf 119311307415701))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 762606125262424593148619816980)) (leaf 4588001)) (.fork (.fork (leaf 58384693) (leaf 4243805)) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 4555189)) (leaf 473846227747)) (.fork (.fork (leaf 118208171532423) (leaf 53328528744465)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4440541)) (leaf 136905775440087)) (.fork (.fork (leaf 136905775308983) (leaf 1129071441495734758279226654792)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 123709890863261)) (leaf 135804250415255)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 4473303)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 139103322218709)) (leaf 58383297)) (.fork (leaf 53332287348809) (leaf 140204578693311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4342033)) (leaf 57039645)) (.fork (.fork (leaf 66526426882073) (leaf 4227369)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 29139004497941)) (leaf 105015105675311)) (.fork (.fork (leaf 53330676293663) (leaf 34637770743847)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 47782756376)) (leaf 141304358772929)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4342101)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 4325659) (leaf 1049828770395719859609753681960)) (leaf 469282267927)) (.fork (.fork (leaf 4227417) (leaf 841863304062557166928214392852)) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 54319569)) (leaf 4243763)) (.fork (.fork (leaf 56548065) (leaf 96211495673871)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 478275953455)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 57613155) (leaf 53332287348761)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 679)) (leaf 4407731)) (.fork (.fork (leaf 4473267) (leaf 4555261)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 123710025179345)) (leaf 473443525411)) (.fork (leaf 4210975) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 24 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 136904298930389)) (leaf 4325725)) (.fork (.fork (leaf 4325685) (leaf 119311307448473)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 1138976170883411369896697168012)) (leaf 40669405231)) (.fork (.fork (leaf 117111747322053) (leaf 47380054034)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 51132995575837)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 42334217707533) (leaf 990414902064898750246649167888)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 1109252612881106658073752371264)) (leaf 131407277777123)) (.fork (.fork (leaf 135801968418967) (leaf 47832447000599)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 57252663)) (leaf 635)) (.fork (.fork (leaf 67626206978075) (leaf 673482905652448238364382052364)) (leaf 53582199))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 140200686117023)) (leaf 62129454227497)) (.fork (.fork (leaf 127007083520135) (leaf 54499815)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 131404458745903)) (leaf 4456887)) (.fork (.fork (leaf 4473239) (leaf 46173003905)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 53926305) (leaf 66526963769429)) (leaf 55958169)) (.fork (leaf 53959077) (leaf 44025258081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4260119)) (leaf 48933703852101)) (.fork (.fork (leaf 141302345490653) (leaf 114912724066501)) (leaf 671))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 95118829920301)) (leaf 56171187)) (.fork (.fork (leaf 56187573) (leaf 4292941)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 70926889607277)) (leaf 54303183)) (.fork (.fork (leaf 461496689413) (leaf 4440501)) (leaf 56351433))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 688339999733990172990103502854)) (leaf 140200686117039)) (.fork (leaf 35738356228129) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4260121)) (leaf 4309265)) (.fork (.fork (leaf 123709085573265) (leaf 30239724216359)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4260137) (leaf 95118293082253)) (leaf 136904835801289)) (.fork (.fork (leaf 4342091) (leaf 657)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 475188568873)) (leaf 464718308107)) (.fork (.fork (leaf 464852542219) (leaf 66524279119897)) (leaf 56859399))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 61027123585067)) (leaf 30238650343447)) (.fork (leaf 935920755438411884356153589818) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x378669284b90e21377e69280b10e2133066608d249bbb18ec6924ddb846e34926ecc4431a49375e0178d249bab2dec6924dd38fb634926e8c3d91a49373e4bd8d249b9b17846924dcb83aa34926e4c3271a49371e69288cb1a4d3716692810f1a4d370e692861f1a4d3706692821b1a4d36fe692841d1a4d36f669280151a4d36ee6928b8d1a4d36e669287eb1a4d36de69283e51a4d36d669289891a4d36ce69285f11a4d36c669288770e2136be69284c70e2136b63dc80909b572af46924da98e3e34926d3c3251a4936963dc8b849b4720546934da188ce349a6cfc0531a4d367659e8d269b371e7c6934d99874e349a6cbcd27006a0c5260bcc171a4d365669387e10629364e57f8d269b231d946934d8f86d2349a6c6c91b1a4d362e2b38d269b1305646934d87941e349a6c2c65b1a4d360e12a8d269b0311846934d7f9a4a1fbc6934d7d9a4a0fac6934d7b931e349a6bccd270be634926bbcd2703c634926bacd27151a34926b9cd270dee34926b8cd2705ea34926b7cd27114634926b6cd2509e6349a6b5cd2701c634926b4cd27161e34926b3cd270ee634926b2cd2706ea34926b1cd270af234926b0cd27168e34926afcd2705ce0c526aecd2711260c52602cc051a4d356e69383011a4935662808d269aaf03ac6934d559636349a6a9c3831a4d35464978d269a9f1ee41164d4d95fa1d8c07b4d4b8ec2177c31c8869057e27ac0c88979143e13740464d4992260c826a3c0131a8b10042dd4d1f9a3e191c1b14d4191ca349c60b8d289a87281c3be85fd1a7619942768d431a3e335469c839909fe0d8c1f986470a560bb40b18d409a870d4c22783629a8316bc1244d3b93b2335469d4d3f99ae34f64ec8d3b94a6092269ccd1b16d6310461f82d303861f246904d3795161bd41844d358ed234ce12b8d3197762ee462e8c5f0b162c7c39783a310ad34be1a9844f09d934ae4ec86b114a6236c6954d2d8e0a2f6c1824d2b88b2334c1244d29854a01ba692cac11a49349e3938d2590d612ea691c4d9187a220a690c4d919ee220a68fcae91a3b29a468dcb6b079534663e7860e9a2f25cc3074d158bae183a689c1c70c1d3446536860e9a1f1b5c3074d0d85ae183a685c87b0c1d3426266860e9a0f19343074d0588a6183a681c0410c1d3406596860e99ff1e343074cfd8512183a67dc60f062e080a67cc60f136e080a67bc60f081a080a67ac6770e2133ce135871099e320ac3884cef849a22e2676c04b117133ae59a88b899d31e5c45c4ce7873622e2672c9471171338e2cf88b899c32aec45c4cdf8e3a22e266ec8c51171336e28c88b899b3200445c4cd791721c1c2864cd591720c1c2864cd3917224d42864cd18c1e088407e4ccf8c1e108c07e4ccd8c1e006407e4ccb8c1e2e5407e4cc9917223042034cc79172145c2034cc59172041c2034cc3917227042034cc195b61c4265fc4510e2132f6388803f062932ee3888b2b062932e6388878b062932de3888391062932d6388893f062932ce3888287062932c63888837062932be388807f062932b620380bd117132ae2038351117132a62d680fc994f069407e4ca58d5e03f2651c2ab01f9328621680fc993f007c07e4c9d89fa03f264dc0fd162e26ca64cc0fd0b0a26ca64bc0fd145226ca64ac0fd0cf226ca649c0fd04da26ca648c0fd08f626ca647c0fd00ce26ca646c0fd16a626ca645c0fd118e101a644c0fd0a36101a643c0fd0216101a642c0fd138e101a641c7e30e2132061ee871098ff25fc3884c7d880e17a407e4c7b880e077407e4c79880e29f407e4c77880e1ba407e4c75822e101a639c9d1080d31c6313840698df088c2034c6d884a101a635c01b080d31a6203816b0001319e203866f0001319620388210001318e2038061000131862038b4b0001317e20387ab0001317620383b30001316e0a4820298b301141014c579666080a62ac7910405314e1cb820298a3021c1014c4f9566080a626c31d0405312e45f8202989314541014c4784062eb43074c45840620243074c4387fe080a620c2030616183a61fc203164a183a61ec2031276183a61dc4b3062930e60548314986f2b5418a4c358e7e0c52619c33d062930c64748314985f180c2864c2d83de1432615ca9b0a1930a6381850c984f0c0c2864c25915a1432611c50d0cfa22e2610c2750a19307e1018165136530761018a191365306e101866713653066101825f1365305e5c08314982b0c54041871098271c5418a4c11862a0c643884c0f862a14443884c0d862a04043884c0b862a26e43884c09862a201c3884c07862a03cc3884c0589ce0c52601c6fb1365300645389b297ff13e44d94bfd81ca26ca5fdcb1313652fe63bb89b297ef208c4d94bf588e626ca5f9cb4d13652fc63d689b297df0ed44d94bed9366218c07e4beb9366029c07e4be993662b4407e4be78e7a26ca5f2c9b3025e03f25f1c9b30c6a03f25f0c9b3005203f25efc9b316ea03f25eec9b312ee03f25edc9b30bba03f25ecc9b30b0e00025ebc9b302ea00025eac9b3145600025e9c315073a1c425e8c19906292f3e5238314979b1a7418a4bcb853e0c525e4c84d06292f1e24c8314978b000439189b2978710c40004bc1804600025dfcb6d00012ef60008649080d2eee0008489080d2ee6000807d080d2ede0008aad080d) (q (ReplayFast.packedGroup 6 0x34da7bcca4511853dde16987509eeb074c4b68aa89ee733043808177133d3dc65188f249edf0de45d38cd89edb056c7934f6b9bf624427b4c1b915c5350e7038cc1133d3af620089ac9a930e64762826f03660cfc01686e1141635244448d431d7934be67b84d91a5e0d8a7b3cbb91db93d9623f8f6390b60e227b0c43707553d7e769895a9ebb06dc79b4f5b8a8e38b43824f59857a3d5e6a28ba09eab00ac38d8b4e9e4b381c66085b50a423c927a9c1b71e6e2e8427b8bb30da239b27a8ce6304f13c660e98f189993281c3328cc909d93b1e2828ec707f13d3e44481529e9b10dc0694cc999f633227a5cda9143e1d0a664ccc9187a220c1b18e2f1e93113c16983529e8f36845d74f458aa21324369896f1a453d0e70782689e83249456c4f3f90360ab279ec869026934ae69585fc9e770d540048c429e7327642fe4f379982381c4cf4f359c2e102a747c71b1d1d3cce66b852b1d3a0922798ce17175d3cbe6108c430efe1a1c1054f2d8bea083a795c5a311853b0635f8ec106413ca671388749e4f1afc47582949d9f3b3c5034f258b8639bc3804f23938623243044f218196136468d87509d1f37b43eb8e8e9e3f213c6e44f1d8d7e14fc3ec82e1011a033c5bc884312f227ac52e8eb50322194418f84f701ba3c32738ce7109813c6e38d8cd1199a28c47868b05162220c45ae4f1986be018a78bc6510802037278acd3f0bf93c4e2a888831e2325bc2644f0f8b9e0b4c1a9844f06c53be62958ef90d613bce71986b10a560fcc3be84ff0bfa0e644ec8ef310bd3c362b78cbd02bd3a5e30e8e969d2b07dc74a4ec39d86008271dc2c91c753b1676282fe9a3f347c39a4e9d9d3a16ba785c779080209e2690c5cf1a413bb677689f89e132c245c583629def3bdc5a74f07864219544254f0588021942781cdd90e8626bc780c95b1dff15cc0014eb78fb215ec75b4efd819e25e44f5886916aa24b454b822b014233e477984d906c6281c42f86d300b227641b785fd13360f8c3be804911fe11f406586bf0af614fc73c4efb898210dc2414ef986c6281c2278ece9def13ec7488aa89deb38ac3344ef399f213641b18a070da6206c2a88b8b16113bc64bc84dc9ddf16f44754eed91063bae4b788789dd3039c773c17b08113b9670a8c8a9dc7147c36182529dc310043bc4edf8aa2348626486d312de3482747cdb11d1d3b7670788289db710045674da598ee3692719ce3306c53b661a487e49daf064404685bd05c214fc3ec4cc999920d8a76ac5bd0a7d39e63ec8eb69d0738ec7418d311cf222ba769c2f916293b4640d885e9d9f13b43324e779cee2a82766cde113f939e67368e7907f139b66d78e6c9d9739344064ec9886e0cea763c17d00e6298a693ce031a4d349658c8b549a4f127c42a8d2702ce3492762cb9d1d870ccc68fc1a71d3b3a7468f82ec9d6b033c4bc8eb513d53b060a9853f1d7f1f644444ead9d5a1b2275ec7d908fa3aee35f853e9d7334f44cd80489d6f0b840464d1d889e34740654eb58d7e297429f81910fb23ac4170831f01193ace2fa87b09d632cc46e3878e9d5f22c449b4ead80e6270c0be88c90c121412755c50502fa01ca754c4370351332667c84d91a5f281c68d8d2f0cc9322e6458cc9199e0822753c125152d3a966a282789d472a84750c86f01e21a0c5af4e9f91b617f274ec163140d3a6e0d48e99886e0fd2747c08f169e3a3c4234e978e163a56591827b0f7e12fc71d4e938322023452e84dd13d625e2748c5f504093a3e480837c9cb3381c660824113f62e846d28e589d1b36bc0ff4e8b85863a264e182131192269a743cc4509193a165e38df9078a2fee0da8bfb05813a0e58185eb0a8e3a0643789c316be04343418aa101e139fe7038cc11752106c58882f90c96002c72c4e7d98ba162a73dc65f11220c1273cc2c916be1a0c0788aa11cef04344e14e459c8a2eca73ace17063e287c6d4818a9ce7102473381f49ce310dc2014e6f882605ec5164e6d9bb226ba735cd95065e23942404e5f9c0e397a734c6d1135d399e54882189ccb320467a8521071a247a731c401176539864808b049cbf06dc4cf4e5d8452275c58888310b85396e21b84c09cb3267c2e98cbe9caf2a442094e55960a24045d44e538bea186a728c7c50581393e1be8e4d92020912725c2451202182a724c831145a2c4454889d7082608a46df87009c8f1de4722c4010025390e20d8573001539065d98e3f88022e8271ecb030cbd34d669985eb0a8e31840f84e3b9c7627c40ef8d349c7731840f84e3989b20d8c68d8e3786a6113a71ace2f110538ce1698353089e13b43328a069c63154436984d89c5f2dac3e44d1b9a36070a68ecd1d017d38b64c08d349a67036c6994d31942634c2715c0b515bd38a63a483429c4f23bc2a14e258c7e08ea711c447006538865bf87de9c3f0f6c4be4e1d8bca076270dca7b0dc93866172888c9c2f138c06b4e1595fa1d8a709c367123138462b281569c1f117c0264e0d96721e6a705c3a1129538262d2819a9c0f292434f4e058542214a701c49d012d380608989ca9bff188410e4dfd97221fb26fdc3e9131937e654586f49bef0bcc4504df58bda34926f9c1e11a4937c65438d249bdf1bbc6924ded85d634926f5c89b1a4937a63dc86949bcf1ee41494de58f7221026f1c7b90921) (ReplayFast.packedGroup 6 0x3340a850f3938a3362878c49b1b9143be4fd8cbea1db11ac85350eb9682429a874c057214d439e0f58c9ca1cb2a5464e50e3813641ba870c32d20dd437e1158a96a1bb25e406750db82760f7a71dcb5f1c753d7671a8e329f6b37e43bc84f70026181a690cfb51a413dc67108f709e4b38847924efd9dfa3f727aace0d1ea93d066fe8f409eb337f46e38dc11eb23d72747ce0d184633cc7474f7f9bfa3dfa7e9ce291fa52fee6fc8bfaa1b338845ae4f4b9bfa3d2a7a3ce171e8d435e70c8554a1ab385c00250d39c3613d2868ce1b1149433e7108070a19b38841e050cb9c220d2a864ce110a91431e70888f6a18b38444f950c39bfa2bda860ce1b05ed42fe711853ca17b37e430350bb9bf22a7a85ccdf90e1142de6fc89a4a16b305451350b39c262a8a858ce1303f142be7118740a15b386c2d950ab9c360aba854ce1b0355429e5f58952a14b37e44ae50a39c062832850ce030cad427e6fe8908a13b38a42e4509b9c2e166284ccddf0451425e71488b4a12b385c4a150939c2e062a848ce170729423e71087bca11b38844b1508b9bfa12da844cdfd0159421e71085c2a10b38845ae50839c32278a840ce19087141fe70c812aa0fb3864118507b9c1a11d283cce0d169d41de7068266a0eb383403150739bfa1d0a838ce0d0ce541be5de8522a0db38a45b2506b995a037a834ce030339419e714870ea0cb38a407c50639c361be2830ce2116f9417e6fe814aa0bb37f41ae505b9c4208e282cce210c79415e7108444a0ab385c10350539c520f0a828ce290f85413e70680aaa09b383425a504b9c1a2b5a824ce0d0571411e6bf8986a08b384427550439c5611b2820ce2b00b540fe7158a1aa07b38843ee503b9c4200c281ccdf9058140de70686baa06b308c4d050339bf2297a818cbeb132540be6fc86c0a05b37e40da502b988e241a814ce131351409e70886eca04b384454250239c222262810cdb1011d407e7068824a03b37e40fa501b988e2dc2801cd95200540666658e1d14993d865f585a11baa12f40db8f5d12a63d841fa4fd199823f4280bcccd1c3e223a696ce071a593f0e60b8fc29a73385c69c4fa19c023e8279bcdd51e6d3dce7038f729cdb38047364d419c0e3502758ce171d613e0e7148f82a02b37f47e04dad990a36b26a7cd5d1a9d3a1e6cb8e869c5f38a47174f9f9bfa3e7a809ce17136a35e43084e5f9982397a808cdd51eb9403e70b8c19183a0fec6ac8610a01b33046ea8fd0a017064452e89eaa01315cc3655007986a2a7443984aaa00b37f43848013083610042b985bb0d022b646528962a007381c03782c50cfd400670189169fff380c2b14fdd9d46212c32a8fdc9cd336bc7008e689c7f38fc4d64ffd97423fee200888a9ff311041704ff793da3df27fac8cf1e193fce2ce89eb105a21a27f8ce11027939f63978bb91cf93da64588937090a3da27f7c02d1fcb0cfc68dc1b31df309bc762cec501d20fcc77c83531a3614ac7f286b09d2f3a5c4e14fed87e613fa751c9c31d4634d27f0cfe10f46281a7f0cacb1fc13fae3d98fe9815e3f9e31c8d498bbe3e2e3b08fdf9fbe125c7c54d3b832e3f8e7f18d3b1f9235227f2cfc907313f8e6648d3a9fc310bc37f81730f6602bc31c85df0ec23f744e18e9708ba125a7efc45d18c60c827eecc6306413f6e701834514953f6636d82d512723f5e7008c0514fe360c3424fd59c520c3a7e9cd9d066e17227e8ce070e013f3e70886409f9b23cc3688f879c0236bc6fc8f8713493f2e39083fc9f93310461f8f989f8f2eec5dc87b506aa0ad45f34fc59c06292a699cd33060938b66fe82bc9f6b308c6ae8d6f1f6934b66ca813704ed3a0e63183210caa212c6fe8c611d0607c269acc6103e2326464985471a6a38b46964d3f88ee149a7cdcd9512ea11dc46a82771ec73d8c2544cd798d20c8466b8153187e31044448f9b1f3234fa7cdcf9b0fb13a560868e94991738544dd8c8a9f872fa41324fc190ce36fc56c4fbf98661f4c502862a9f7b36247634fbb983e306461a86050b553ee659d86a49f6f06f461a82a89f6b26846b682111a9e174419a4fb395d620e46094fb1945e16441aa84cb056a24cc13b806f17fa2fc45f34faf8d0e16427d6c5910d0e24ca7d5ce030d413ea6609817f0d2220e27d3c949096d3e964968b549f4721a44f54fa1980a09f268ecd1d06c53e7e2ad8d6d0eb13e767008e6c9a771ac429583f301d209bc0d9833f005a1b84505891311120c843ec8d3b1f3714fc2fe86bf0efa11f27ccce331a7b34bc71a4f33936206146af855f04fa0b642934cd798d2335c799832107e6054c44487d90a7e1afc23e877d09fe17f41cc8cc91a793e5e42d847e9f2b195414e4d21984638046ae8b6102fe2bac4ed87fd1a9e35e44d04d398aa2306460e8c3f188234e469087510626032c6ce82069d573aac3644f939c1a2d3a7c8cc33087604727c7ccc11c0e267a71bcd391c6e0d8a691ccc11c0e2a62717c0751ade259a68dccfb19f20b4c68d8e2f1a453e366fc815511a62572751c10d1d453e2e74b89c29ca3234c7284f898ae6106a7c3ce45135d3e1603689990d6534a660b8e071b1a14dc6944f838a1237045534f819c023dea7bece071b2a3df27bfc9090e32052a7bec9d31b1619fa7bdcdaf135e391469b4e999d321302733c4131cce))) (q (ReplayFast.packedGroup 6 0x36bc7008f749ed7321c7b552739c4e1b3a938ce27059d49be71381be998b382c66281cea4db30147008832a4d730147008b609cd7381c73552699c3e333406c52679c12042276ecc1f1db93d0e60f8f42a4cb306470e898aa4c7306470e8a88a4c3306470e83e6a4bf389c5c4525d9c16092a92dce1d19961a8a5eacdfb17aa26fa92ccd951c0e01ba92bcd951c0e120292acc051c022d82929cc051c021a12928cd951c0e09da927cd951c0e19fa70ace15199e184a926ce0719821802925ce0719822a62924ce0504e5491e7038cc103d94916712842aa487387c66686e6a48336bc70089ae9d1b3804746523f9b5e3804554523d9c0236bc188523b9c0236bc18852399c0236bc30652379c3a332c1514e0f9c3a332c0cf4cc7998e383c66888a8a46b331c7078cd105f52f6670a8bd9164d36b66ad8401053636b2919cd5b0c2e06546d652319ab624044248dac9b4b2f4c480844b1b4948be6ad8a431b5948b66ad86991b59330e5e982411b4935365ec8d4c9bcb38246618de49bd338246618de89bc738246618de29bcf38246618de69ecf307c7b3522b9afe1a1c0b0825ca45335fc3488a1704b9489e6bf857104b94086611817b14824082912cc230ae61a5c81052239846100414c9020a443308c48088472041487e6118495204148766118193204134ee4e182131a761c844024e9593863a541094fcb938634ec7e54eaf87f23abc24285c49c770fe471d80f10d053b660f88ed90e093d6e7ad81f09ed33da40f8521b83e20d241ef521983e2151c2f54fe1860a22bc375856a9a630c1445788911a613bae1b184d90196220c7758fe1028617ba7f0c9211fc13d267a483629d2f0d8c1f1836e9fdb116402488db1335347e22c83991a3e3fb27a7c4590092347c3fc4e9f9d3e1162753cea708b13fa61cc859d1fd22c640344ec38732012476184fe9a930e642958fec9a4b34941cc4feb9fd60e041cc4eef83220a5477c8eee9fcf3f9c15f81909dab064477c8ed49a37346c3a282949e7b0a5479e8d489fcb0c844218fe508823d3a7f7c321011a3fbc53b81529f2b0c844618f951d2d3afe1908ebf02a5485e382813b0fc9485601c8704a427136406586d311fd3bb677684d89e23032c4418f1111fd3dde7bb80ca9d8b3b1433d859ca42320b42ce4ff9908602347f28ff8a41f210c0468fdf16f21372906c84316f2033a7c5cf8b07ae210a778c08d1de23f7a79fca071e7e0922768ced1140d482e50380590141482652982489d3b3a741245207809214ac3fc4f2b809227644cd4fe39fc63caa610c85b163a3082609c85b0d1a304a6a7c85b0a5a353a902c85b0925480e42d84a8a403216c02a51ff90b62d428fec85b127147ee343877f184135ee34384211af547e634381271a9d47de3438280a3eb1a1c5a251f38d0e1c328f8c6870f5d47be34382dca3db1a1c1484cfd82f6250467e4cd982f6186466c4f1f82f63c7a65fc17b0aa632fa8f5c17b0ee147a60bd8bb0a3cf05ec5b351e582f61b8a8f1c5730ebe05428f0c573042e3362837c573158a41ba8efc573024147762b986bca3b715cc5d551d98ae626528ebc573087947562b98046a3a715cc1d651d18ae613a28e7c40106ca05428e6c401083233626e4c401012637228e5c4010e5a41ba8e4c401078d471e20082baa38b10044c851c3880222f28e0c40105bd46fe07789cd1af546f6077818918252f9e077895717cd3f0e077837b1f8546ee07783351a9d46e60778b20a36f03bc3c251b581de07328d9c0ef04e1310e56e89bd188546c656e80ed184146be56e86231af546b656e8a3918253a1e56e859b1d0d46ae56e82a6a3532b740c051a795ba1e0a8d2cadd0715429e30b8819214d327630b85fb1939468e30b84a320dd468630b8a78a33f185c5a1501b886e009480d519d886e1a2c67e519b886e15840a85199886e0eac8535197886e22ac64e5195886e23448375193886e17328c8c437044d463e21b81daa31b10dc081518b886e2a4a8c4c4370fa9461e21b8588a30b10dc26d502b8eae0d6c81551838eae24c461050318eae0fbc81851818eae0ad45f3517f8eae00f28bec75715d945ee3ab83e0a2f31d5c51251778eae1d728bac757091d45ce3ab88b2a2e31d5c2d3516f8d221044621516d8d220e1c610516b8d22005c6bd51698d221ae45f351678d220a3c74351658d2228847e151638d22276c6a751618d222e3a8afc69111754576348830ca2b71a443d051598d2205c28abc6911571455645784e50ad539f64578b031a613ee658f87811f7239f28a9c901146e33f28a8c901002233628a7c901157e37228a6c9010c9632fa8a5c90105fa32728a4c901129d451e4808512a28b24040f2514392021e528a0c2db205544fe57a902aa27b1344815513b976a40aa89cc9451d0d44de51d8e86a26b06347435133907a3a1a898c80f1d0d44be0828c42a25b082c621512b8c2a310a894c5031841449e10f8d7aa24b2e4c6bd5123871e35ea890c28b1825447e2458c12a23b1654609511b972e40c288cc4272061445e51a9030a22b05b47e151138afa3f0a888c9271f85443e3388fc2a21b1a247e1510b94ae2f9a884c1af17cd441e2dc8be6a20b23746a751038c5a353a880c07b1a9d43fe299901aa1fb278480d50fb830e33f287cc39319f943de2cb8cfca1eb) (q (ReplayFast.packedGroup 6 0x402a9eacf270a9a39e29e9cd51274d4f46774901e9ffb3ff485053cf9aa64f365e79388a79733dc92d4ecb9d9649029e4c76b1cb6431a9e3ce6110613c5e78b8eb0a78b25d49e1c233273d4f068d38bdf1aa2362c8b292592006313462153bfa112371c83253bd8bb610ec4f292c4a777209c08e53b9986a149a9dac6f327694ede2788da122614ed66a88bd122194ece61d9130a74b2ca467d8cf927424e929d8cf4927574eac71c53af9db22f6c98f53ad9e423ddc9d5cc3d1c694ea65c38fe122aa2f6c90a53a797a22c2c88653a5a4ae4e84594813724b238d46b78d6d1c6203848868c1122614e8e4f69256a74318cc1e8939f9c6a38c29cecc35104e149a9cdce4f20ed4e667738894a72f173c31983d11dbd4e560079302a727354c9c45391a4363c8c755538f8e724db29c6c329104e41129c5c15520654e263029100a537358494d5387a51a2ea485b4cd5a1be335479f5385a1864e0e8f78932a7030b4491c537f99e6022c912537d8c4a2594867537b99a63a7a9bccd2f0d612fd67e486b0a63737ac3958a5525264c6a97ecbf525f94dde3b7863322614dd66ed9238a6e720d488e890320593e667678f0f136230547cc8873029e34fa9b8cf071ced4dbe3a690b6a6db16fc926536b94ce48e29b4ccd31d394d9e0a79304a6cb2f7c5f18ed91a654d8e6be8dd51b9e4d7c69d9361889249429afcfe31e454d7664c919ca0d7358420082ef20d54d6e71d8dd91f994d6663092191eb639f46468ac71a6534f64ba82331a794d5e7788fa30efa349423e8fdd26ab3aec73c50ab9e6243548558507075e45cc5ec50ab9e62435428390aaa6a7351493b53519db234ca9a7ce4524753a4e3128a31063e41dc758890b1dc93b5e90c8f5b191a34ca77ccef9042a1ffc76b4fdf9fbe003c3028e929a97352c7ef534d99ca060c579926ea6931e640e08dd9268a0ef49a4534b9e0e3e54630934b1cee3a829a5d219178e4d2c96a8bc71aba36542528d55269a20bc5ab91a722ca495c09b8145235a3144621534d9aaa12945e38d5d1b2a4294537890324ae05e41c48d4f182630b48c1534b9a6632347ad852513da055492b83891f2e42929a4ce6d1b6e100c9a3cf4d20014d163688dd924823c0471652d9a4364b629a1cd8924a54c9e9938e6ca6833c24768533f9f463cf40a68ef0a67b3e5c99dd25310fa429299ccf9721494cde6d092f2a66b147482b5333924a098c998d00b1de14cbe3929056a65b331c786532b9b16417a994ce830b424c9e8ca8402a64b429443e93239b12494a990cc8325194c7e90d8e7aa63b30d488e531b8c163f5298ccebb21ba483498a930320154c5e59481851b1249440619252a62b3aec86e920d001e402a989d2151cf54c2e90d930aa623376c91e530f9eb648645ed8d32a61734c49858e7ca61b376c734530b97b63b627f5cfa51fd63e8c86e8fdca613281494353078de63a1a982cda3250d4c0e5e793019ab2440297fc89f25fb2f4425552fba036120c84652f9816e42ea97bc43b22613d162e78f44a5eb3a7490352f3a1aa3d1c2838bd8a5e339dc75052ef9652173c8dc8e311eee009c6cc9138a5db242c84152eba35611a2974ced125cf4ab478452e59f96376c6ee8eaf25c7318490d8be317be4b62970d1551fc2323490a52df9bea022c3129092a5bb307c60c92b724194b6e60c8c1b20b6204482c52d99cfa34c46468ed8a5af307c60c8c350b554b565f192d517be32346998c6124314b566308f5aa5a7318c78352d19b4e41ca967cc6318c24542961d2c31c714b365ef8d3317c6318c6308ebf1db21a6c75652cb97c639f476c8c631d563afc95d52c9a57e2f8c5ef8bed101a398c77f801312b642e469b8c7918fe1d3490a914b1a6232146438e2ca58f310461f92c59eee3c84961ccf71c69436e7f18f231d562f8c5ef8e3d21b63a8473b8f7919ae4ac69588ed89f73317c7dc52c1a42a34c295fcfcb11ea3da475592bd99ae4aee34d8f22a55f15142d09217a16e351c7164f819b4e320c7368f81101a1aa494650db9c7a2f8c5ef90db255e485a95ccdd324814ade0d18c1114a14ad66e982d105864ace9208e411f1d4ac690d92af991a39ea956cc41187e173c76f52ab97c62f947dc8e3d18c23b62954cc810f8234da802ce2120093bde7068daf1ded39765f48ddf1cb93c6e6658f1a9e0738046d78f029c93381c6608e489efb1a9c6fc8f7d1eca25727bdce011ef53d4e7008dd31ea53e9e6fe8dcf1f4d3e066ec8f80a54f365470384490cfd3c667068f18a06b357c42d800d20694a966af8687174640d2951cd610d0e20743d34ecd988a05ec5778ecca08f05ec2269046a54335840778a1d0f4d4a7e6af8add082a40d294ecd6115ba19ac3d3509997d2185c1989098a53710dc277906aa53335843ab805d0f4d4a5e6af86910ffa40d294acd610d2211bc3d35293988a24042ab8ecca52324043f39046a16b24042c190b4a51f240444e906aa51b2fa448089d721314a2e6af821120694a266af83f720694a1e6af820120694a166b082610f4d4a0e62283571d994a0662280c11d9949fe62287551d9949f649590b4a4f71bc4835527997d2236484c527797d2048c84c527597d214a484c4fc19bfa16847e04fd39b263f4a7ddc873179e3eea739ce011bb632046d78df90b2627a473983109eeb) (ReplayFast.packedGroup 6 0xdc482b50af960243248578cf326ba453408d9280aa1336a41319072aa0f3b9484d55058e564a02a81c3fb22c553f6936817f22c63b3c3ff94f0a9872454a6154eb9e0e2f247ee94c91a4a531c7ca84a529d63e542528bc9264a4d2c7ca8f071cee38ec25294fd29fe4d2474a54eba6ae3c1c9928c611cee38ec2d084bd0da24ca41af933f29d6245474a90a51eca53fa992d32514de030c85293431f5e01aaa80c1cb1e2553fe6c092a6a9fb35545e483890b1a3e5c6a7916122ca40e41fd8c4d12d24982a7dc3c9200152ae7ee8d25178e3d840ad8f3d122a0d3481687b522f245ec7a194aaa9f3135c92a54f7978e4472a74c185220249547048e2320f14c965e38d89249e0e248fe8f972649496e50f88e70262331c50a8f0d19ea496aa75ce6d1dfe256c2018f4d101a37641de90011b7236dc844915115a604c46799220a9df356c6d4910107f63f9aa24c5a10da2512480a54e39ab2538a9add08d06da423aa55cd251c3e056c32e8f3d1fd22454a02c34d052e409aa7acf07299a53d473b8ea129e63c1c73b94c719021d347ee94c91a4a3faca028f071cee531c640874d1fba5324692838d217652ac9ad80131f2a36246a28fc11aaa2f34492826326ae3f9c1fd916302fe135c92a54059aaa2f342d094cf29ae42dc71d88030432395c8088f95280a53bca02874d216e004c6a28e7729ae38eca6785a1179a3554a648d2529d60e248fe8d4f1fae0fec74a8fe71b9e36a495754eb9b122f346aa924f17e6386ca648d2529c63f9c6d48e2d1b9e3a547eb817f22c61ffc8b654efa6ae352ca778b29234e53ac1528371222153ae7878c810e9a42dca758802a9df36245e68c17249e49441528feb1e5653bc0c28f0f1d9e53a48ca8b69241153d664694df25c23a82a79ce7d18c24862a78cf2b0d6248246698feca9df3624a758f0f24aa1fd4a5654ed9e1e0c4c7988d9d1a3953ae7958ecf29d246545b49208a9d33cac1af9208a9cf4c8c6ff920929cb0d7c8ca54058e9a42dc4018f4d0b4238142248e951b9e0f24a5492aea5234a448a754e387f6353c881871329c63cc2a0ec74d19020e3485d8e530b1e5074a029086a9c7368c8c154e198c24b62a6fcd3318c24862a6ecdd91f0d536e92794d990224942a6bcdd91f99535692a94d38eb6460aa68cd7d1b1239a476354cf9f82351c85b54cd9e0e532c71e8e771d42318490c54cb97763ee2a64ce8125a9531e3be847d1d763e2c9068fa31fba349496a8ea11e0e39da970cf071ced4afe95f8b8717c62f7c97054c5809e371c6d490192501530e1a6902ca98321f48165303801e4c0a72ece21124a369c72e54bf9e4e52f648a902ca977176481654b9921a52de61c9286a96b30ec27884aaa9670dc488654b18b1e4332a57ce4d1d6152b66028185223a090c92954ab8e9a404472190baa95336dc80054a79baa40447ab8f4aa94b47dc84e54a398724c12a50ceb31e95399e733900ca93f134c5399483293b46ac08e549ba3fa1b6aa4ccae12061525e3ad8d20a92b365c88e54939b1e135c92a543d9b9650f2a48cd8f24a549a684392692199523e0649254a91b0344428816f2089522e6c8888124a952268bd882728ca3e444668f3aa90f353c8895485a51a2032a41c5db08763ceaa40c5db08ee0472a3fd24b28fb12bca3dc5b51e8951e68d5882ea8ef41a474454759be64a4aa39cb63218d51c6946837ca7d3374c9f4546fa84e4032a36cc19183e0aa2a35cd6b1ad24472a34cd6b026e05147d98c511e75519e6658ccd2199519648a88272045518e2b491989f873f0c059546197a2496492b8d6f1ada04dc7e1910f1e76517e61d9138a8b320bc5ab91a728b24592a2ece1b1d61516e8d39110a8b335b492c53078de62f446b78d6d260e4442a2bcd8b249d515644f8d5722c9514e4ad9014a4d314d493454519c6a3ddaa27c329104e03448114edf8b9e08cc4ba8edea6ef30ec9bb544d8b9e496480182331dbd512e11989751e7551267808e6ca88f0cdc99552c39e920f4431992c2a88b369c1bb8e5ca88736248015441919e320c72e543f9b7e4a32a1ec2c31f1d4eae7a487390d6a4eaa9eacebb27aa4372a1dcf89216d4f269e48f0ca873351496854378cda41c2a1acdeb252550ce8cc83f4a86347cc2c0542f93924842a16cdab201550ae84c8558a8531dbc89854279cae49e2a12c915206550863b78c3b16e65082a11c3292089505ea0b8f48a8433664898541f986a1bcca05cd99281550763a6856921764234a0dce530b1d5066131900aa82f0ce415893aaa82b010c6f99280a8274fbc74453d997a24f626bacbd1182e2ca43798c3b221a35d46b6911d028a493aa08ce432495503e6c4940da646030c927540b8fa644c2a04c9b1030a149c16c926c9c93392484354079b56045472e53fba7f63d22a02c52121f1500e0db924aa8031484786502fa1ba384c4b28f27122a40ba9ffcf2d213236fc7e853fd9862053c29353fb895e16d49d553f9a49e4fde53790a4a7eb2f2c1669038a7e73b4c83b4c5998ae316488b53f19ba63f429f7cfd71d8d4fb60aa90a4a7d7249496853e99e5a3f429f3c0e1186644c29f2ce131e19395672a901ca7c34f8c36693e0a7c7176c21d939ea7c3418481e87250ede4e7a9efc35918254f766c59258a7b71fec92653d99aae227c88653d7943e)))) (q (q (ReplayFast.packedGroup 6 0x3a32abdd255184e45b2abcd05f21862ad45ea557783a600ac66c5575825a4942ab9cdd31f0d55c68d28a7320bd55be5e38d5d02fe2d5c929925510fa30a481691fb17324482ab3c8132ace096aab6cd8f24aa30948c153399fae494c5ea887d26721a4a840ce4d1b96424c6dc8df32002454c7a691a101760fd443090811a1a4932ab5cd8f24aa279c7bf55699c26171c6a655678b8e331aab2cd850bfe430aab1ced320f555865e38f7d1eb639dc7504f7d82aa27b47be555f990636ac561928caabb363c7eb85ff234a29cc861555b9c36349470e8ac31fce25c47f48bd9121643547049076aab355547f4555793a617fc9c255558b26242c80e91cb002554669c38ac31fcd4e0e6c58ff727063dfa6a6d0451e794e166c59385249d36d66c589d31fee0e2449991fd23de4954861905f1c46267470d907512163fa2a89cc8311e642dc4018ba91bbe544c64188f3216e200c7a68d531b6a543c7ad8e771d41544e8a68cf319ea3aa44798f6f233a2da40f486b2a5e74e0c995550f9b16274c7fb955312663a548f783c9200237ec86154f5a9ea5544a9b950f18c23c1ca6392f31baa3f74a6492f129de34946d38c83299623cca889517270e42dc8ee8e951c3a233c2508ac30026086453f8d831fce351472b91eb1ab238b48398f8f201a3dcc6fd8e1b1c0a55149ab83fb2a254bce78394c71f2a3f74a6492f129de34946d38c83299623cca6b9387216e477470e8ac300263f9c6a292f325e22b0c7f38d591b1238745dc8bbb299235346e78e95089229fc7eb8a2f02fe46947d791712302457c49994ff24a220445fc90691a4e359ca8c8bc11e6223e4855551995863f9c6ac9519220935365618fe71ab238746d38e2d1a9a1e6474a8fd72a3228baaa5d54b216d554e6c48fd71f5a4a9aaa8cc612a51553e640838d1a6d553664095472a973e246ea800b1f1d552671880271eed551e2c98d36a87750ec00555458eea40faaa1ca1f063e3e4aaa0ccc70cc554eea9d9014aa7f33cc38d9020aa7b18dca9dcc7320e954e68af8f311d9e368c3588feca5e735646c48bb917764bc4a648d9507f635346e78e95089229fc7eb8a2f02fe3ebc8b891732302457c8b189331f6253fc5fc90691a4e359c62992f31e7535366c48da725a238b470d8dfb0f323a542248a7f2a273f5c517817f22e2457c8348d671e6154de7838c612a1b543473e550fa9ea543c6309528aa1f53d46308f072a1e531c5dc8dd51fba3174a6492f11a4a2eec6d38c83178e54448ee953725e254448ee8bc71b4e53246928dd52a2639dc7508f5b17fe2ff45fc8d4d178e320c6d3928d15863f9c6ac950316ae0f145fd4d4d83621fec7c782c31d2a3f5c53f8d83145e05fc8d2917122e645f4417906917f63594a8191631fce353421f86dd21ae3fa40d68b372115544e5e392f119062ee45dd94c92a264a343fd8f8f05863a547eb8a2f234a460441793ecaa6f4d5ca8b8e951fae29fc6c18a2f02fe46948b89181105e4fb45fe8bf917f641a47098d6522c63824a8c928d213206c43fd88710bce1fcc1748e2d20e63e3c7b98f0d166e31ac639892511be331c80b90c4aa6b31cc83b55338f320f24a8e91e521c554c65e490a52072240c4b4952f9aaa357460b916122ca540c7d9952d98a24982a95cea90d6554a65ed8f072795549e64184a119ea549665f9278aa47547c8ef91d30d6641bc1af9244aa433824786551f829a0b1c837551d8f3253eaa8dcd592a0554665618fe7042a460aa8bcdd505861e647c795159eae38b2a89cbc715863f9c6ac83fb2a06353c5ab93ed221154466418da71baa1b44736880d1cc63bfc9468ba109423dcc87b550f9e0e3e549788da7178e543c63085251eb639dc750550fa64a543c8ee882f1bb21b448d38e6d29fe3bfc74a895b0f3238b2a87cbc718c24fb47ad8e771d414a3e6b0928e9cbb320c4678a311cb942be0a682c72329541e92a8c2529e14bc697894dea9fb3a04a6f54ef9c7a54369789218a9571b4473653cb9d023d6a8eece771c7553ae6ac94f387f64402a85cda3236153d678394f52a1639dc75094f31e0e53ac8ee94eb1e0e531c9e59011174235146ea8bc91fba53246928bb90b423554a5583c91d2a38b47eb8da902fe540c7f354aba95606dc80894c91a4a2f246ea83f50ff6451c7268ba11a8a3fec7b08d552a1a1684a778e2caa1b3c3c2d08f2d2a1a34341e294fd105e2d5c8d291631fae38241fd8e951fce53ec6d48db921164d740d6872b2a0d53f66aa8bc91fd640b481c887d10b2135ca7e550d9aaa16845e494c91a4a54344178b57234a458c7eb83fb1d2a3f9ca7d90a11b72344c9ae8cf52a0954366aa8bc91fd60f14816903910fa216426b94fca79753ac7838e771ea638ea8eed4c926ae404479683f5231e2e847fd8d450ff6452400591dd2012476476991d11cae06dc6ea8e7717923f746928feb191a3174a6385a1097a3d847a98d5d1aaa3d047ac90151c5a529c70f8e3b1c36352c5a487751b8a36dca7d8e951fae06140bf91a51e1e458c41787471c1208549e586d513ba2da463a8ecf2a1a38ac82b94f0aa1b330476786b12a1a3304709901f215e02e479e550d9792305c8169039122a240c42c8f3d1f663fb42e390af182a488a9e5d0e3029a239c663924327963c32a85cc8d29be4b84750505790b2) (q (ReplayFast.packedGroup 6 0x233c6a184631cde4212ad6cbc7207210fc8b155ab8cba50caad4cc831f463e9456688e11e56402cad3c8cf1a8636aca1355a5919e118c86c95a39df643126b1cd8f1aa635745dd8bb7050a0614861905f24aa3f5c55a8bd5147a20fc8d8929d2af630a48b58c0f220150cea198d42a67b29cc36d91a52679497e79580a30252499c616925f1f66358c7e2555b9906310461f88cf1ee239242578eec9db7354c86e8fa308fa3aec6498c99199a333c69a8d331d423c8c7558ec71db24c7c6c794cb2a5e2f1c314882f16ae01acaae91a522c647bc7448e8b2ad63dfc8618dcb1cf2386c55a8dfb281a484476d92ecab1f53246928e811a6956868f7932aab3f32047e6540d97423e3a9c6c74f271954be5e381550c524292ab1cbc727d9562e2af88d4a9eb53d4ac58c612ac555666df8dc1175239348494db3976e2b1c6c58d5117b64cac8618ab511c22b345ea9597107d55ce6c593852186030c53991a524a5564e41a82852202554681c843f20bd558ea638f071cee3a8490c8e3d2ac6532c6409551097a35445ef8fdd2b261b44ab98f951b162b1c6d986d11902164c80e80131cc639a46e68e9508924e146fd8b9f2ab136ce9ab8db3159a4cac53991a71a8136ce5638d8b2b363a5422d86d11b5e320425e8bcd176e35445ed8e95077a3734734880d0806398c7a69189232a004ca7d90a119de40746d987c1259e33146798e19229a301ca97887f107e2f5486155939e0e39dc75092191c7a558ca65955118ba12f45e68d5117be531c71d8d8f2b263c1c73b8e3b1b1e3a8490c8e3d2ac6532c5e695511fba2f7c6928feb1aa2531ca06809d2b3e3f5c0c2817f234a3c3c8b18a731c1256840db8c81097a164c85d88031752004c10c8ee11cae492c767958f1bf631ccaad909eab1f39848c584bd18ba4664a728eb902b608fc99655a1a6ae540c3ff8fe72b4237ec127958f213d568678781b7190212f4ad08c81097a002c7c490bb071a3b3ca7855a19cbe492c6df8dc12b420e3431290bb10062ea48cc8e4d0272424aad0cf0f1d9e53c2acfd4c7190212f474a943d00163e2485b540d9cee38ec6c784bd179a35445ef94c7281a531c64084bd287a002c7c490b6a81b3a547eb8a2f02fe46948b18a731c12430c82f8b9f1c363fa46a693570ffe460aac9cf95158e554c74a845b0792564c9ab95992a06565c566932b14e646948d3940cab3b05147d9559b9aa22b1c5e694ff071216346a787ff22d956660bf858d2819565e5e68d5d17ba305c8b0916524c2313cacad29522d5564e6408593203a200c5d4918b29ca42bc7308cc72b2233cc8a85591979a28543318e091c3a521aac7c4351fd1556e70d9076a9cb2da4a724d4d9902164c48590bb1803391c83b55639e0e39dca898e3b2ac6362c6c28f95256a3a52ab1cf071cee544c71d8731179a35745db9551182e558c36881b71ba64acaab1cf9526965634852903914de240ca2b8389003a304aa8ccf0f1d9d543e5bb923d1b6b3a4490e558d905e55848d394fea15b35744d591f522c2455c8d49261189e31346bd8729215a1ffc8fd50ada4ce42b4614906caa271cc45e68d5d1aa2305c6c795131fae05fc8d2915722ca458c4178a73214a54c482f8903135656347d955139b1e1cc45e68bb71aa22f6cab090a510fa494c51791a522ea29ccabc558d985a499aab0cd5117b61ed4035917523de55e2ac5cf0718c2562aa1fc8cf1a6e3deca1f8ba8ab17562c6468d3324324b84750558ba9ea53bcac5956111e6354ca6392f12b1a4bc44798d53298e320c6ef8fdd2992349485b8ba92a26531c64188f3216e004c7708d531fba53242c98db51eb639dc7505513a6ae544c6d88cf3229a174c73b8ea11eb64e0ca8788e11b7e5462a87cc8311e642dc4018f4d2a1e4e0c6db88e12a31544ea64935711e6354ca638c831a4a544c6df938715863f9c47093831eb639dc7505513a9924d5ca638c8311e642dc6a995130daa558c40180132992274c4f693851bf626747b791cb09aa3fa2ab1cf5b1cee3a82a89d4c7190623cc85b80131aa65324a899563086638146c58d2513a63fdc9c28179071224cc6fd8c01180626748bd91fd23de472c7f4932324aa417c7058af905b214ec6a655639eb639dc750558da3ba1b446418f871b9a3a5422495571eb639dc75055619f2a4bc447994c719063f7485b80131cc65584a6492f1190623cc85b82191cae50f474a8d5317722eec7eb8a2f2302320c47990b70432395ca1e8e951fae46945398d8f299234945d4955f1fce55747bf958d0b26363c64188f3216e004c7708ba929922ff45fc95631b7e372c9468e9514fe3f5c517817f234a45c48b9915f14e641a47bf8d672ab5558e5fc8bfd0b26363c64188f3216e086472b80131dc2200ca648f731f1e0b0c74a8a7f1fae28bc0bf91a522e245cc8af8a7320d23dfc6b3955b270e371473f8cf5233956364709356aac3477436892b8ab17532cac595611f2a2f1c6a98fdd0c524fb44178b5700d646948b191ef1aa6559474a958d1c1253246c7955d24aa3dfc8618e951c46279c70d8ab5287a4d5c7f4800b1216558aac6d2b523b9562e7ad8e771d41562684f904d2b0f37ec70591949d2711c474955859d8e560e6e98fccab030e34312865d203a55fea0d9084aafb1b446408593203a004c10c8e632aee) (ReplayFast.packedGroup 6 0x444c6c29261187a3134628959321ba3e8c7d290df24163a5c13c8f451e123b447888f2b0f4a43649be8e13205e3c9c413949d105d4726ade905f1f3e36146fd8e891d1650347318ffb1e0a472491e94fb214236e46db8ce5239a33745bb909b24de402c70c95032b5d573e7bc8d8b2b1a573c852905f218629bc48a8e1b1bf62ad4a2b8f2724220e2457c908327ca474405255af907e2f52adec6db10fe3e5ca984edb9cc64ae29f2cf971a9e40e470493e4aba71df423e8ebb1d7e1a6c6a98d5d176e53d486e8fa32b1e574c3be847d1d763afc34d94f521ba531c76d95bd08fa3aec75f869b1e463aacad786d125723a447318ba119062fb46d78cc12b5a16fc2e995c121f156b66e98f8eab5f4d9436881b71ba6350c0058eff25713b6e3be847d1d763afc34d8d5329ea43747d18fa5298e3b6c6928be3187e310496a8f231d423aac7638d8f2b5e36fc6eb8dcb1d123f5c53f8185145e05fc8d292e922e245fc4178a732562532c5e391631c1256b45278f2b214e56ec9b281b7097a56fca8187ff20163a9c31295b91c3610d496f921126721152adcd09f173e4844159865d2672120c86c55ad97c64ac4a658d5321ba3e8c23e90c320be37ec5cf92112b5a56e40db8e1b22ae31046a98d5d21ba3e8c7d28ebb1cf256e4646931f29962f1c81c84bd22c642947098a6f122a240c793836b192a497aad7c47d1d763afc34d8f231d564b547638d8f1d423b6c6a990dd1f463e94ad7956f036e16fc29788df1d164b347eb8c8f19060614517817f234a4aac974917b14e62f1c5278f2b119e56cc7d18fa5149e4ba47958c1f1836437c23e8a312b4a28c470d955b1d2e482aad2d09f173e48442db890b2b4a56dc79355b39cf256cca8187fb20163f446d585b519fa49e2ab7c47d1d763afc34d8f231d5656bc6c78d5321ba3e3c3fd956f2b66323498f94cb178e293c8be8835030a4404929925510fa08d4816517d897a3e3c1fa8d8f25aa3a8460c8c1d1836354c7d18fa508fa4ba47959339242210d4a71900b0c4a45f47c78ba11ff63cb41fa87fb1bf62e7c74494fb267a36e467a95b4a2fb427c2698a730db645f48d28d4f21ae074492a556f88fa3aec75f869b1e463aacad78f8f00163b4c6c78fc9183230746a990dd1f463e9473c956f191a4c7ca658bc7149e56c4a1984d314e61b6c8d28d4f24aa30a48c1556f9f1e002c76987fb1b1e11f475d8ebf0d363c8c7558fc9183230746a98fa31f4a4b34647955f2556402c5e38a4f2ade56a426986db1a9e08548c155d39ef236546c595d3192632646998f231d564c7c76c94cb178e3df2ae9cd2517c63c8c75592b129961a9c5e395cf20be430c55a95d1214a29bc481945702f20e246a78c13185a460aae8c7b5105e45d48d392a717a94fe641a8b2927f1573e53986db234e3e5c9fc55cd9eaa3c64967532d992e056c85386252659572e6e981b71f1e572600586d11dfe4ae2ae3c6d1036e374c95c8e6317423e3a82dc9692072416c8d980b2ab8b0fec80795c3a3760202ae0ccf521dd56f66e98d531f4634946498c991a6a34cc7508f231d564c7c76c94cb2a5e18a403586d123de5594745940d1cc64ae2adfd0dd1f4611f475d8e792b7e11f475d8e7921ba3e8c70d95bd242256ac11787fb249612bc2da8eeaab7f427c5cf92110b6e56f6127865d192956ee64188cf251a49d493b92790b6247448ec88cf190632447fa8813196633cc67a8cc7239a33f41638b690bf216fc35950a79c262594a5f52b1a56238f264acc952672429c2418ab110c2421497686251c2956e670d91571882354c6ae8fa31f4a3aec9668c8f25562f1c81c9163214a384c537891512063c9c92f8c83119e118c946883121b156de05c9464ab6b16d494055b398323aec9668c8f2abe4aac8058bc711c2538aad8cbc7030a4404ab792551852499c8d88844a86712f47c78ba11ff60fd43fd92d51d4243747d18fa525d23cac99c92112b56427c6fd8b9f1d124cf4a7d8cf50b6a14846dc9292a673093c32e9198ab57386c726914721ba3e8c23e92111dca25c480586251d694cf625e845b233215a48a9556f978e0614189910124a6495470482150486388c8b694f12ade28c46b98f931c364152ad4cc831f1e2e847fd87fb25aa3a847d290df25d23cac4678a31251a36dc9058e972ab6386c2db909f242237ec5cf94fb1d1156be6c792d51d42354c86e847d1d7656bcad481b71d164b347eb8fd9191e05fc8d2905f255620bcad655a99f462f8c6b192e91b1e354c23e95a9191a4c7ca658bc7097a4cf47d290c320be37ec55a8acd242256ac79555a997c6358c9748d8f1aa63aec9668c8f25562f1cad4933d20bd56be86e8fa31f4a2f8c6b192e91b1e4b547508c411aa6357423e8ebb1cf256bc70281b70a5e237c74592cd1fae29fc6478a2f02fe4694955917122fe455c4178a73178e40e4861905f214a458c7098b9f1c36245448192111e4e242cad2925eab5f363c5f195af191a4c7ca658bc7097a4cf45e38d8f1aa62edc7d1847d2186417c6fd8ab524224ce48d2882f214a2454793836b286556be6c78c4117c611f475d92cd191e4aac5e3933d178e363c6a98d5d176e3e8c7d2847d2186417c70d8ab524224ce4517817f234a45c48ba917f22ae458c4178bd5214a40e453f8a6f122a240c7098f2724be))) (q (q (ReplayFast.packedGroup 6 0x3afc34d8f231902354c7d185932afa42ec76388031752004c10c8ee1267a23cc64085932176004c7708ba91c9a200c8c692d51d42306460e8fa31f4a497c7448fd7030a05fc974915f1e563a4c2db900b1a9a3824809533da4224cf47eb8b9f234a29cc84f533d9c9a39848c68f231d564b547508fc91f463e9474483c9267a462c6c58d9518ba306460e8d531aba2eecac48185145e05fc8d291fd25d24a648af8a73224e404c84f8da31c1237ec75390af19e6331c50a55899b163f2460c8c1d24aa56246c592551c460a14189909f202641546fd8c2f1afe539ca9f8ea6ab13437c9058e971c46437c97392e91e7e3cac669835f1d4e41d41b0857b24254cf6805955f1d264d94795845b25d20614a73556f9cf255bc6c588f31e463aac96a8ea11902354c7d18fa508fa06140bf91a51f5e4ba48af8a7312663cac807909f071a402c6fd90bb0c4a2ea4729955f0b1e4d9499e8e8908922e7c92892111c561974866556faade30fc6ae8bbb1fae522c92a92270eb6403c6108712aadf3b1c3688fcd216e37346ed88031752004c744918b1cc2398c2248e8d1c4655bc6a983fb201e1c4c04091ff236a5622ab7d00b2ade384c1c68f2b25d20a1407d909f2b0e413aab7d56f050a03ec84f8dfb173e46549088e0b19ce2be48268cc71c123c343128eb8aadf388c86f920b1cc24ba47958e970c4a484caa08ea70ffe366c0968c31192956b6a6395d319021df423e8ebb1d7e1a6c6a994f521ba3e8cac78fa52b5a3de46c5956f2556362c6ca8d531aba2eec6498c991a6a34cc7508f231d563b647fb89ed07121634499955723fa4a8c744916b2af6567a955cd2525aa3c8c75088f325563c8c75588f325aa3a845f18c811f463e9423e8e1b086a23845669211201656046c58d951aa635745dd8bb72aa65664ab9929517aa45ac88d8a3cab033b1cac088f3190236ac5619386ab034d94ac08dcd1f99560674494ff16524ba4ac08f2aa5574cacad7828514e63b1c97491a7254e49647448dcd1cd2398c009901d071a2394795556f8efa11f475d8ebf29ea43747d1958f2b5a3de46c58d952ba61a6c6a98d5d1776531c73c956f192632646658ccd199e33446998f231d56573c9c18ed8aadf349496a8f231d4255f476395532b3255bc4798c812aa655cc7448dfb156a0f24aaa9210aadf4a54995916b223629ca64ad25123724a2aaa0ccf30116204a99ec8f319020e3485d8ba91cc2200c8c58c5d077a4cf48cc8cf502b6550292fc8f3079256e2942d41b210d489e92a875b1842460c9139285224956e66408a092aa9484e2e78c41187e3c4467b9212ab7f38ac82c54d384b2534c2b655c1a29a33cc8a8558588fa3aec75f869b1e4634d464095831d8e23cc67d8cf9199a332c7d18fa51c3610d4470949d2422402c7958edb1fae06147a29340a93b32041c690d9283642eaa4dd49b1efd3dc68d78d2517c63c8c75592b0a35f324c756931eab3f3b1c6e6959ea2374694abd557d91e655f2ad6d4c72ba632043be847d1d763afc34d94f521ba56b496a8f232236164c23e8ebb1d7e1a6c79192d51902354c6ae8bbb11e640740098e63205e3b1c6c791af1f462f8c23e8ebb1d7e1a6c79192d50b2623cc640901d0026398c8178ec71ac6363c10c8e571dc22ea44018ea11aa6386c7b88dcb1d123f5c8d28a73218637ec55a94e524224544485949c9ee3386c7d18fa525d2310461f8ebb1cbe4b34aaf8fd11ee6402c09483371e561e947b88eeaa35f417c2698a730db621fc8d292551fae55ec8c19299185246bc6078d4ea23739e488d88f31d564b545f18c811f463e9423e843511c22b34908900b2b0a32046d58ac3270d56169b281b71c323cac9748d632b09446ead78ec71ba63f32ad6d4c72ba632043be847d1d763afc34d8d5329ea43747d18d25192632646658ccd19a234d46998f231d563b64ad6847d1d763afc34d8f231a6a33446678ccd199632046a990dd1f46386cae7843511c248448058edb2aba3b1c6e98fccab5b56b44798f231d4232047d1847d0b2640744018ba90026396c7308e630cc633cc9678b6906be539495c90c71bf63b1c7938f9f1b1e55740688a7323de3a248d28a0924a64844061911aab5b4d5cad68d531b1e3dfc2698a73234a49543ad9182ab5b3b1c6e98fccab5f354c6c7905f09a629cca69d1a529a6495270ccc81071a4ce440190baa93b1c6c83b502f8da24ae288dc09522353b6e69a8ea1199e33347448e8b0792372c84191c90ff6350a8e4cccf199639348a8808b1d61420e50484d5098a420c85091e5096155ae6a9882f16ae01ac8d2916323de55aaae7ce1b11e6320486e8fa308fa3aec73c8593203a3c744018ba9002625c47648e611dc24844331890b19e641fc83a8ce5259d574e3be847d1d763afc34d8d53176e53d486e8fa32b1e531cae98bdf17b62f347918d251d5632646658ccd199e334476c8e3d29961cc4ae7877d08fa3aec75f869b2ba63c8ca7a90dd1f462f7c6928d3517b63aac64c8ed91c7a532ca898ec70da21cc47508cfb19f233446678ccd19962f346a98bb7298e374c8e48dd30da2354c95c880d0806398c7308ec9281a3a2c6c293e50db6417c8618e1b1bf62ad49769210a3934d5c8e48dd30da21cc45e68d5321ba11f470d84ad11c22b348058edb01ba50349f28e8b083e) (ReplayFast.packedGroup 6 0x614517958722e2225c6935587a4263a5a617d48b110228bc8d2806520961ffc8c155899ab25712a02ceff12b6422292fd25f178e3e8c7d2847d1d765354a7c900b25d236a4795940520e6189480a8dc1166e16849668c8324ee470c7829284a4bf3b1c99ecdd90da24904a248eff259a256c96852859dca4242a02c1b11d663934aaf858f26ca307c60d8fa31f4a11f4795862525be3a9c3ad9255145e46947d7917b105e24cc8539087210a38ac0ad865d24a23c9c9088a6f280953e60c294f8a44f10fc88055bf9bb2565ca249364a7ab386c7d1847d079e18c4908900b166e3c466d49088a9ab0feca8d8d59220605fca6a4d4d9b3a3baaae0d2d51d423c8cab7cd891b023b1c74494490f324b34ad8cda7268955566ca8bc71d564b547e48c19183a3e8c7d281852aaa3e8c7d28c8325a250e44ad8ac31dfe3b4c8058d592b6255baaaad3650b42512480a8ec712b606c4a568ed3228e3934a838e932b62356480555858baa4842acbcc83119e50e276dcebb1baa4f049668c8325a250e41dc8d450942395c7b990faaadf3b1ca81c6d12481527679387b522f651927ecce571ee54f062d090111eae4052a1ccda7287249daac8cebf0d363c8c96a8835030a4fe48528f7910fa494c76395cf9ea6544496651afa35e56b675f869aaba71df423e8ebb1d7e1a6c6a994f521ba3e8cac78fa5298e574c64095ad17be2f347918d25199633346688cf919f634d475088f32b9e56445f98ac7013a3de4ac18ec71b1e4f044798c811aa6164c80e8ba90432398472b8f0d287a3824744916302fe3f5a9e0d35729c6402c9e08fd71fb2061484f8f45173e3c249088ed11e560acca4e53c191e63204744943d00163e2485b55918efa531ca7a90dd1f46563cae995ad17be3494ae7847d1d763afc34d8f2311e634d47508cfb19f233446658c812b224d5c9e08e212a0635f46c58d8f1b0a3de47638e891d161b4473484031d22398c5868013174240749268e130f8238ac81f8f272ade37ec5048f9f242246d44e480b320c1540e69a8cd1199e332c5e68c811aa63e8c7d2905f050a29cc36d887f234a353ca818e090ffe402c76d8ea719e637d412d82e901ba3a4478292232136388c6df8e6924aa3b1a9e0cbcd1d763afc6a993c11d763afc34d8f231a6a3204acb8d8f2b063b1aacbcbcd1aa6417c539887f234a540cacb8fd72b063b1a9e0cf79265629cc9e0887ea3933b847868e8d14b25732abec69b25aa3c8cabe8ec6a9cf38f47b88bdf17b63c8c6928eab19323b62ab7cf4d21420d3cab74edb99f233ec7a28f091da155be8c48f4d232a42846778cc4ab2323cc5e68c811aa6164c80e880317523984ac88f0d19e63824967916329ca21fc6fd8f9eab9f11f475d8ebf0d363c8c4798d3519f633e46688ccf199a332c64090dd1f463e9470d95cf086a23845669211201655bc5638f791db6560ca4e8ec71e563f5c0c28f45268155be34d8d532ade3c8c4798d3519f633e46668ccb179a3b6c6c294e711e6333c6658d531ba61b44734880d1dce39348e48eb109aa382487191631bf621fc86154e79d8e539c7eb8ed1030a3d1478454e7a93a3caaab7cf791b16566c6d9959710fd56b6a6395d319021df423e8ebb1d7e1a6c6a994f521ba3e8cac78fa52b5a55bc640847d1d763afc34d8d5321ba324c64c8ccb199a333c6688d351a663c8c7558ed913a604647bc94e72b063b1c6c795851efe29cc8d29492a9cf23cc7918ea11902354c23e8ebb1cf2573c2c990bb002608647318e57205e50f47638e891b1e526c7eb556f9a4a3f2496a8f231d423174479956f11e611f475d8ebf0d363c8c75592d517c632046fc8d5321ba3e8c70395831d8e363ca73847d1d763afc34d8f2325aa3204ac18ec71b1e381c66088f31d422f8c6fc8d530b2642ec4018ba90432395ca1e8e891fae4694539856d0f3a031484f8dfb173e539490895550daa10cc7c78dbd2b81539e73c94d30f3a0314a738fd91fae427c0c2817f234a37ec5cf915f0e8e4844807900b1882306460d8c8121ba3e8c7d290df24163a5c6a68dd71e22557c9b281b724264f5460c8c1b1c26279482c53d5a176200c10c91991cae0dac69193d52b7d3c4674b8c8117521fec85d8e1320b238ac4f2924b0b7e3c426a6cc19183632046a6955f26ca06dc72f800b07ea3e248cc90bb0ece384c8ce905919ea37cc715872b252535365d487fb21763f4470995bea9cf11f475d8ebf0d364b5464088f31d423a24a1e800b1f1242daab7cf791b2a362c0d0956f11e611f475d8ebf0d363c8c75592d5190243747d18fa51c36539c21a84ad11c248448058d4d1b1636544798c811aa635745dd922708923f5c0c28faf25d224cc7959251071a189471592852175489e4798f231d564b547508c3f19023a24913818525d23cac1c690bb10062ea4aaf9365077a4ce26a6cec70da23f3485b8dbf1bb6200c5d492c71c9a557c9b2824f232a135478491511da24b7c79554e79c36362c47992d508fa3aec75f869b1e46306460e8c811aa643747d18fa51cf2164cabe90bb1d8e200c5d480131dc2539c4858d4d20ea382438d831f1c46402c92a818502fe4ba48af8ea71b464352a73c47d1d7639e470d8fc921ba3e8c7d292112b5625c4795900b25d20c7c0c2907718e6539aab7d56f1b1623cc96a847d1d76)) (q (ReplayFast.packedGroup 6 0x11f470990a717f6564476d55bf842a458aa5fce130b8e52faae0cd351d423a24745943d2a2e2e846db8ffb2a39561686e8c93193234d47508bc71e463aac3be847d1d76561441a81852ac6429481c8fd71db2384c7448d330f320f24ae05585978e2eec5dc8bed19a2333466590dd0efa11f475d9585178e2fb4aaa90a5207256fc43e817f267649b46b6875b046a3baaac2ce79291256146c18fd7267653e45179563214a46046fb89151aaa3c9c8b1814d1c124f22ac2cd351d423e8c74483c90f323a2c5e3877d08fa5224ab790a52b0a0f243cc8bc719a2332c7d1847d16ae46cc05994f91ada458c7048f0d05d21dac79691a11d6642bc926951d1e4e38ac6db8ae52112386c5a4942f20c1561676d892524bd57066aa95c12ade39e2775d183220555564178b5729f235b48b187ff236155be6688ccd1bee2454793814d234606ec86354f9905e46945ab8d5d24a6495412191b1184a30a48d68d7122c552265e38bb917da3e8c3be847d1c2628c42e390391db63c9c3da882f22f246ac7a19488a9ab234cac8c85926a1574e630877d08fa3aecae994d31d7e324c64c9590985f046404e9312ab9f33d48a655c59b26489e82f8ab52185564634d8ead2615497e6ea8e891d1650f45d08d451ff6422c6db951cab832f1c41a8185220240e4852823510fa49b2adfcbc717762ee49f6953122d13b6e67d8cf91e8a3f667d28f2b1e123b4299dc17f16ae4ceaa4ec80d080639347a690911b725472a69d4f521ba3e8c3be847d1d763afc34d94e72ba6563ca638d2508fa3aec75f869b1e463aac97192d51d422f8c5ef90dd1f46534c23e8ebb1d7e1a6c7918eab25c64b5460c8c1b21ba3e8c7d290df178e52747ec847d1d763afc34d8f231d564b8c96a8e1b1db63de4adf85a92b82497aadfc47d1d763afc34d8bc71c363b6c7bc8f231d564b547d18fa5264a3b1c6ec86d124823bfc4ad93d52b7e3cac97488352b2240e46b692269fb33f64ac4900b02d257144b4905b0b523de4ae78ec7241630bcac38835030a40b443e84d724d9571675d8ebf0d363c8c75592e3178e562480582631f923e8c7d28f2b25d257146b691010ffe53c2ae2cebb1d7e1a6c7918eab25c636a496a95c5178e3aec75f869b1e463aac9718fa31f4a535480582631e5653e497455c59d8e37643689241268a20342d0955f25993f665e38c19183611f475d8ebf0d363b6c7bc8fd925aa3a847918d7d1ada36246c095c51d8e3a2480586d124821e646d494049fb33f642d4905a9fb311f475d8ebf0d363b6c7bc8f231d56497c96a549d88fa3aec75f869b1e463aac97190dd1f463e9473c949d1fb24b54750847d1d763afc34d8f231c363b6c7bc85a92ade386c23e8ebb1d7e1a6c7918eab25aa3a846208c3f1f463e94aaa8dd91bba373c7638e8908923f5c0c28faf25d224cc7959251146238ac72e93650b4240544ad81b11d663b4c8a38e4d0b1e3a4c843908d2016148432e85692b0a3baaaaace1b1d5611f4aaa8fa31f4a437c9058e1b08fa4ba47958e971462565c9b284bd0b423d044ad81b114b63b4c8a38e4d29ca3a4c8f0900b0e363a3c83b9213121656127eccfd91e463aac9718c19183a306c7d18fa521be375476d8925143e1dd48058d591a7235341dd957d1ade4154189915f0a82416490589e524263a5aabecbc725aa306460d8fa31f4a437cabe8835030a2aac816905910fa38ac9298fd12b923b1aabed20b1ab2306460e8c1b1d2e484c6ce905522be15044f290589a9b4d047954fd99ef216a47ec8925143e1dd4795900b1ab234e49a04fd99d763afc34d8f231d564b547508c41187e306460e8fa31f4a57047ec8dd91bba373c7638e8908923f5c0c2817f1f5e4ba48af89331e5649445188e2b1cba4d942d0901512b606c47598ed3228e39342c78e93210e423480585210ad235646a690549fb33aac7d18fa521be55549748f2b2b2e4d9425e85a11e82296ca7292e71e7d52767d18fa5293a386c4928a1f0eea402c7ec8d59178e306460e8d6f20aa0c4c38992e91f2e3cac3e290389fb32f1c75d8fa31f4a437cac892e91e56482c6ac8bc71832307474b92131b3a41543898f970f8a40e2a4ecebb1d7e1a6c7918bc725aa307c60d8ebb293a37549e092cd19064b44a1c81b1077212847ec9152a93b3de49928ec71bb21b44920880d1d2213ecae68e130b8e527481c54d3a996320447994d308fa3aec75f869b1e4623cc64092d51d423e8c7d2957d0b2640744018ba9002639848a48d451cc64aac70d8925143e402c6ac95992a8a3de4a68925b239556667e48c19183a3cac974831320aa368ca7854d3a16e535c73c880300263b1c7a68d451cc64aac70d94d3190242dc10c8e5717524b547508ebb2a96404474592cd1fae557c0bf900b22be403aa69cf7929a2534cacc805124b63a246e787991c5a36dc6d3951d077a4d92accd2d51d425664aa9915f1d12403c6e787992b3d536622494d9254d567e8058da91c59472e7448dcf2395496eaa988111f59472e4928d45231631743cc83c9215e38b48e58da724b53eb62248fd71f5a4942aa2c92511e632042c9901d043247ac72b8f891baa399c8088f73259a369c93a84a12a894aae96a8ea10d363e9486f847d1d763f0496692d1202a37546ee8dcf1bf62cdc7bc8e892422482c2248fd714fe) (ReplayFast.packedGroup 6 0x49bc850555b906a35545e8873122025696886899720714e666d38e2d0f323f5c74a52959b4e545c7eb8e94ab672ca40c295731f9233246928fa321ba54a4a9b8f071cee4bc47508c7f1eb623cc7fb8f952b0642dc8ee82191fae395ca1e8e94aae73f246648d251f464374ab995b32a3254a45948f0729de39dc97894cb1d42369c94a8f5b23ba4d1436887991d063a547318ba11a9a4e62ad9d519165255cc7e48cc91a4a3e8c86e8c5f2a523c1ca778e7725e2532c7508ddf1b4e3d6c94a91dd1b5e37643688e83101a398c5d093450f323a54947914f22a633fc8069399a7323e5288dcbcb059a2fea94acfc9199234947d190dd2a523c1c73b8ea11eb64bc46d38185106a558c7eb85251d2a545c7ca5573aa3220d47e48cc91a4a3e8c86e95371e0e53bc73b94cb1d4254bc7ad53998a4a53faabecdcf2af935366ea8f729e37386c3ba8f311b3a4eb269ececf1e9254645948e351a7a34b278ec2331a7a38c29e3cc6b1c5956060e59591804e4e7aacfcac302d250e2abec7991c595226292938a99172ea47268803231a426c64590929f63354c5e787312202235c8864fad9f2a4d649da8d2ea98f1fa476754d39ba648f2ae9cee329eb3184a7a90dd1f46574cac7877d08fa3aeca698d351d423afc34d8f23298e35f46ec8dd51b9e3b1c7bc8e8917da3f5c7d6944b145d3cbe7a289b127c6172c79754bb8c56275460894baab173d144d887c527c63cbe31589d5186630c423b8f2eab33360cacc54659c26171ca328f269f0b1b1c7c254419b4e51029f7cd95178e06146c494ad24aa48246128ea6ab3329fc7d0558598e641ea992c6d11cda398c5d08e91161a13ec2019193101a398467d8cd119963c34ae6871b14b204c44928b490eea45449928cfb19f214bc81f924ca64b46543cc92731f1e237c8cd54c7a9a653d486e8fa30efa11f475d8ebf0d363c8c69a8ea12ba6563ca639325190256140c295991e4634d47e693ef2b8156667bc959911e632047eb93231d1237fc3cc90b710062ea40098f4d232a35147168dc51b8636dca8e90a30ba633bc8a68cf323995666a6b8ec6ab0b3e8c34d88f319023c8c7558cfb19f233346658c991926563cac28fa31f4a33e467d8f4511e63c247688c811e4634d45f68cd1199a332c3be847d2a963f3485b95c111be3b1c4018ba904323f5c72d8e611cae46dc7e886ab1c5656643318ff1182a33cc7938ea7104e562aac2cf792b0a42dc10c8e5323d6163c8e58edb071a433484283771de956164798c811a6a56146ca8fa31f4a33e467d8f451e123b446408bbb17722fb46688ccb1b123ec46c48bed1f460e3476d88e524b23d8cacc4fb1a03a2ea47308f0d0cc6382460a8cf31d4e157c6909255145e512c7d85585a9ae3b1a992d4d329ea43747d18c9319321df423e8ebb1d7e1a6ca738f231d5634d46688ccb2ba6563ca6394cb178e4c94a7a90dd1f461df423e8ebb29a6324c64c8ebf0d36539ca658bc71e463aac5f68cd1199a332cae994c72b0a1b44736880d0806398c77f8e611cb62e844ad9489106a3e3c29788df2afa20d45e3877d08fa384ca5f8bfb205a4d5c76c89151a663c9c6aa8fcf220231cc1fd959eaafb3c347f88e091e4e4404a618d592afa39e2a44d0dd1f461b447368eff12b6398c5d08e9109f6100c72d880d1cc22f1c7918eab19a233343be847d1d7652247c7852f11be56445e38bbb17722fb46688ccb21ba3e8c3be847d1d76484c76d950920163564a8d91631cf238245188f0cab232d5cac88ff11e4e2454a61902d1cf20eecae689251db552263688e6d1d2213ec4068bc717da52249ab95811f463e9467c8cfb1e8a3c2476886d11cda3bfc4ad880d1c9a2f1c5dd8bb917da333c665877d08fa1ed45ab951b201636a49e48edb278e38243ff909b1bea3a9a9e3d1631aaa45a4a178e63174234d47508e8b1a8556061e29038ab0b534c69a8cfb19f253d486e8fa32ba61df423e8ebb1d7e1a6ca738f2329963b1cac28f45030a3f5cae05585a9a653d43be847d1d763afc34d95d3298e56140c28fd72b815616ac290dd1f462fb47848bc71e463aac5dd8bb90efa11f4768958121ba3e8c7d28bc719a2333c665877d08fa3834ae08d831fae53e4517817f297e4f1c1dd8edb124a3c7478d8d592b7e3a9a9e3cbc71aba2eec5dc8bed1f4a2fec81691811206305c6aa88591f66458c76d8c2d124a3c6c7535581a6ae5554ac895c11fae05fca8d900b2b022f1c6688ccd1996355442c91631db638241318f0d278e4362ac0ce8522d14c967bc95c9264a56047638d4d0da24e647365581a9962f1c7918d351d422fb43be847d264a3b1c3688e6d101a3a4477f84fb12b652249ab9581105e2d5c8d3951b29fe402c7448da90f3238b2ac0c3c52071472e152832f26a155168d593fd236156663be847d1c261f042c98f2726ae209c26b89d4ab9314942529350aafb3d2c8054d4d906a2f1cab190391db2384c6998f0d1aaa3824880521391a621648b4542f9b520554478942f211206b4908820d0a3a40c2a17cdfb166e40c428e9210a79336a46fe82631e0552267d18fa519f233ec7a28f091da239845e38bbb17722fb46688ccb0efa11f4a448f0d2b9a382438d831f1c362494753900b1db6368c6ac91631a9e440c5ab87132ac63cc41b89180ab2332646498fa30efa))))) (q (q (q (ReplayFast.packedGroup 6 0x456c7718a50ac073e8c7d290df1cea3a9c6698f3ea40348041c45543983230745e78ebb2a86402c0078d591a9e1c4c8098e1b267958066e78799273157fe61a885cabe72f3c8fc9105167e217461c91b0abeb2f3ca5e8f27029a369c60c8c1d190652fcafa950b2016287c18f8ac320ee426427d550b979e35648828d4f0e26542c86a55fd882e460aafacfa31f4a003c20b900b1d4e37d4a1555fba1ba3e8c3be847d1d763afc34d8e791e464b54a7a958f16ae57e476394511d7639e486e900b2a87287c99e55f996ae456c41791a51b4e1a6c96a8ea1183e30645e78fd728a23a248058dcf0f32287c844895b1da657e47bc8d8924aa46c47118c39082e21742d58e132a8557e66d39516abdf354c86e877d08fa3aec75f869b1e464ba496a8c41187e307c60c8bed29ea2f3caf795f90efa11f4a7a8fa31d763afcac78fa521be57ecafa95fd1f463e945278f2b1aa62f3caf9916323f2440c0bf8b3f2ada3b8c42e55fd8d4e3de2afacbcf037a40e2afdcec72bf61a9c5278f792bea3caaafdd4f5179e06f481c55f99cf20b3430291f9167e3b8c96e55f7a9fe55e2afad5f51dda3a5c90555f59ba616d4af0800b1fa157ce7d18fa51c12003c20b900b1d4e36ac23881151bea424c2ac8147213233f465e85b51d9957c67eb9578abdf354c5e787b516ae458c20b9182a043408438b8147298d57b61e886331e7557ae51895e9924a42127e3c9252109579e6ec95e112b63d2aa86c7991baa43748058da91d7639e450f908903620ee472691e5212236e4745951c9e3b317c78e950d1e0e3f74a658fc929ea56cc7ca94c91a4a3d7c8ee8dd90da2490477f895b2bb24d5caf38605179e20bc5ab91a722c635b47198fc6abcf34f47ad8e771d41579627d90751e32578e01590f2abc33bfc7ba923d00564782aefce75230557767c791cd80162e8477f8f75247a00ac8e655db8f6a20bc8d390031e7539d63028bcf1872525aa15cc831b4e2b0ca158e74abb3576469e8f5b1cee3a82aeccb5728a23d2c7f35451979e003c6ac91629ebf3d947ad8e771d414e668578a5b1c5952f609f94bcab674bc46ea8da71bbe56cc9788da7299234945e79399267e4d5c3028f5f22363d6c73b8ea0a7334bc46d394c91fb6545c74a55b3a3ba36bc36892b5248220347318eff251e2e84878900d19fe43da7afcdd51fd62eec5dc882f16ae4694a8d91631fae3f9c6b68e9524aa1e64a1e875b17423514845921304c653c299fd2f11baa369ca648bcf17762ee470695171d2a360c53f8fd7145e46948b89181105e23c45fc8bfb20d2384c09f8d65267e4414704800f1fce352c7a58f5f20ed4a566f3909a9fb72eec5dc8fd7145e46948c0882f2ac5573e6ca8bcf1aba30d44728fb30b1a495aa76c80d2b9e53b262bc9252b2d34f629295629c6727b486bc525249d3d966c489ed0a4a493c7b295629e3b3c1ca77550d9e0e54347ae94cb1e3a3b8ca7a4f1d9e3a3a847838e769e3b3f7478394c91aa653d45e78fc91eb6537ca9786291efa01ac7ca91ef2aca3a547f492b523b934be3028d4ea9db398c87d54c7a126426c35b8ee49f5b3c1c73b55d5a07242941f8887d22423ebc9294fe99b960b0c1e48d25179e354ca978b5722c6003c7f38dab0c0a4d5c20b8e0900d647bc8ad882f235646943da917b22f245dc0aa86291fd62edc6c792531efe489c86182d91c363fa492e8dfb1806242caea8bcf14ca41147b38c35023a138415455d5a9e204546a190810ff53d7678394eeaae747e489055d39da63e4a7e4cfc9199234947d190dd2ba655cc6468f071cee3a8490c94df1c7a3d74a8c95d529963eb4a7a8bd12a323b3c2d089b1298e01b467b84bd1aaa3f246648d251f4643749c4935729da3f049e0895b14b63e547c4919921722c047098f3d1a5e30ec78e93ba9f5b3f246648d251f464374a7a8e7d2a322f4460b8f071cee3a845f58fad2a32363ca568c3b1a5d3eb671d95cb1f593d767e48cc91a4a3e8c86e8e3d191a3c1c73b8ea129be53d4a8c8f5d21ae532cad48f950b42546418988b70a162ca43c484bd191a39dc75094df1aaa2ee47e48cc91a4a3e8c86e8e331b1234f2719ce3b1bb24d243689449268a39a474a93291c3636a4731844929fe36047058fe7002649445f9800f1e6242e46b38da31c66384c71a92b718ae314c62a8fdb10fa41148fd85811db93d76a8c8b291f9233246928fa321ba3c1c73b8ea129ea2fac73e95b51c76572c7ca8d8b26b2400c7ae55739f9233246928fa321ba55cc94a95192a5256cc0c2878916523c1c73b92f11d4231fc7ad88f329ae42dc8ee80130432351472b8d4d1f2a27b46c49251249e3b3c5fc93991bba373c74a8a7f2b32349c2a58d1ca52b55cc7e48cc91a4a3e8c86e9519030a1e2459495292b663c1c73b92f11d4231fc7ad88f329ae42dc8ee80131a8a4a547ca89ed1b1249449278bf9273237746e78e95298e29fcacc8d270a96314ca2855d78b4201b425e8dd929ae1b447348cb108063aa48cc8d170d6553b66aa8e1b1a961dd444f800f29d95756a7a955b21ae39f2ad4c5a129ea37548088ba11a8a38b46d493031fcd50ce9ab8b49090e490a86bcd5529ea2f447d190dd260644049c48fe726ae569425294a71f29569641a8bd12b4956d66468f071cee3a84a6f8bd1182e363c61a94aca2fb) (q (ReplayFast.packedGroup 6 0x36ac80593152a1558de76386d12c5558c663f92d51d423c8c86e95832c623b1ab1ac6051aa62f3caef9102ac674b748dd8816ac6323cc63f943b1d123f5c0bf9451201636ac04c9386ac5f30ec8d655cf986a1b34ae78359023958b63b7945eac574804b14d01d2bc7004c7298e631d1a074caf152019c2630d4472946d24024f72b13cd8b1b2a565447293dc9a5f354c5e78d2eac433c240e98f3eab2b0e248fe8fd72b29588e6a988f321ba3e8c23e8ebb1b1e56bcaae8e791d120f24b1290c3244e417c6fd92112c46242cb1056259aa62f3c26986db2bfa353ab11ce1b16de484450492ecac3b354c5e7877d2c3a384c7d1847d090e3c9c61a8827293e430c9138dfb2422242c8ca5621a3462182b0fce1b0b6e41744ce9210ac3b4d5c3028acd1a9e1b6c82f561b8abe3482ad7cacd2b5d58666c59252ac2f371c94654a1a6823caa94acf1d252a5282b0ad2a5013d584e86f8e751d4e334c79f5611986a1b34315855f2305583e1e886331dd9583661a86cd02394a5678392f11fba532469294f518fe23cc85b94d72bce4772a3bcc7f29ad50be7958ed11e123c4c61a8edf13ea209c6968f6302394d4e6d395fb119e4d4aaf3cda710062ea4009928d1a8a55f474a8fd702fe51447f38099233957766e995dcac17034419490309d9b23cc80e560998fe560aa50d53729423c1ca7a8f1d2c124bc463f8ecd28ba4bc2766d58323b958267ca89d326b239dc750550d91e642e2ab7c1c11b9a4902a2ecc7f1aa62f3ca1d8e951fae05fc8b1841722d9528678e8f0725e2354ca7a8bcf294231fcac1945d23b952867ca958d02f20e246a78417230556367fb8e811eb556566a98d5d17760e242c691fd2af65652a2ed45d18fe354caae943b1d2951767ad8e771d4150ee479943b28793c7678e945d21ba3e8c3be847d1d763afc34d94e72996550c6aa94f517a25634166860522c647e45ab8b3f0b02530c81c8f6717e630d42d5558d97be43747d18d2517b61df423e8ebb1d7e1a6c7918eab19a2333c6668ccb2b1e3d6c6aa94f517a22fa473c958d2b9221647bc8edb1baa06f449294a116ae52f48168f271bee05345b190c71df64212ac6c77d08fa3aec73c8bdf21ba3e8c6928cd1199e33346658ebf0d363c8c7508d5529ea2f44ac6877d08fa3aec73c90dd1f46563c5ef8d250d362f44ab7877d08fa2f7c86e8fa31a4a333c6658bd1037a40e44178b57234a51447eb950d1d1155be7bc8d892aa63a243cc83c92bb640e48528e132add563676386d11bb239b4af084031402396cac68b57297a40e48528f271c2637dcafa545daa523c72a50d4512b1a402ca508558abeb0534863558da8a2458c8058e09143e3ac2aedcd5517a22f7c5ab95db0de64592aa1cfa30efa11f475d8ebf0d36539ca658f231d563554a7a8bd117d22f7c98587312a8653d45ed8fa30efa11f475d8ebf0d36539ca658f231d562fa4985873117be34947ad95ef1d8e1b446688ccf199a332cac78ea11aaa2edc5e8958d0da21df423e8ebb1d7e1a6c7918eab261653d46e99561205e5784745852f11be100c5008d851cb657d45ab806b28a2458c8f7900b1c12517482f55f5a97a580c793558d9ef2362cac69039214a384c537956f1bf64e12aa1d35727eb18149fa9605a3f201aab01c14d1f9d57ee4929014aac3374c95c8e632819521e6aa8bd1290e40e45ab916311ae4592a99cdcf2a6557be6aa8d5d17a2305c3988d8f2bde363c5db882f2ac246947eb55efa14a21f448192532bab5754b03d16302fd521e6aa8bd1044a2e6ca434f1d9e3a43747d1877d08fa3aec75f869b29ce532cb03877d08fa3aec9668be321ba3afc34d8f231d563b64af78e7d1b4e4b9c96a8ea125d253d45e795fb059a1814b018ec72c0a25345ab902d1dc64b74537887d268a2cfc6fd879923f23a246b28d6d20d157ee5f190dd1f461df423e8ebb1d7e1a6c7918eab1db24b34af78e7d25aa563ca7a8e792bf6550c23e8ebb1cf2369c86e92d51d424ba46208c3f183e306434d8bcf297a3c9c0a695f5029a369c96a8ea1179e11f46ea9517058e3a246c18a7f1fae28bc0bf917128a2402c7a5895b0772395c7c78e05086641bc6fd90691aca57f48b155f59ef257d4b048da721ba3e8c7d290df1c12105c98a8ea7143e37d49058e971dda026467890931402051c769922523d63b3483b87d716c6410ab04d5ff08d246947eb93431d1237fcb005543aa863b1ab03cf1d21ba3e8c3be847d1d763afc34d94f51a4a324c6998f231d563b64b0390dd1f461df423e8ebb1d7e1a6ca7394cb29ea2f3cb0490dd1f461df423e8ebb1d7e1a6ca7394cb1a4a3c8c7558d351d42333c6658c9329ea563c3da882f16ae01ac8d394512016582c5ab9451105e46943da869b1eca3f5c7bc8e892bbe5432b05cec72c163e8c692877d08fa3aec75f869b29ce45c469a8ea1299653d45e795e726ae18148fc8d651ada50bc4698bfd17f23b6c9e48dff038251daa17cdd91b523e8c69a8ea1199e332c3be8ee30da239b49e4880d08063bfc76d91431c9a3d344ad942f1d123a2c3cc9001236236e46119294ac173de4ae489ed2896495ab04c1bd17f5581e86e8fa31a4a324c699869b1e463aac76c930b21ba3e8c34d94e72996354c5e7952f0f6a2d5c8b1841723055626ac4900aac0b181460f8c19179e) (ReplayFast.packedGroup 6 0x4a567d190dd1eba3c1cb1d929529962ca4ac695291e0e53d4978960928ba4772ac6d58d1f293c7647990b70026086473186d12aee3a3294acfa321ba3c1c41a952f1eb639dc750544b97be4594887858d28964962b1dd63b252a1df423e8ebb1d7e53d478e8edb2a513bae3028bcf1cea3baa76dcbdf21ba3e8c6928cf91e8a33346658bdb1eb63a8473b869b1e462f3c3be847d1db658fc9ab960f0c0a3b8c7918d55179e3754ae095cf1d8e1b4473493c91cc6402c0098ba1113e54348068e1304fe38ac96d8f26ac1f3de4b0786051dc62f7c7f58f09179e384c13f8f272c263b1c6ec8e691dfe256ca84900b113e401c96d944b0751583ea868e530b1e421470d82632016227ca714edb97be43747d18d251fd6437c9058e9719f21a6c7918eab17b63d6c7508e771aaa2fa45e78edb1616583c86e8fa31a4a3b6c4798ee319f233446668f230efa11f46ea95c12c6e37544798ee31e8a43745e78ebb2b9e39e4b20950d1006004c10c8e5b1a8a395c7a5900d1f1e4c5471588df1fe23c9c32192daac6f3b1ca6b8e69256632f440684031d22398c77f88df1cb6103c58680131742256ca86900d1c5658dc7e7560f9ef2472cb0791650b1a5182ae7cbcf0c0a58c2b1dd2950efa11f475d8ebf0d362fa45ed8f5b1e3a58eca948f231d564c2c3be847d1d7653d45ef8feb1a4a3afc34d8f2321be482c74b8cf91e8a3334665958f1aaa2f6c60b8bcf1aba2eecae7809d27bd573e76d95cf0efa11f479190dd1d4258f47718bcf1d7658d473c80f52a1a08647298e570b1e50f486c8e8908e24c54b18563d9d8e1b4495c8e632c79573e7bc8ac72b9e590c76383890da234bc73c80f52c4257c2b1dd2951f464374a9455f1aa1a391474653dfa9ea2f7c6aa8c17179e3574585911327be443a8f6cfaf23de47b45db8d8f2be159166de914ca5671b446e992b2ac87362c60b900327ba53fc77686f3189244549518d7aab9f362c5e78d5d176e5894aca9553244e430c801945717aa3bb40a286931876304a9efd203186a1b34a4193df0239587e3ba8e8f202a43cc63986df20e94a5678e929521ba3e8c3be847d1d763afcb0f8fa521be53d4ae78c3f18824b349058e971dda369c63f92d51d421a6c79190dd179e11f477188f329ae42dc9c38ec7002602646a2900b262a55f46ac96311d11573eb0f929521ba3e8c3be847d1d763afc34d94f51e3a34946498d331e463aac76c95cf1f46349434d8f231a6a33e46668ccb0efa11f4b218fa31a4a3e947918cf91e8a3c2469a8ccd19961df423e8dd52b82591449280f52c7559169ab96450c0a23c46ea8e071dc638847d18fa521be482c74b8f451e1237f45e78df91c2609fc79380d1104e30d4b118ec70da239a49e48e631dfe402c5d0895b201a38ac36292db2a8a047480a84f10ada1ccc6fd8eed12a221448185645aa1a004c7318e692c463b1ab21d63f26ae590c7d18fa51e8a3c24709827f1e4e584c7638dd91cd23bfc4ad9509201635644138605179e55148825643aa1a086472991eb0b1e4214a3383771de9573e94a90dd1f4634946498d330efa11f475d8ebf0d363c8c7558ed91f4a437c9058e9719f2563ca7a8edb2b9e4a5486e8fa31a4a1df423e8ebb1d7e1a6c7918d351e3a587cb218f1d252a43747d18d251db61df423e8ebb1d7e1a6cb0f94f51baa43747d18d2519f23344666877d2b8259144798ee31baa43747a28bcf08fa5904a8688030026086472d8d451cae3d2c8068f8f20164c5471588df0aea3fc4793864325b559169ab8fd71cea460c51756439d8e375486e8fa31a4a3b6c3be847d29ea3b8c47994d71cd232f440684031d22398c77f8e5b081e2c340098ba112b654348068f8f1c56237cb1b8fceab9f3de48e5960f27460e2490189ed2b9d584e7689612ac7f2494b1f56239da2584ab0ecda926893f3e8a18cf919a23334814903f1f9e31cc0639345202a4b3c6e38da90f0e589e6f49220ac6f384c86e8bcf1e96121c80593151e4e15d496dcc35104e12ac975811cac63581c7eb56419e123b447d18fa521be384c2438f27186a209c95695990abe3a9c6698f3ea55b28bc8db94830d560472b0fd29521ba3e8c3be847d1d763afc34d958f29ea3c74b0f929521ba3e8c3be847d1d763e9486f8f1d29ea307460c8c3f18824ab496692cb24163a5c776964121ba3e8cac7877d08fa3aec75f869b29ea58c47bc92db0efa11f475d8ebf21ba3e8cac794f50d3658c47bc81a118fe1df423e8ebb1d7e1a6c79192d529ea2f3c77188f32c6e0684b1352db9cf234bc56684c306824b6ab20d4a1065658e2b0fcd251926332c6668d331e463aac76c930b1aa6587c3be847d1d7653d486e8fa31a4a34d475f869b1e46333466596410efa11f475d94f51d7e1a6c08c877d21ba3e8c6928d351e463a846678ccd11e6587408c9622ac3b3b1c36892b525723a242018e631b0a004cb0e950cac833b6cb208d531b1e58d4b128e791efe03d470d963aac833b1c6e9963d1cc639a2b0fcf791b16274c7fb8389126634bc8f78e792c3e53d47d18fa521be349467c8ff70712480c4e989ed24163a5cb0795ceac3f3b6cb0f963f81ea4214a0d950cac7b354c5e7877d08fa004ca868e1301ea09fc9ab8f270c0a209caa29104ac775434a0d90d8aa17003ca85563991e63b8c63f90dd270e))) (q (ReplayFast.packedGroup 6 0x3a243cc95c117fa0c4c5948d89065e4944a508f2b1e3623cc52d94e524113c6e80a87751e364eb427881cb273d57066e795c11ef1579e6ba8c1717e6579c1898d5908fa3aec75f869b1e463aac96688f31c1a3e946c491cb29423cac78d90ab11e61e6480a8a5b29ca4822855ce8914fe1124855901514b6539490455e79ef23754a7a800f062635646928ccb199a58fc67c8ccf1c1a563c78390dd0efa11f475d8ebf0d361e240c295c11c06360c53f95991c46579c6ae8bcf1a4a33e43be847d1c0a05141a28f8f223a38d40058c3b1f1238c4b20950cabcf42acaf38e1b16923cc49088d671f8a022483455e791e640541dc8a5b1cae479c8f491eb1d92539480692ed1ede3ca4af3540fa01636a450f940f1b5257c2a07cf791b12472ca50940f12b606c47c48e4d2a1a3ac47098ab71fda30d4799540faafa3d2c80a8e891bba37ec59b8a7f08924eb46938897242140c673c860520624b346928ccb199a34d47508f231d8e4e246ad8d6d1aaa35647eb92531cea35d48058e891bfe1e64abe895b03620ee452d8eb31f12393472b91eb0b1e503c67c8ccf199658f4806950d2a9e40fc25381691d6158f67bc963d13da0cbc92894f11c560e34a33540f91e6503ca8b950d232a3de47098e0b262e0cbc8248e2b29e2386c84750318c0a43747d2869b179e142c0c2877d08fa3aec6498c7f1b4e349460c8c1f25aa3c8c7508ec7271235b46ac8fd720163a24abe81b12abe4a3496e885d022a130ca8350ab862637f43c48dfb166e41a469392111ace225c8558a6b1e61588e7598860ac8359047ec5621a52a1df423e8ebb259a349469a8ea11d7e590ca7a8ee32b1e3c1ca07963aabe337547a581b10772393472b91eb22fa40fc806563d9b1227b4927553ba172004c6a28ee12a75579e81f8ded212d503e34d8b29030a4c647eb8da91d12545ca078f78a7bf1a6c0c28c9318fe369c69290b725aa004c7918ea11a8a3b1cabe8fd71d1135d66998ead1db1521eab1948726a14b6e2ac8eb3211142ce3be847d1d763afc34d929529ce532cac78f0729ea2f3cb1d850b106a3b8c85994f51dc61df423e8ebb1d7e1a6c94a94e72996590cac78f072c764b6c6ec86d11cda3bfc4ad8f4b26314b6e77190dd179e061441a877d08fa3aec96d8bcf030a20d43be847d1926369c69292d51e463a847638fd7297a3a246ba8f26a5b74b346928d351d423c8c7638fd7297a4c647448f271b5235d2859ce79059a181488d92dd220234946aa8c931a663c8c7558ed8a4fb49f4859802b19be288cac295fa9aeb373c3cc83c92731548e7448ea0ac874a54ac7877d08fa3aec7d2963b2a86590c3be847d1d764a54ac78f0729ea58ec6498ebf0d363c8c755930b279e39e469a8ea119f2333c6659543179e2ca477195231d8e35d49ef92da9aeb1df423e8ebb1d7e1a6c7918d352c7653d45e792952b1e3c1caa18c931996333c7508eab26164f3c73c8ee32a463b1c6a98cf9165235d494a877d08fa3aec75f869b1e4634d4b1d94f5179e563c78395431926332c6678ea11d564c2c9e78e791dc6548c76386d111e640bc6e9880d08063934af34d759ef2362c7fb92a720063b647448e351a6655bc6ba93a71cc638c4009963d1fb1590e6928c1d17c6306496a92cd25963c763be847d1d763c1ca7a93cf1cf231fc75f869b1e462f3c0c28fc91dc643c47bc96391e3a362c6ca8185262e4c646b194ad10220454a834f1d9e3a3b1a878cea11e46560ca1d8ec71fae3a229efcdaf18be33048178dd3256a20342018e911cc63bfc9478e4d230a13ec0038b0d00262e84a868fd101ea40fc4f493df228648c4878893d1bda378c7b7835f20f558f607a950ca7bf584c3368def1ed63ac484b8ab70a9e3dbab1bcc352775584e72686d111e64654a7291511bea00ac55b92211d6232f4473901ca2fb19b46f79090abcf464c7a68d53050a11f488093191c123ac4af38e1b0d6e19b46c28f9f1d123a2c6fd94e522f9548e4798d530d363c8c7558b29030a0a1423e8d8f1fae524488093191d1237fc70495e725b623cc745943d2876002c3fd8cb11c9a3ac470d95231bf6427a96dcf79158e3fdc9a855e7a186417c9138dfb1c364844758890b1c9a4382aa1d58f1e0e43743be847d1d763afc34d94e7106a532caa195e72b1e3c1c86e877d08fa3aec75f8fa529ea2f3c41a8fc9192634945f192d52596354c9e793951cf2402ca5e91011e4e105c34d8b29106a4b6c0a68d53220238246d58ea11e46377c62f82850d6256cc7638daf0da240bc6e9880d08063a4477f9185215e13ec6fd92b51d124a3c7b58d8521e21adc84f90c31bea41dc0628b631fd94b6e7bc86a727ee515aaf3cd331e463aac985952f1db156ce6a991011c12061441a8d8f1fae52446b192551d1221f45278e23287a40b4a78800b1c2611c4ae952959f464374a7a8f072a524bc494a95372b6631fc7ee88f329ae42dcaf391dca79345a43305601979e4404b07c41729e14f2e4f693caab673e8c86e95291eba532c78392f1252a54dca6494f52c7620d47e495b31f2a583c9ab911b1eb639dc750560f9652061441a8da72c1e2f3c9918fd7297a37fc74a96011e79583e8ee93450f323a54a7f85251d023d6a76dc2cd207158266b6924eab1b42bc2018e6ca84b04fca1255b39f4643747ee8c5f2b65) (q (ReplayFast.packedGroup 6 0x1b447008b290a8a53247f592a71cfa4d24a2493291d2a24941af8d8129b23ae2953c6d1165215146c58ac7221a4f649538e1d1fce3a5422d956f101a100c73191950026584aa17c0f52bf6351ca864f339c2630d479994f0a9bb352ca7a8ee3252a3c1c9488e771d4248646aa85452b1e3e8ca648feb191a32647e48f0f29ba151478394c91fd6563c5f594f5285e3554a6481b7212a39f42d08dd520223d849e0800b17420fd47c48d451ff6463ca868e2d13de36dca8e8e952b9e50caa17cf951b12510c73e85a1221e57b49ab942f2a1a200c00994e51a8a57ec9048f2aa9bb38ec36892b31f2a53746aa8fa329922f3c5db8beb1b162b1c8878e830da21514a648feb285e543440180131ca6398c2c78e691d1a55bc6df8dc103a63a5475c92a70b1a51548b28fe71c3a322c2388539210a32948ca4e83abee3bc2a6ece7d0b4253749a2934928924ca47418cbd1b8e36a474a8e1b1c1620342018e911cc63f9c6c084492286004c007889f221e5434709942f1de237a4a9c86c50e964a049ae5539a292406487d92931c5649441c4858d23fe54e4b109036abef34bc34986db071257da959c1b7256557b66aa8bcf0c0a577c881542f81ea121ca178f3ca21f35545e782a51616444488791a72bda4962a21cd891aaa305c5e78ac72b2a47b4a21924f222a030c37994911e7628ba84ac1b71dc635542a2958f29922f3c646909529922fac6aa8fa3179e581c61a8e13182e3fac5e78d5d01ea121c79e88271e06027c89096370a4e090c2af949129e2520c51756079de21814b039492a12b54344018ba90432463472691491cae50f47c78d231d2a36fc6e095cf2c624d5c704800f1fce322c681923708e24ce47729094a4e73b447954f039aaa2f3c8f691f9013a583a948d2951e0e3234a6f8e771d4140166fc80f5124a4012851ce81243150166a991009a974a54a668f072b1e5324a7a8bcf1a96305c6aa8e772bde16847e78f95094a576ca5e8edb1e7a4d5c9a195d51c75352e94a8f07191a537c73b8ea0abab1b44ac65343979e4294481887d1aba3624aea9342abb735545e78b572bb651448b18d7d1b123f9c3028e3b1b52352c368940524813f3e2d08e771aaa563ca7a8dd51ea640440db8e3b174235147fd95cb02fe3f5c74a951d1b6e545aae5cbcf28a2458c7f386051b52352c84555ef9e0e39dc75092191aaa305ca7a8bcf1aba32348c88e7d2bde38ecae58f951b16576c8528a6f1206515c1c4858d1826353c08f9164a7eb2f3c9fa5191a432537c3988e7c997330ec62684aaac43388c9104edb979e3b6ab09d14718e6242c7729612ac7f30e488e5031965e3e82859c6311e61590e0a682c70b8e431aa15d55f036250ac6e08f4aac7737eca7256298b2658a294ac77d08fa3aec75f869b252a317cac78f0721ba58ec07d8b292c8642cc8188daf1bb258fc6658ccd19f234d4750962111e61b4473494d7101a100c7488e631dfe3b9c6588cbd1972450c7548f4d230e46448c9858f0026256ca868fcf2a1203d413f900b262a37a473c8f2721463a2494792911bb223cc3688e69101a3b9ca6b8cbd08063d348c98eff12b6428c73180132a1a384c5d08dfd2566403446f86c50f4a3c0c80a8dc7166e31cc9089273038a0a5c81b8e232442503a948cf79249211246c086b324a249147158cd319da423c8ca837725213f3e8599031252a1df423e8ebb1d7e1a6cb218dd92b1e58847348eff12b6100c8c98f4d101a450ca6b8cbd1dce1b44479963f1e463aac69a8ea1192658ec5948fcf1ef2579c7ec91cb29fe3a24abe90a31b5237a27ecd4f50efa11f475d92952b1e3c1cb1d9643216640c475f869b2c7e58847e78f792bce39e43028bcf1bb239a477f895b1cc6004c20191931e9a535c65e8ee7101a1b4469a8ea119f243742858b291fb25604a868e13228623cc70b94b51bd238c471a90a31d1236044ba8d2cab03402c6d4957d20e63a240b484491b024eb4ac09250a5230f5494850a38f3255f480a90e31b8e36dc851934d19de48848a855e78efa11f46ec8e691dfe256cac78f071e964c627e7cdd91cd2398c009950d1dfe256c5d08e91161a103c2018e5b29ae32f440688f319f24acc80688df1f9e37647348e631742403495a8eff12b63a44586800709f6100c8c9880d22863d2c81f89e90eea40548398b3718e6371c83d90971bc6334c794540fa3363dbab10cee329e958fe6ec877d08fa3aec69292cd18fe3f32ac8d3ad1b1a49648019590a7bf2ddc53a9150a063590c94a877d08fa3aec75f869b2166563c78390dd1f4a53d45e7963b01f62ca40c28fc92062590c94a877d08fa3aec75f869b2166563c78390dd1f4a53d4b1d87891f921ac447993df259a34946658ccd199e33e469a963f1d423c8c7558ec72c42503cb1092950efa11f475d92cd1a4a34d475090b31d7e1a6cb218ccb199a58fc67c958f1e0e4374a7a963b1f92003caf38d59001e349469a8ea119963334b1f8cf911e63b8cac78fa50d362fe45fe95c11ab2003c6928e0d179e0c4c3c4877d1b0629fc8348d271ace54ec70d8b491e6248442ba84f11506225c71a8efcaa770614acc8e231a4a332c666963f2a76389c6928cf9199e22dc285877d08fa384c24394b51e4e59047188e35150652349088e0b166e41f4b119014ac831df423e9640ab83) (ReplayFast.packedGroup 6 0x39b2697cbbb1772354c69793f50c524422994cfa321ba4a5478394f526523eb4a9b91cd1f464374a948f0725e24ca47d695371b4e5324a7a8f5f1f2a4cfca8b8fdb1d2947368ee8dd9239a57847ca895b2bb13eb67838fad23ba3fa494a94f5179e3df47ca85bf2bb93fa67ad8e771d413eb66a992952a523c1c97894c929ea2f3c67d8fc91f5a3a847ad86291efa55747ca8fe91d294ca677194f4a39b37648e68d4c9f3b40547529084a593371c71654559c1605348138f26a9cf2f3c8dd881725ad352e9598ec6a52b53d477192950efa11f475d8ebf0d36352c86e8fa329ce5154a658c991a4a3c8c75592d517be563c7d28bcf17d63f2496494f51dc64a543be847d1d76352c86e8fa31932349460f8c19179e354c7ce877d08fa3aeca7a8d4b252a3afc34d90dd1f46539c64c8d251e464b54a2a94cb1aa63b8c6208e352b1e3f249948ec70da255dc3be847d1d763afc94a8d4b21ba3e8cac7869b29ce5154a658c991a4a4b5479194f51f924ca476392b31ef2362c6a98ee3179e0684ada877d08fa3aec75f92951a9643747d1958f0d36539ca2a94cb1932349496a8f2329ea3f249948ec725663de40d08d8b1b2a1b446a98ee3097a30fc7d28bcf1aba2eec5db8beb1c12003c20b93152c560a14594922720be430ca6c8bd5014628f441f9229253a448ab15c1a125d258ac75355b5a37647e46a7881712661b6c96e93dd03ae417aabbcfed01ea543400982191cc655dc7464f9d9cf218148dd881710ba30e489452c9a9c2168496485a11dc612f434d8f2325aa306460e90dd1f463e9486f8ebb2b863de47ce8ec72a1656d48058bc3143e3f044ad8a5b1f125394a868e1325ba142c9738f3eab6b168477184bd25aa3a8460f8c1921ba3e8c7d28d892be64c5450f8fc1299e256c52d8cb11f12474c8ef94e52a1a03d424395b5248a496c74483bd07921aca964ce790c0a4b246ad8d59268a402c76395151ef2584c96e8e1309865434a83801304c635147e052c98c0a2f3c8dd88171f7554560db8f371baa54527cec5a1097a1b446ec8f9d2892100c96488e7232958ae0158df52c563a3465e8db49fdb30fc86e8fa31f4a2f3c358927329424b9c7189101263237cc70484171fda00ac6788db51d194ca623e8d531dc6307c60c90dd1f463e945f58d8f2c4a4ca46ca95f32b2a382498a96192b6a03d4238950d10062ea4009918d1c9a3b8483b890b1dca3ac44e7935ca65358946c7847d0d364b546a984bd1d422f7c86e8fa31f4a2fac7bc81b7265258946c78d531dc612f486e8c971d2e031484f8dfb2c66384c321950d1e4e200c0a6918b1cb642bc4ee9235219158ce6a98bcf1d7658cc86e8fa31f4a2f3c20b95ff0a1630d4a3655ffa1be4b9c9748ea719a63cfa74bcd8f1aa63b8c6208c3f183e30647d18fa521be2f3c5f591ed1ac6417c59f92e90252028c905900b2b0e3a5caff8dd71bde3bb470484171cbe3a9c3fd8cf10fae4882994d60f01ea543440182192672395c908943d244e3a243ce95b31fad58666c78d53176e068492d92272186493c5ea80c32c3228f2ad9d1fd02b951ce5e787b516ae57f48b15455a52a352c7e49454a7df37c4910553994ca571e2d49038ab8740445d08d451baa16845e794a7278238b48058e1b1ab6003cae1560f979e49cc973960f220151563be847d1d763afc34d8c9921ba3e8c6928f231d562f7c96a958f17d653d4a2a94f50efa11f475d8ebf0d36326486e8fa31a4a3c8c96a95c71dc63aeca9c8ee31e463aac5ef8c19183a43745e78beb27de06dc77184bd25aa3a846208c3f21ba3e8c7d290df17d6325ca398d531dc643747d18fa5179e2fac8809319082e56caa39d2e924163a5c77692911e5616d4925800b23b2402491a956d1e4e05340ad9472a7df53849e094a729b954e673c82cd0c0a39d496e91830751571eae38ec6a8ab3de4a2a8ee317be2fac75d95a929c250cc2d090dd183a3064a85900b1b12365477184bd1f463e945e78ebb1d722f0c9f995072bf6256c52d94e52a720614a5693ef24aa30546fa8ab7265154e686f92e71e7d51567639455179e2edc6a986a72ba206f481c5455a9c23a0e25e85a10da239b420191951c163b8c60f8c1b21ba2f3c75d90271e4e053473c82cd0c0a4b7459f91f91ab64d12813c13f122a52f481395cfa2f61ed2ae8cd8b00d647bc91395d1218550ce73c82cd0c0a4b74b09d5df07514ca67119224a7e729942d492dd207246cc40b55079b12365493992e7030a541ca564eb9983a3064a85900b143e36547718c1f1f463e945e795f31c12105c75c94bd26863c9c2d4814d202a56d44ad8b6327e53ae68c187b4ab6b49ccb0092e6ab5336546a986a72686401e8f6806a9e6739e416686052c65537670d900b262a3564ae1d5c3202555b65e7813f297a1ed44178b57234a456cab6946ca523354c5e78a4f14ca47b40359038abef2edc73e93591b1657daa2dd45b249d58668d296189a97352ca7a8ee3252a3c1c9488e771d4248646aa958f1f462f3c7e494dd0a163ccc9598f95254e3bc49e78e7d0b424d146d48fe7113e401a799d4dd1a964a5478392911cee3a8490c8d5529923faca7a8bcf17d63f2471d938926ae3ccc783958f29ea56a4ada8e7c9e673e546c49443221e39f42d0942f0b4236242a28f332a1a200ca728eb8a54f)))) (q (q (ReplayFast.packedGroup 6 0x437e86f92e725d23a9c6698f3e9e6f4b8c2d08dd51e6e2e846a28fc11c5a570c70d8da92b1239e2741d2b31d8d4e4e6ba929519f64ca4692877d08fa3aec75f869b1e463aacac78f0721ba53d45e792d5183e2f8c60d8fa5177a3f249c984bd00da3a0c3be847d29ea3f2494a93291f4a563c67d8d251d763afc783869b1e463aac6ba939321ba2f3c96a8c1f1832307460d920b1d8e409c86e8bcf183e2f8c60d8ebb1aa64a44b1a956d2c1e39e4793945516c63a62813d2e31ec2570c3b38b011cf248447938297204d3a0e7bc8e8317c63aecad492e32866168486e8c19183a542c805806d097a2f3c75d8eb9143e2f0c80a93f314b6518ca834e839d8e3a0c9718d5327ea1a9cae88e7920724294a5e94551c2629bc7939385160226648628dfb201243a29c9cee329e9482e6ba929519f64ca4692877d08fa3aec75f869b1e463aacac78f0721ba53d45e78fa521be482c4af95dd1ba639e47b982cd00161fec5d08eff1a8a48f471193df27264b8c2d08e2d202a36a470d9588a72718145e78d532726458cac383b7095a412aa6ccd8129b1550e47986d12bc642da6bad3290efa11f475d929519f6349475f869b17c62f7c6ba95432b1e3c1c86e8fc929ea58649658da718fe1a6c7918bcf25aa3a8460c8c1d1f4a11f44798f5f216e3b1c00982191a8a395cabe92ab1a9a3a247bc8d8324b6542ca0c9506aaa7362c6ca8d531aba5894aa990c3244e2f5451e883f22ea469494e957b224958663be847d1d7653d494a93292b1e33ec6928f071aa62f3cb0c929519f64ca46928fa52b1e1df423e8ebb1d7e1a6c7918c1d17c6306496a8f1d25ce23cca7a8f0718fe3f2485b947325aa1a6c63f90dd179e30645f18c1d2c7223cc85b82191cae16fc878924b145e46dc71584af0d56584493956399ef258e4a85959520160454a8354739d8e1b44af156199cf218148fc8b3f1f7556566c58d952c4a5654b0c5543a9ea4a54994877d08fa3aec67d8d251d7e563c783869b17c62f7c6ba8f712996550c96594731e4643745e792d51f4a3f2477195f91d8e37643688e6d1dfe256ca9c929519f64ca469292d50efa11f475d8ebf0d363c8ca7a8fc91f4a563c7838bdf1ee22f8c6ba94cb2a864b2ca3995f91d8e1b447368eff12b6376477190dd179e306460e933d1e965372a9cce79059a181496e93f30a162cfc97391f924e63564a84900aabf33b8c86e8ebb2866306460e950b20162f3c60f8c1b2bf2515450f94bd2a723c9ca838a1116c6266416381152b464212a39cda719f6349434d958f0efa11f47bc8dd51e464b542df8f8f00162e8477f8d4528e63b8c5e792d51d423aec7958dd521ba3d2ca8b900b262a3a246ac96309e5739e416686052c264b72a39d4ab1d8d550e3be847d1d764a5467d93291a4a354c6fe8bdf1d7e1a6c7b894cb17c6563ca7a8bcf177a550c9749473252a33ec9948d2525aa1df423e8ebb1d7e1a6c79194f51f4a563c7838f2b1d8e1df423e8ebb252a33ec9948d251aa6563c78394f5179e3b8c2df95dd1e6551ce7bc86a72ba206f481c4f2b9aa643745e78c1f17c6306c75d92912c6a3caca398e79297a51547938b631d3256a47bc4e99895e28444cc82c70b7e492c74c90c4a6533e8c86e92951eba4ca4af794cb1e0e5324a7a8cf71f9247347408fa321ba1684783895f1baa35345d08d451ff638b49598d5b1b6e51dcae5951d02fe3f5c74a4e819f2a575ca3b8e812bda35546c48d950b423fac5e78d5d221e50bcb0094a10b9e38c461d8fad018605147d493229f5b3eb40bc8389179e57f46a74fadac0236247d655edabda3bc28e6cfa321ba4a547ae93292bde532c2a28f0729923faca7a8bcf17d6323467b8fc92146354c8e68f951b1639dc750921929be4d64afb9357288651dc88786d1254e578ca2d4e81991a3a04a6f545b8b9e516c71894a11f9f03d485c545b9b2a2f3c6ae8c3b0de6516c8898145182547367d190dd1eba57bca658f0729ea4ca47e491cd212a3f3a8e6d0dd191a537c9708ea09f9f4acca3b55ef9f46437478394c929ea2f3c99495ef0b423f3c7ca8d95239a35542528e772bb650949a18edb1e7a51dcaea9356a39b3e8c86e9329191a537c9708ea09f9f4ca47d190dd2bde3c1c7e791ccabdf3e8c86e9329191a57bca6f92e11d4151766a290eaa8ef39dc71d51cd991a537c9708ea0a147428c73e53299f4643747838f5d2652532c8e691dd1e0e54a497894f5179e51dca9b8d5328ba0e242c68d4f082e45b27afcc7f29ad5176783952925e2560c7ca8ff71d023d6a8e6d2951f4643747ae9329299623cca948f0725e231fca7a91cd1f4643747ae9329299654a478392f129ea363ca2e8f951b2a56547fb8f5b1cee3a828e6d5371b4e34bc85b80130432351472b957d1a9a3a547ca84491b064bc4a648feb1fae06140bf8faf28a224cc7f3811523993ff6a1e8dcb1ff93eb6927925110223eb28e6d25129b23eb2aefcd452af9582627893369a5f31fc9c3558398fe560a994cfa321ba3c1ca7a93291de234bc7ca93cb2c1214947ad8e771d413eb676f94a0ac1318145e78edb105e2d5c8d3960922c54fd66a986a727e934be7d193291de2437494a95291e0e5324a7a8d2f29ea3e8c9948ef121ba3c1c7d695df0f693eb688d8f5b1cee3a82697d1dd0da234bca9b8d4d1c82) (q (ReplayFast.packedGroup 6 0x407c83a8e092202173ca8c86b11a56481c1b0857b1da23ddc7845069a0d23aecabf8e3d285a38f475d92951eba486475f90dd1cf23a8434d93912b4e55a2a16d1af1d424862834ce7d2a6e39e475f869b27224554a659069178e555474250699db23c8c75552df8eb634aaad3cd531b1e2f6c73d8c832b4e0614517817f234a54648b88a730d623dfc70d88e1159a402c9038dab158649dc9468f050ff64b7ca1e8e9f1d121d6c3ff85ff14fe41a4b188d6718224a5aad3cc831aa6363c60292551fae303c3ad8e8b1d123dfc6e588e1159a402cad38fc8ab77509c6a1557f9772532c5dd95132afe363c6a98bc725da3d6ca4892551d4221f4a7c902d221639dc8fc8f07046a39e2abfcd8f178e53e4a9755bf919e4a5469595bf0ff650f47448a7f2afe324c7048215285a56eaabfcd8320d2359488255bf9906557c946900b1ab656fab07c155178e429441a882f16ae54648d294f91ad235b48b18d2b2acf30146148c2d24da090c7d951af9cee3afc7bc55adab5a55a2aa9ce3d1b1e3aec94a8d531d7e1a6caa98185234a173ca8c956914e62f6c7bf8f23235e3aacb1a931eaaa73aec75f869b1c7a363c7eb925524a637fcab48e23252a30146c78d53181e3aec75f869b17b63dfc7918e8b1d12386c755943d263e002c3fd8ed32abe402c09495532ba558d66418c911c361ac479c8ed11e1258d48058dab063e2b0caaf927924ea49dc3fd91d123b23c14ab3909319ea37047b98cfcac6b320c70d8129066e481c7bb8a31119e1e94724555398e62f9683d8a3f20e9574ea1e8ba11ff6320c3fd8dcb200236dc94688cf200d55a676c8f231d5542066e584c52102137c8504c0f97760a1426986db10fe54646958c2718524a646a78c0f22d5401e2af8fc8a2ef38348bb917b24ba384c2e390451e4d55765dc94cb2a263fb475d956b1c2a3a845dd90dd252a3afc34d92ed2aba532ca898d8f1fae49549298dff10fa401c7118d53178e3834a9786291d122d5c035943d22ae458c8f7800b1c1230a482f8ed324ce386c0948fc914623e4a803d007149e388c6a98bc717722eec7918e8b1d1244248c08eab1b9650f47cb8d4f09a63b640058ba11cae52fc7048c291a663b4c7fd8fc91906233c7c992791c3636dc84f8dfb200155767bc8e76a0d323c483452ed945e4694417952f2301401e6a98bc7200e429270acd8f1c1a4a5469a92191eb638f45ed94cb29be18a46488c8f19062f1cab18d53267620bc035915722c646948f78e0924aa430c82f92271c4630a46fd8e1b24ce385c0948fc914623e4c1be8929228a39848a38ec91c2a233c5188f0d102633cc6638d1f2422118c9764feda52a3c1c7ca8fed1c1a363c90094ef1eb6532c5e395631aa64cec417806b2aba455c8b191a523de3a54704925520be50f47118c291c36002c9338ed302523e4c5188fc8aad73e8c86e95371e0e55ac7d190dd1e0e3e547f68e0d1b1e53bc7ad94cb0c5205545db8bc72ac6354c99d87b5105e01acaae916322ee45ec8d291ef1d2a382492a92531efe430c913943d1c460b6470d8c0324ba002cab495d2aad73bc4ab592011cee3a82ab5d56b1cee3a82ab5d4ef1eb6532c5e3956b2ac54806a778f5b0c52532a7f6ce771d413f267a792071d07334c74e529598c24a52abad2d51d4237346ed8e89258e1124aba54b19ca652c291bc37720292f465e88d552711370e6e18e2c9f8f33346658fc6a6270cbc1529312a76f30ec9db550ba23a090c7d055019876312494b55498b9e55247bb8cf72a0153d62b490eaab1f32041c690ba977b3204aa353c3a0064f0c92c543f98fe50fa9c9d4830c554d866c093609f6f2f2c7db4f719b1a400c92c80271e7552663929498a6532f3c6aa84a5265135d629090cc9a4b39bc8665329ab4a440274dce9b0d654a563be847d1d764a5467d93291a4a3afc34d8f231d5635d45ef8f712726532c96a8bbd1d8e575c9718d532b1e3c1ca7a8bcf183e3064a859237252a33ec9948d2525aa1df423e8ebb1d7e1a6c7918bbd1d8e2f7c7b88eab2a161b447418d752726532caeb92e30a8a563c78394f5179e307c60c8fc92bc642e47098fed0a1630d41544fed81ea354c5e785cf1fda068490052379cf218148fc9103167e217461c9182aa173b8ca7a4bbda9ea4a545de8cfb265234943be847d1d763afc34d8f231d5635d45ef8f712726532c74185452b1e3c1c86e8fa51832307467b8fc92a16402c91b8545183e30645f28be31aa6554cb1a81a11cf2583c2b480f508e255fcaf9806d1c1242e4401801323323b84a9a5237a5c6168491b8e790c0a39d4b098ee325ba01b470984c3217253c4a318802a46f36a42d08545191a287c7e0895b03620ee452d8f891c9a452485e94e5285e336491b8ab71bea424a85ecc810b2642f2abfcc810c4a55fc85e4e83a6524a543be847d1d7633ec6928ebf0d3635d479192d52b1e3de47419329252a1df423e8ebb19f6349475f869b2b1e3de46ba895f1e463aac78390dd29ea2f3c60c8c1d1e6e4ca494a877d08fa3aec67d8d2517be3afc34d8f712726532cac78f791aea257c2a292d51d422f8c7d294f52c4a3b8c86f8d8f1aa637ec22d90c3213e3a240628fd72b661e7286fd0df1c2642e440182192332395c6868d22a1bf354c5e78c1f1832437c2858c350551437e86f841729cd) (ReplayFast.packedGroup 6 0x31a47518c9919261a6c7bc939b1e463aac8e5560f9f9633246348c9919263abcb07930a97f302749a853a5a49a10cc91c560f9b9234d47638f232c1e1a6a889d2bd1b922ca46648c691932324c9858eab26be444c9d293a32581444e95e8c9919260a94889538f9b922ca475190ad1ef2583e7f793cf1fc942b60d093dca2270cbc96055519b9223cc91e8e63002640745e99100a73737245948cfb19f2564286cc6d11d19426694a8cc90d62333c6668ccb213203d486c8fa501ea33247848f391b9248241af939b1c1241ac83a84fb1ca6543286cce9f156e3ac4726883121b142667d28cc9252a3c246e489b10d623f7467d8cf9240e42647098593090e4f8caa88c310c56520408e8c271c6a209c7188d1b22621dbc9065551999234aa84ccdc9252a33243588f392132382455b8e9f268248241af906b20ea13ec729950ca81b38f46648c691932324c9d74dc99f4a33ec67c8f451e114c266188d9b261141ae67d8cf91c461b7c9d68d9b18624a1a84cd2951e7233249cd835f241158de4fa9636a737333c665939b1d61509e1b09598ab7b375c3d28fd09c2b202c83255419c7a46bc7509218a993334c66492089fd7352476786b09f734acc7ad4be197b62f8490c94df1c7a560c7dc4fa39aa65592768cc8118fe483466ad5291e0e4bc27d2cfa519aa4a547688f389ed32e1c95ec8f51d564af47e58f689f4b3e947d190dd1fd64b4e96994c89e2b3b3c634cc691e2a4a52648ccf31586320c64891451cc2550412d86fd198d546614295191a55405e6899016aabb557470a90691d763d6c75091af1d76532cade8f5b17722eeca138e0317d2320c6478c9319823aec75f869b1d422f1c6a9910b1cee3c8c8fc8f071d8e437473c8daf1ba60fec8058dab1586557c84c92770ff641ac7b98fd11b9233fc87c542797722eec7ad8ea117d2320c75d8ebf0d362f1c6a9910b1cee3a248fc8f0721ba39e41fd900b1b562b0ca1355bdab7a3aec75f869b1eb63a847918e891d163b1c6e582d1281a398c95c55bd9b0a3afc34d8f5b1d422f1c6a98d5d1cee3c8c7838eab1cf23b646998c170e6256f482f8acd11c255448b191051a9e2d5c20f9113214a49844818c51235955466a98d850e6256f482f8acd244e430c60b8bc72aa220bc5ab806b215a4592ae9c8352a3234aaaa8cbc71aa65542b1ad1810f69509ea13943caabb3854a6590691d764a546a98bc72a5e20d45ab951922c65574a658d530c5254bc03591ef178e2d5c8b18ebb106a54642e78bdb252a58d46a9956522c61ac475d929519263524ae9960f1ba636bc6418c931982357479c8d691b2634ac61692091f66301c7688f091eee29d49888e6329da2e849c7560fac1e0b0c3688c931c12354c94a8f3921863dfc9138dfb1c362fe47788fa3242234ac10a9209201613546d58ac32101583e74a8f071cf21ffc69555d39aa6458c75d929528ee3c1c73c87ff1a5558d69788f071cf21ffc695555d9f2a39e43ff8d2a97f34a543ff8d2a9c2b47748348ebb1eb63a848d78ebb1d7e1a6c7ad94cb178e354c6ae92951c2a3aec75f869b1eb6320c6498cc11e463b1c6d78dd3205e398c5d08f8f1ee6174ca764e159c2a36145fc8c172a521cc479190dd1d8e3e8caae8dd309f63b847489634aabb55743988c171b0a2f1c6a98d5d1c1a574c41a8285221a429481c905f01aa240c4d5911d18a230b4b0755d38e62305c6c28bc71aa6357479c95192ba654642e78e091f46305c6c28d531aba2edc70687b5105e2d5c035915722ca47bc861922720be42b470d80ff01c209449338ef3185a48449048fb30aba074c481835922ee41c2ae9d4bf214a24544818f271a56382461692092242074c50191ef20e2386c82f555da202458c88285cf2a322d5c43f86b1297e429448a89031e4e46b46188c331d3e3bcc38d802b2ab92fe675f869b1a663b647918eaaac1f4984aa9d267240a107aaaed22720be484470d865320e158d6a068433257138567ad8ea11e4655847635569a442182a8eed4cb0c522f6c8348ebb252a354c5e3952f1d7e20d45ab806b2a32458c8f7956523ba532c6a986292a5e01ac8f795651d763afc34d8f2317b64a54ab490dd1c2a2f1c6a9952f16ae458c41a95190d6201ac8f785cf0c52324c6a48c931f46354c5ed8f392c6a48246958f7f1f3e08549a08d7d1b2626748058f772422557c36f854f1bde19b430590969c2b537c75095611d8d47767bc8f9523ba4bc474a90dd2ade2034aaf900b042a34aaab0ce891d160b44ab04feda4460372ab5c35f2572074c9e854658f6a45ec2e3946506523c9aab4cf0723ba4ad474a50699d7641a475d95691d7655ac7f690dd1c2a3a84aae9553235d55a673e953721ba3afc851869b1ef24e448aa94cb2ad239f490c8ea11d763afc34d929517b6583c6988bf911a62f1cae98185145e05fc8d2951922e220bc35894bf2b7e481aae9cc8319263ce47eb8e8b1d12372ca1e83c900161fec5d08f2d1cae557c7fd858f2016574c6c88f251ab247648e991d1178e20d488094bf1c1208546418c911f92233c7fa8813198e32cc67982c70d663a7c2fc8e9c9e4b173ca8c86b1240e28c446792791b6e3ffc792857b1eee4d02792cf2522a612bc689935aaba750f43fd955f201635640058ed307922f1c79c925529f2388cae994bf18e6))) (q (q (ReplayFast.packedGroup 6 0x481c9f193bb1f4a33e467d8f0917da053c79753bb9cf24eec68d4ec9a9a2332494a8f39241230c4a4e8c811d9242046e481851a6a3f7483f8c312102372476a8e6f29a252746408ec91a6a157c0a78fef0d363c8c7638ddb1e4a398c00988f3203939be10a9304a0ff3afc73c869b029e3c8c77c92871ade49547638ddb12da3deaa68cec919924a5479c92090dbe52742c9835f20ea13ec7298c812a8d3dd66ed8f74a93b3e947648cc9252a42047848f391b921ac469a8ea11d465274618920929a2481c83f8e2b278a39bc7bc91af1fca4d9c76a8e0d0dbe2e94982855f1ea141fe94a8cc90d625344903907f19924a5479c949d24123b248408dc91a6a4d9c34d8f231d6a554453a8ec6aaa34a546648f39293a48246188ec9210237244d88fdd21ba34d46688ccd1d8e376c9b584031cb623cc77c9551029e235431593051c4a26147098ff11ddd55467d290811e1237244d88fdd19f633e47fc8e791daa4edc6ac8e311c6a11dc08e8e132aa14d9e6188dc91d7e3f947f78ed5153a4d9aa68cfa519924a5479c949d241230c46118ec921023c246e4850b1fba34d467d8cf927c645dc34d8f231d6a3b1c6ed8a7529a23be48ab814f1ff239e43668bcf1daa15d425551579f4a33e467d8f0927c637244d88fdd17da18ac79786cd1ff13ad661889b1030a157c46a82d924d945de7d28cf919f63c249f18dc913623afc7f28ed50d9a4edca40939ea9a334d4763936b101a3a448a184fb06be378c83d549d999234ac94a507f81ea333466590850d023e24a864f519f4a3b247848ea31a6a33346658e2b1cde4f147bc935f1fde3b1c07a8ddb219e3d4491d53c599f633e49e24e6f999a332cade8e6f211d3b267d28cc9252a3c2467d8cf9275a34ac9c7cfa51e1237244d88cfb19f2357c6189309140a4e3c6e489b11b2e1f4c46a8359178244729c7ce311c6a3fd636c909988ee2352870ce310db238d272ac8f31caa3c32840cfa519924a547848dc913621ac467d8cf919a2333c665908121c242649d68c312612281470484171d6228048e88f0d1c260e3431589e5240d42666f78cc9252a3ce484092092132333c6668ccb1fea36fc6ed8dd11bba42449c784550a9e1354764907e9feb3fd47268ccf1bde332c8488da91ab6438466492951e72420490490991c2e37241428c690d6234d47508fdd1932324ca4e90e119020e34a6886811f1234daa4ed2072c1e527498591771c46157c0a78fef1d6a1a6c7918ec7247a3bfc40590970a9e23f47628e8916de36148ab4ff59062332494a90e11e72482484c86b1199a332c7fa8e2314ea55fc0d88ecaaaff420c791869b1fde3b04903838d21093fd6305880d0362332494a8def1e7242049049099247a425c2a788fd1d964e3a792cd351c46157c0a78fef0d363c8cadfd23d1d8d45de6678def199642446d48d5b1d6238248408c3121c2332494a8f392412426470b8dc9050a34d47508fdd250e35bc8bb8fa51e122fb467d8cf91e5d45de7f78eb50d363c8c841896d14ea48e477f880b212e153c47e8ec51d122dbc8abcb9f20b952767d28f0917da33ec67c8eab1e461a6c7f7814f1e5d583e6648c691932324cb078fa519923c246348bed19f633e464c8c93013a04646998ed91d563c8c34d8fef029e3cbab07d30b1d563c8c34d8fef029e3b02672cfd519ca4192a68cccd19960e3484250839b9206146648c691a6a32646498eab1d8e4c2c6c792549d833e947848bed19f633e4797538f986237249c7869b1fde1ffc0a78ec11af24a1a760cc311b92061469a814f250e35bc92a8ec71d823f2c6e48285199231a469a8c9919263b1c75790831a753b067918ec51d821a6a9c7cdc9030a34d47508f231d123b1c6c193a18abe4952841d30b173e10d484f50e1a52a332435890e11f4a42648408c23210620340d88cc91e1237246348fdd19f633e464c8c9327424e3c7d293a1213242046119083101a06c47848dc919f633e4a6893ad1bae4c34a4b8ecb2c1d4e3e7f78ff90d362f3c20b8f231d564e3c9d68dd71d964c2c6a99100a1c3481c84c90811846420c2bb88310e7620340d888871e7248246678ccd193223cc5b490e1261a52746ee9508a1c3438467d8cf9199a332c84795091baa3bd2870d49d1cd243646e68ce519ce438483f8f6aa93b37246648c691fba3264649960f292e3fbc7fc869b179e105c79191011d56354c9854ecb9b5241caa4bc7ff030a1d6c92a8d6f1ada444e9438c1122014e3e6e48d351b3652dc711836121b23b1a841cccf1996450c7268de71d6153467d28d9b19924a5479c92091e1237242028d351d423f7467d8cf9199e3334486873729a23f94906869b1d762da43ff9287186e38c471a8a71213a38bc6be8d870eda3a2474590831d8953460f994b6a7433e9484090991e12372467d8cf927423fbc7f281f329a23e947848cfb19f24f8c7d28def1e1237245948ccf19964e3c9af90ad222636a49b190910ab23acc839538f9f4a37bc6649099252a3c249d08fef1fca420461c81f31e72482469a8ccf19962da49c78bcf2226525c6d48ddd1d8e3b2c84854d1a75a366ca5c53a19b922ca46648c691a6a3a847518cfb19f2333c6658c9919261a6c7bc939b1e464e848568eab23964c2c92c925729fe36a46ee94d11c0a52747445081999234ac94a539b9992) (ReplayFast.packedGroup 6 0x33e466492951e12420c9d686b11ce6481c2bd960f25be3fbc34d8f231d56503496e94caa6033abca0692dd299539ce7d28fcb257a33ec67c8cc9252a3c2484193ad2c1e37241428c99192639cc96e8fa51f9633ec67c8cc9252a3c2484193ad1b923aac7578f230d363afc6958c290eb63fbc3368ed5178e4c02739d4cb281a3aac7578f230d363afc75d92df1fde19b43ba87a91daa4ea47628d59185e489a96ed2951a6a4b745e38dc9199234ac6148c25220235c4a5652dd9d8e3c8c738869aa1073f2c70d960f252a332463486b11932324c8418f230d364b746c88d931d5e4c2ca0694cb27364eec90352dd9f96386c8418f230d364b747d28cc91c364a547848e731a554b767578e70ac2733ec67c8a7116e64e7a738d60f281a532c70d92951b920a146648c690d62326464993bb240e4e6c9858d5322ae417a9cdcbc71d7e372449282631fde53ac76a51579b9220d46648c691932324c398952f26a14eee664940d2c1e532c6348c9919261f14a6a94b1978e372441a9038aaa32164a59549d9d7e3724a4e8dc9199231a464c8c93279e4c0c98582631da952767f78471272a3b52841cfa519924a547848d351d8e34ac739cd911b92101467d8cf91b360d8484e905318a638d47188c4b28592fe670d8dc9050a332463486b11932324c2bd8775240e4c2c6a98d8f20be3dfc5fc55f39aa64402a16cd5d030a49549368d6f1ad2090c9438bc12239583e7d2960f19924a547848dc90d6234d467d8cf9285a57cc7638e7321064eb4a4e920727c63ad2739ccc91a564a52841c1851b224952a4ed5f3285a583ca4e8377210557ce66492951a563e94af9929519921ac47399207293a3c247ee8cfb19f255447d295f3252a33243588e73240e52747848dc91fba33ec67c8ec11caa4eb440f94b11daa4832aa8d5511f4a57cc479929519921ac473992071e12372467d8cf919a2332c640838d296240749d68ba926123984a905551aaa23fe2af9cfa5252a33243588e73240e50b4a4e8f091b9226c461a95f30a4e21cc6958c351b923f7467d8cf9082e4c2498293ad0af6207c9dd55f39f4a30d46648f091b9233ec67c84771a5638d420b8e311b3e4a1a739cfa51e1239cc61a8efa9ce73e9467c8cfb252a3c249f1942d17da23cc3688f2f2a6a384c3a78e732be63e94a168cf919f6332494a8f0927c62fb479795351c261d3c73986d111e652746348cd1199a3264af1901d19023b448ab8d1b273605348178e71218d57ce7f795f32736004c73192b89ce723cc7ee8cd1199a4c342018e631cb6004caf98e73241a57d468d55359b9226c4664862b186234aaaf9cdc913623f747fc8e791902407470987c113aa45de4138d1aa85b3e94b078cc9252a3c2469a8cfb19f250b464095a7275a53247638ddb1f9953262af8d2aa7c31b3467c8cfb27c637245558cc918d23264649903d27c22c2c9a855a7940a34aaa58c38d1902527454794b0a85b3e9466492952afe52747848dc90d623f7467d8cf91d964eb4a168fa519924a54abf8f091fba569c7d28cf919f6332494a8f09293a3b2c9d6960f1d56386c6348c99192619b43ba930b299230c469554c99f4a354c4798f091fba33446668efb241a3b54a648e130e9e346c0a690c70376394c85c54c99f4a33247848f391b9226c418986b119f633e4a6494811d3e38d46138c2922ee38c2ad3cff9186a3beaa16d2070af6207c7fc8e7926063b528bbc9231e613bee67c8cfb27c635746e489b1179e1b34b06948106b238d488e8d971c61583e7d2949d19924a5478486b119f633e4791869b2c1e3f9461a8efb2afe3fbc76593ad0af619b48bb4efb9f4a332494a8f230d36583c7f28c351d7e52747848dc913621ac467d8cf919a2333466591571c564f8c9038efb1f4a4a5466486b119f233ec78493e3240e38acb078f230d363f9475f8ccd1996384c4fa90cd1a361a0405b8f8921713bee2938e25104e346c13f80b7219a3bec7f85177a2ee481a765ccc9252a4e3c695557f829e34aa8abcfa519924a547f28c351e1237244d886b119f633e431588730d9a34ac7f792072aa34e3c7a8c57b2759583e66492952c1e34aa911c57f1bda488ab07cfa519923c8c34d8ebf2c1e3d4476a8c81252a527470d8f091b9226c418986b119f633e46688ccd1862368c7608fef042a4c249d6857b240e3564798892311e638c480e8e351006520472d874f2c86346a760cda31862268c792c14f250d583e7d28cc9252a3c8c34d8f090d622fb467d8cf9071a164c9038fef1a56053c7974f519f4a332494a8f230d3652747848dc90d6233ec67c8f511f4a583c7848cfb19f23c9466492951e461a6ca4e866d1fde34ac0a78ec09e4b3c949d64f51a40e207c23893ad1fde395469550e18fa6438272ac7ff26113c966408dc919a2332c7929309082e3952792ccc91a564a52b07cfa519924a54791869b1d7e3aeca4e8e1b1e12372455586b119f633e4704808b031e3a7c7f78c312612053c9d69287103e05a452a8d9f240e3b1471893e30b9638d4088960f20c139be20b8d590aea368c79854b1999a332ca588d36ac4f450cb13507f9c8a4072840c8f320ea391c80e53bb9daa39e2764cdd9247553469e78e78a93b332494a8d2b1f4a527466492951e1237244d886b11fba33ec67c8c3129a23b24709838d0f82)) (q (ReplayFast.packedGroup 6 0x5276486909ca96b37245948d7d1ba64d7c2d49258a78b362c6984ecb9d96372441a8bc7278a06f481c53c5a78a372441a8ecb27d23fbc73194b51df63aac6668ccb1fca5274ac88f55219d4fa65e383c5207156467d292df1e1237245948cfb19f240bc2bd959126bd4f167d28cc9252a52d47848dc90d6233ec67c8cd1199a332c06e8279278a3fbc9f48fa519924f147f78279252a52d47658ebf1e12372441a8cfb19f2333466581bd1f3a433c2bd93ad2b4e3e9494a8f0919f633e46668ccb2a6a43849d6857b25ba433a9f4cfe51462433c786857b1c121c6c9d693091d3d3e765e58b63284a346a9e2cfa505962e8466492951d963bec75592df1e12372441a957f078a54d49e2935f1ba6350c7ce93e9179640e29f4ce251d7e33446668fe50a5e209c68d89651fe13e7666492952afe0f146e489b1106a149c6089038a1c333ec67c90e0a96b38ac6649295296a3e9466492951c563b2c77d8eab1e1237245948cfb19f23e74ad393ad0f4a4d7c6ca93c324ae35ac09b8e351c6230cc9f44f9d9f4a4a547158efb1d563afc75d8f0919f633e4a9a8e13037a02e47f28d1b1f3a002c3408373258238ac6e4840519f633e47148ef51c5e53c2960d39b275952d67f7957f078a54d29f4cdc9028a2f1c88e4ecb9df63aac96f8ecb293a3bec7558ebf27d23fbc7d28cc9252a3aec7848dc9080a33ec67c8ccd19963c5ca5a80b91a364e6c9d695a71f3a002c340837329e243347178ef4a96b3e945e38cc91e1237244d888350d6233ec67c8ccd199640b42ec89d5023a388cad38c31275a3a7c2bd8bf9210a54fc5164ecb9d961a0477f86d11cda52d495e8c9919264b02a5ad02f26bd3b2e7658e131fca372407d8ccd199652d4715908f1c36288c7398fa519924a5478486b119f633e49f183d3240e4eb42bd881f26ce34aa739ce731fdd52d67098cc91fca3afc94a8dc9136254d4b1b957f1a362d8c7f74ecb9f4a3c2467d8cf9199a332c84290cd151e3b2c9d652c18d4e149425292c0a3933e9466492951e12372467d8cf91eaa15ec9d693091a553d566648c690d023b4c41892df1eaa3c648a84e2f9c3616dca1e8e2f1d8a225c69d4f9d99a233348049642a7374b7c6648c69199a332c6ed857b210a57843404f179f4a4b7c6648f0918d238ac9e2946726be1a046e995e0a7d33e9496f8cc9252a3c24abf83c52a6a38ac9e2946726be4fa42c7549d978e3afc6e48835146225947f794c31a3553566648c691932324ca6a4efb9f4a2f1c6648ebf25be4a547848dc91362142c63486b119f633e46668ccb1932324c77d8ebf25be33446668ccb293a4a546648c690d6232646498f17178e3afc6e48835273628c44b28fef2986346a9cdcc93199231a464c935126164e6c96f8dd9199a332c8428f9d0d0231c477f9240a93b527470983c5037a02e47f78d1b0da2590c0dd887105963a4473091c8a93b2f1c6e4883520713bee7f286d1037a30d4a588efb26a2481c985949d1bb239b477f895b0d0254248478ed51c56003ca5a811d1c6211dc71a4f17a9aa481a9a8ccc918d2326464986290e624d4296fcfcb2c1e4a5469a92df1d8e3abc791940d0d36532c75f8f1720d63f2c78b8e132c1e4b7c757940d2996332494a8bc71a6a3b1c791869b1d7e372441a8c690d6232646498e8520723b646998bd110b23f9490394c312ca346a835cfef1c262f1c6e48835199231a43588c99192640b481c8bfb1db234cc42c920716c64e3e48a8d1a9e2f3f2c66492df1d5e5034b0794cb178e34d47638f230d36372441a8c691932324c78b8fcb1f4a33ec67c92951e124e3c9d68d3525be3b1c791869b1d7e3abca06960f2996420c8354f179fde3c5c74291011db2355469954afa6063b52835cfa5178e2fe46648f091e72333c6658d2b24121b7c8358e09042a3e4c76a94af06f941ae5e38dc9220241ac7278e70a71f332494a938f1a55502e619940aaaa335645e38dc9199231a464c8c932aa234cca5888d31db153c66668ccb21093c5e96f8d351d8e3c8c34d8ebf210633446678ccb1c1218141fd8fe51daa3c5c786506b86be37248359074a5bf332494a8dc925be532469553bb85864932a64cc29185a50b296fccc9252a4b7c69552db9bba333c6658da925b645f296fcdc9030a4b7c66494c925294b7e96f8d6f24a94b7e6e48c31250d39c66678ccb1ab635648488ed497f3372466486b11bde37b476a8e9f1ab208548805569aad2419296ecfa519923afc94a8f091b9226c43588cfb19f2384c96e92951e7233246699208a5bb3a7c618862b0a4e4f8c9038b63104e346aac5cfa51e122fb467d8cf92b154c0647e86df1f05420e7d28f0919f633e484193ad26024b7495e8d6d252a32646498d8f17f23aac791869b1ce24ea43ba92df1fdd39c66648ebf2c1e4a546e494cb178e44047388ed50cda3fbc3ff8d2a97f3583c94a8dc9199231a47ee8c99192650345fc930b299605a45e391011df234aa96ecfa51f964c046b68cfb19f23c2484193ad1a6a3b1c7578f230d365034b0794cb178e332475f92951b921ac488092dd252a332435883fb27763fbc2bd9206a5bb3b5440f93bb240d4b7e6e48cc9292e34aa738ccc9042a34aa980d3011ce237240c292549ce33f2c69a8ec71d5e3c8c738869a9ce7181482553019f96583c9808fa519f6) (ReplayFast.packedGroup 6 0x583ca658cc9252a1ac4ad38ccf25be374c77d869b1e463aaca06960f29963f746688ccd078a02e473c8d1b0da20b1c73684031dfe396c0058ff111be350aad3d5a729aa481c67d800b1cae3bfc5168ec928ce388c7159534ab4f3bec34d8f231d565034b0794b1299533e667c813f069a3fe267ccd1b1cf20b349064cfb9f4a4b7c66492951e1233ec67c95bd27e24eb471595a72a69333e96f8cc9252a3ce466795610da255ac9045561ac1e3bec34d8f231d565034a658cc918d232646498e132ac23e9477b8ccf199231a496f8dd31df61a6c7918eab281a5784340960f29964a547848f390d6233346658c9b2bd6481ca6a958b27c2388c70d923d24123a441af84fb20f5326e7098cc918d24b7c6e98c9b1df61a6c7918eab281a57844ad960f29962f1c6d792950d6233e4649902f29623a4473194d509f6103c72c920716c649f2ab0d30b26a252c277bccc918d24b7c6e98c9b1df61a6c7918eab281a57844ad960f29962f1c6d792950d6233e464c8c93205e3a4473184fb081e3bdc70994b126a25354985920714622d8c93e8e589def4b7c77d869b1e463aaca06902f1d2213ec4068e610da2333c6e9960f299638046e48285199231a469a8ea11fba33446658c99192655ac7869151241a00ac80f8ef7029a386c68d9561199231a496f8dd31df61a6c7918eab281a5784340960f29964a543588ccd199657a450f92071daa2b94aa85561a61655846a991571b0a417a667ccc918d24b7c6e98efb0d363c8c755940d2bc21a04b0794cb178e4a546e486b1199a332c64c8c931c1250149858ccf192633246348efb0d363c8c7558c992c1e5034a658c9b178e3724704940526164b7c6e995e112b636bc15b8a3f247a203473191431e96396466f8de2999f57a490394d50f8a52c25f6c71b24413bee7d292bd2c1e3bec5f68bcf2996332475f92df252a3c246e486b119f633e464c8c9326063b5466793ad2c263e9495e8cfb19f2332494a8f09199e4eb475f8dc917da583c77d93031daa532c75d82850d6232646498d6508e2287c35b920727523b146178d532b8935967d292bd25be583c77d8cfb19f23c2466793ad1d7e37245f68bcf299650347558ebb0f1232646498d6519924a545f684171a5535968808d5b1aca35b46a98d55275239ec6ec92151f564b7c6648c692bc13eae4ad90891bf61e6459b8d3b1d8a225c7d556139fde18149e79389275235e46ad8d6d1bb2584ca5c8e9f1bea590c73856139f4a33247848dc9080a1ac470d8263240e584ca4e8d2a9f5723c47d5537f9bea4dfa667d2bd19923afc6e48bed2c1e3bec9818ed5179e532c96f929518d2333c6658c991926376c5fc8eb1257a376c5e78dc9199e332c64c8c93279e4e249d48d5b02d2590c8484eb19fde19b475889e90cda376c6678ccb1b524b6c8be8c712afe2802758d3a91aa644047048eb12bc22802abfceff247d590e50085591dfe3acc8448c711cd92fb67d28cc91d7e4a547848dc90d622fb467d8cf92c863fbcabf8f2f240e3c5c9d695851c564c4c40f8ed51d8234aaac2cfa519921ac494a92df1fca590c7f78cfb19f23c2478b93ad27365614abf8ebf2a6a23ec68d82c71f4a4a54664957f2a6a384c96f8cfb19f23c2478b93ad1bb63ce46e480fb18d23344666904d1c16431c0dd887124123a449ef936aa73738243ff8e9f19e6543aac2cfa519f633e466492951e12583c77d96431fde3c5c9d686b117da55fc7979207299650347558e1b262638ac3d2935f2b0a3e9496f8cfb19f2332494a8f092c863fbc78b93ad1bb655fc75f8f391b9226c46688ccd2a6a384c47d843f1a3644041638c1111aa38947f89209037629d4748936aab0b4af46e48b291932324c6b68d5524a239ec4f69214a6273e9467d8cf9252a3c24b218fef1e2e4eb496f8ddb19924a54abf8f391b9234ac9048c310ffe4a1c53a936b1afe385677f8e149e2f33246e48e551a55508e0689422aa1f376c6f6950eac873e94b078efb25be1b446648fe5299650347558ebf252a3c246e489b10d6233ec67c8cd1199a590c7d2960f1df633247f294cb281a3aac75f92951e121ac467d8cf919a2332c78b92bd25be583ca65940d1d5633246348cfb19f232646498e21262630bc9af93a91ba640bcaf08e9112b6002c1b984fb27e240fc4f487752c3e405451f95849e2f481c5188f1727364eb4ad38fc70d0247248e895209f8f4af46e48405199a332c64c8c931f8e42149d484711fa63b52b21d6431f4a4b7c7848dc9165233ec67c8d7d1ba64f0c9af5643a48220342018e911cb613ecb218d1b104e4f8c7d28e6125be332494a8f091b9231a43588cfb19f233446658a311e1a382438d8e9f22a24c247a88f18a7c7481c9f1874f2a6a0474ad38c1518624eb474f8ded0e36543a77dcfa5257a332475f92df252a3c2463486b119f633e464c8c931df63aac765920727c61f14ac594b51c46569cabf93ad1fde56447558fa519924a54358920719f233ec78493e325be52d47d292bd19924a5467c8cfb1e12562c6e48d2b18522f2cad393ad0f8a4b7cb07883518d22fb464c8c931ca240e48169215149e21645e28d3117761dd488591f92bc22fe45008e70ab233f945e395910b52293c42c88d326be4854698923d2bc21dd49928e9112b6405451f84fb2b0956466e488352071)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x333468f847d1d763afc34d8f231ee2521c7848f131d56486c908809f236e2f6c5f589ed274639ac29292071dee318c19c8e1d1d7e1a6c78a83772ac2388c3158e131d9e44a453a928b24d251dc4cb9441241a3c1a77bd1551cfa34c4a65921918fe3f34763544d9fe22fcc5fb9257289a35acace5561aac2532cab594df18fe50e2ab5cf231d423b1c7448bd702823bfc4058f82aac33c8c7558e3d263e48647508e8902823e0c0038eb325a1302e0c292e7145e3cec7848faf126647f46058ff113da3b2476f8c332269519e90c8e3d299530365e394ca981706149738a2f1e76302c0c28f09181a3b7ca334c0b830a3c247d78933236e3b7c6198c0b289954d68aa94caaa47548c90c54679f5e24cc0c292e7145e3cec76491b7186644e2764cd6f18924942606c18517de4b9c5178f3b236e36543dd83bf08924a646068d9f225130368db8c0d02fd3dc60c292e7145e3cec7848faf1266173c8db817f1b2a55247bb93611b1a36647b8929924a22ff47f88bef17e630368b58c0d22713fc60c292e7177228bc5dd9180981735bc89c54879bba376c73e8ec72431333694a81851e1e4b9c5178f3b24223334a438d9f2b4a3a7aa43c18525ce28bc79d94871aa2362c7d7893302fe28bc6ca94ff27ba4a64626916b18164452a43c18517724b9c7d7893323fa3fdca434ccd830a2ee497391fd13a62b1ca43cbbb2211316e0c28f091f5e24cc62d8d892899316e0c28f0918b60614a438bf3236e44a478485cf23fa33dc7188c371b3e3b7c89a4c5b9e2606148db91291b123c247d7809f12663b7c618855f24a2316c46a5487830a2ee49738bbb1b123c247d78933145e46045fe8edf24a14d461588deb1bba0ddc67255a59e1e334c767537ba4224dec7674cfb99ee3c4c78454d59f1a532aac6cc19183e16aa664d3b1273f30fc620939ea4130d846c89254a98f280418d94c6a683306c60c90589a6b34d49a08d1d258e347a6abc89f1aae3cc2a1bc31f286d3e9694a8cd31d3e3e9471b9210a50b3e0c832854f1b7e4a1291acfd71d1132265b4835f23c555ee6b7957aab272f1cac94e4997d2392270cc5451c31511671094449f37381c7cd5609987e58227fec2c31ff951067109440a66f30fc99b54b99b3607cca5c4bd79bb248ea93dcd6124f54a8e5eb92a2a5332f5c94c528f99124a3a63ecc7d2469331e63e8cc697b330745ec4ecf9a6a3b3c90452119d9e1ac27f3d2111fcd4f965e393e4a82b163ca0a55279bc2549aa62cda72989501e7109406a70f31fc9c3531b99ea4c6aa1fc38d287d34be6d38d2ea6a7320c9a951539992454a8f6cd5323d954766e7951ca99f1514a67551199925442aabc23d2aad551e6409546a89f1d3ca27538d81a24e32a5ec4d724a952c635394b0a967355ca594bcb979652f2a12cbcb28494c1e61d9306a7cf10ec9f352f798664bdaa02cbc728094c3e630930e9fbb1d3c7c84ccb90b24432a54d4a921114ebe9d78e3ca643369c25093209d073f847418fa499a33f843588e391d9d49a664294df1e463b1a642cbdb1e463b1c7ad4c7998f237643178e6d08063bfc4ad8c6b1c5a32146d39196a16342c49344d359e724a566319294a5bf328c35955a797423af483255c99b1a072c6964da59b4a4532667c9f70ece43fa95ed1551ed2323495e53819b9a4e02a0ac9cf282a421aa3dcf7328f53a8e1a09058a7ff4ffc940536f99024dbaa06c1b719021d34aa5560f9b1a4942757cfb5203d58fe6af963ea42b15d482c4f99837a18aa7f5cdcf1ff635144a4908b1b6e3fac8005495a4a2030c7d04feb9bfe49b29d8ccc927623faa6a4ccc91a923fac9bc94951e1d347e6648feaa83b3324a0e5369999235243588c151d9e3c3c9b48d1f03e63e646cf814f250d3b0e664877d1d862fd49034fa59992347a973d2e71f4932766648c9ca1cb332487251979992465a95ed2bd24293f2e7e58eae99fb332467e50f7999243da87dccc921f543e666490f8a33b33248ce4dc99992454a873ccc921cd452e664914a9fc333246a44f699ed23f82784cf091f49326666485c0a7132f3c9c44efb9b124952a47cd91291d31a61b08e9e9993318c66454a3974a528a664cc93199231a477d869b1e463aac64c8dc92c1e5034a658ea3199e3de4ae495a729624c2c5e392df106a34d47508cd1199640e47098fdd1ada36048808e891c122e6c0e08f0d05d23a447364fddac1e3bec34d8f231d565034a658ea3199e3de464c8c93199231a4ae48bc727f23722a58cbc71b164fe2ad3d60f1df61a6c7918eab281a532c7518ccf1ef232646498cc918d257245e38dc92b4e34d47508efb0d3637245948ea3199e3de4b078f231d565034a658c991926332463495c929fe3a24a5892df0da220d47ee879927d206f405c8ff9241a563468d55a7a616362c9fc4ccf999e384c96f8dd31df61a6c7918eab281a583ca658cc9252a1ac4ad394d5240e33ec0058eff0da24902ad3cccf1df61a6c7918eab281a583ca658e132961333e6678c93199231a477d869b1e463aac64c95a726165694b07940d29962f1c6e494051c124d4496f8dd3106a334466594871e1a1b441748e9124815696b078efb0d363c8c755940d29964d445e38dc9280a354c41a8cc918d23f7464c8c932a5e3b6469995a527d23fe2ad3d2df1df61a6c7918eab281a) (q (ReplayFast.packedGroup 6 0x51dc77dcd8924a95256a4a8efaa8f30ac4a1a55798b4257eaa23d29517d6511a77dcc63252a302c5f58f0f195211f475d8ebf0d363c8c9088f151df63b1c71d92191dae39dc71e8f0721ba4834a23959d179a38f4abc8ca908fa384c2c994cb1e3e51e4a5f55799c7a3c242e7957928d22f346ca8d5d214a240c53792570712304c6189410aaf3532c6408bbd17523984abc8d55179a3c242e783890b1a2fdc6a791651c62382470e8cf5102555e692c93dd1b1a39f47bb8775299d511e25282a526b2532c90385a1285d51a65e69468a92b318c5f58f0f195211f475d8ebf0d363c8c7848f1527c23b1c71d92191dae39dc71e8bcd1e0e437490694950b26532c76f84a528d252faa4acbeb1e1e525494a8d55179a388c5db8f0f2422362c56394471d3e30a48b1858d10fe20fca7f9578a92b39f4a4a8ecea8d320bc8d39468a88f3834611871b288e2fb41be959d27ba3e4c4998e1b2b41511e78485cf1eee55249ee8389126648146a791ef288e499aa4ac35f1c4612f478485cf0b42539449490750eea39647bb55739aaa2f346c48c0b1b2a3574929941104863094614957297f3318c7878ca908fa3aec75f869b1e2a4c3c75091af17f2525462e8c5f21ca3bfc3688e8c97f349a49f08bf899331d6ca08549598c6317462f8f0f21ca3bfc654847d1d763c5466a8ebf0d363c8c7558bbb1e122ee497385cf1c46525449991ef17f249a43688c2f2a6239b47bb8e79261636342568d5326563dfc5638c98a92b318c6058ca908fa3aec7878f152b3a3afc34d949518c632a423e8ebb1d7e1a6c9878ea118ba317c872959d26c23a2477f8dcd1cd152569348d8929292fe66058d8924a95276a088d5f1b3e30dc94b809f1b2e10ec46a835917824482b21d41108ee30c42ed88d49ce3028c5388d9b21393eae6c79254aae3363cab892549a573c2439c86b51e892fb66798ded17d930be7878a751d9d4ea674890f4ac2730c46cd88d52c2641b26b2ccc71e19584e8fb809ea2af0a346f25551a3b2474412d88130dfa331aaf4cca908fa3c242e78d9b1b463ddc0b4900aa4fb33cc6fa921c9cb32814a08528ba37a4a2a9f0c55f2821562e6188f9a992b30dc6cf8d891e123b7c2af8c94a4c354c47878e8d14ce3b3aa98cf0f03a63b3a5e4cd55094a2f2478491612a3654c48b29469189a4e5c93054598c8a3d12a34cb570f6a3654973925924ae51a4a2c55eb87123e5ca98858cab3b3b7c7844d779b2a2fcc5f891671aee56747644bf78712480c2c68f091dbe365461988d506b250446af8d9f18262fdc8b3541b865e4e8a78fc62b18625042919c14f282140167878f1510b2234c76b4cad98163bea633c5a12a294e9e6aa82a5274d3a0e6558e82a6f74dec94a4caba52a38dc9bd5411a52a3c3cad292111d3d32a678792e71a3d321e4af924a9ccf318c75d80f5124a426473391af1f2a3a8486e930f1e4e3194653c15b2119399e49280f51cce40346538c770ff62e848a58d45190e4052653cc65211a329c6549411217131963408e6b9f12543284ccc7f0656421c3408f891a6d326e6318e2b1c4633dc6f08deb0dbe27a42bf87d71d9e3d2471a8c550bb625d464d92f5213203d46eb8ef71fa239ac00587fb1742395c4e791e1145a31946558c67195a42348a5914f194e40146d6509998c63b3c894847d1d763c3c4d881851bd630d46f091af1d4238ec7ca8ebf0a4e43747bc8e1313ea3c9c05b95991d2a374484c832b139e4c3c0ad9005211a1a042c78a2d23c248cc6558cad1e3d426684c8cbd210e506c97c5099a86a20c484352f5a5ea4a5264dc6df1d9e44a423e8ebb1e1e26c47118f710dbe3b3c67b8f491c6a3c3c4d88c351c4634fc3eb86df1d9e15fc7118e13037a1b3464d8c4519ee3c3c4d88e371c463f847798e351d3a3a0c36f8c391a6a1b6484c4c9b88fa3b3c7878e9d252a318ca658e9f240e528c63094ef1e0e437480589cf1cd55586a658c61275d3bde1958e6ba10e163c79695bc9ee3318c61a8527037a532c6309540a2533a7471b8fe09d5b3ab49d750c98fe606ec63e90c8ab7f311c7a28f08999b2eec5dc8c41065e0a948834c5b9b62200c10c919d1bc237c478f511196164442605c1851e123b7c94a8c63030a173c7878f0918163ebc49995c91eee04dc6238f4525ce347c23e8ebb1d7e1a6c7918c5b24223c5404f8d2d26c2495c6be8d8b199a318c94a8c0b026e3ebc49992571a5a362c6be81851e1e3c246238f450b9e57247bb8deb25ce347c23e8ebb1d7e1a6c7918c5b24223c5404f91b717d60cbc5ff9207056211dc8a08e272b7e388c46a8c31225133367f882a5094a481c1588ccd1c4611dc46a8c3518623a7c5bb8e3b1d8e321473b921926b23c1c71e8377241a5074a654ccd98c64a540c28f0f1e12302c6238f4524223fc41529207056212946f58f1525ce347c23e8ebb1d7e1a6c7918eab2436316c6288ccd22aa4d64a658ea11d8e3a2491e85450382203477f8e631f0e202c0098cbd20ca54343a59292999b0ddc83280071d663f02a26d51b201531465f48c8526160ddc70a8bd6ab7f419c40580071dfe3accadf837725a22f5c93455bf9cfa56fc90c4c0b830a4b9c5178f3b181631446268f091f5e24cc0bf8d95289a318c94a8faf1266061478792e7145e3cec6058c4d26c231446278f1518b6) (ReplayFast.packedGroup 6 0x11f475d920d21ba498473c91f922061684654847d1d7639e490690dd097a1b447368403232a3abca6595a52a89440e71d96310ffe50428fcd29517d63c3c78a8ea11dae35545e68c171aba484497390a31b0a569474f87ff22c647e48829103129a2b249198c31253e44846b38d9f028a0d641218fc51e76314c46a5545a52a32a423e8f0f24223b3c74f80c70ffe3c9c8b18b5729853abe64094d6a35b391486c4f2f990212f41c6958f10062ea410c8fcd2316396c7308dbb142a32fc66385d30f96056c8cc8c7321894b7e5d48e61102549867878f1524c2428c93095a5252a36147878ea124223b3c74f835f16d24b7c6188f2f18c62fac7878f151dae35545e68c17097a3574af18e8d177a100ca659195232237ec8618a730db646b47cb890327ad3cbe71d8fd727c24a546318faf00d6027c0bf92df1e1e3b3c5b4835f24223a7c5f58f151d423b5c5e68c17097a35746188fb306b2240c2938e1327ae532c5de8f2f1aaa2f34a899631299638246408eae9e5f578c71d53d79e1e3c548c890a4a5bf4a547878ecf16d20d7c9088e9f17d63c547508ed7179a305c25e8d5d1c4654c46718e3b1f56544c618817f29963ecc5de8c0710063aa496f9194a4c34a545f58f0f1e2a3a8476b8bcd097a32a423e92111e12173c2d092611c4654c471d959902fe3ebc03595a51d9e3a7c1af94e50dbe200c4948f77177a366c61894cb252e52fc704821527ae41da930c5a117d63c3c78a8ea11dae35545e684bd195211f4767835f29ca200c201892924c22ef471d94cb1b0653e4b1894bf1c12407a80dcab72441511e94a8bf9292a55cca9886d11d1a398c0098403101a12f47879211288e406c67d93ef1d9e3a7ca72845b0b424e6cac5501bab3a36545f58f0f1e12173c7a28e3118664b6c80d8f2f03d23b3a80dcf090b9e3ddc80d960ea88f318c5fc957317d63c3c78a8ca908fa3aec9088f090b9e48347838f5d1cee3a8476b94472a8a5254a9886d11d1a3bfc4ad84031e9a3c3c7848f150b9e35f46c58d8d1b02428c7bb8e950b421dd41de94a8aa8b551467d81371f3630c4a0855459c6255145fb9258ab1704dcac5539b98c632a423e8ebb1d7e1a6c7878f151b163604a91d5231cf94fbe67a871b27dd551676f8f08aae72fe45f58f090b9e55ccaa28f772a924e6a80dc5cf1e123ddc7188d991b1a55246ca8d5d17762ee4973817907121634499918123de47d48fb94111aaa42748368c37206a45ac3a992ef0ffe085494c872917e6038486190a8a73736345dd8bb925ce504461892db24a205e48c08f9b17ee3cea96dcd95028a072466188d4aa8b50445fc94951b2a1b44ab98c2f1bb648f42018e6300263c2476f95451e5e33ec23b81371bc23aa496d8daf17d632a423e8ebb18623e6c46a8d6f1592330c94b8c070ffe43bc9cd920e9e5f318c75484bd17d63c3c654847d1e12173c7a28e3100da30cc3598cb1180e330c78f88d51c26209c76786452336031c80e8f2721ba3cba667cccf1f06406c83385691b8e37bc71690c0998735745dd8bb925ce1ccc5649181179a3ecaaa2cf0f1e12551463187cb1c4a2fe4a4a95731bb630bc91e84031d524b6c7848edf1cc6004c77f895b1e9a36bc25e8ca908fa3aec6f08cfb21de04dc9cd920d19863c1c6bb838924063c7c70990b8aa8b3d140f48ece9aef39dc7508beb26c2495c74a95a126b14e6e6318bd31e122fe476f8ca908fa3aec640939b1cf23cba9cdd2951e1e52545f58bbb24222ee4973939b1aee0f14aa291071aaa44126bbcc631e1e525478a8ca908fa3aec75f869b1e463aaca65931f1aaa3c2476f8c2f1bb648f477f895b1aee318c94a8f0f1e2a32a423e8ebb1d7e1a6c7918eab243648441528ac7240e48dc8aa4d77a4ae353c1c452378b4248da96dcc631e123b7c3688d95097a2fac6ae8bbb195211f475d8bb925ce173c60a8cb3197a4b6c3598e2511aa1ccc56486ab230246e45e68fb3028a495c2528d771f9a53347188cf524194b6e6318cbd195211f475d8f0900da3d147e68cf5241a3cbe9a594ccaae7318c654847d1d7655cc7508e771e0e48cc73c5573995211f475d9573246639e2ab9cbf91c4652549198c631e1e3c5490c8e3d195211f475d920f2ae612f486c8c811cc6004c85b5573a99656749a55469921a5042979cacd25e642b2a4acc6317d63c3c78a949528d255fc76b9573195211f475d92331cf155ce783957328ed51a66318f0f195211f475d8ebf0d363c8c78a94691c7a486477d8ec6a8d3318ca4a946917d63c3c654847d1d763afc34d8f231e2a3cbc7838e791df63b1c71d92191dae2f3496d8d7d1b16360473e8e89268e532c25295eb17922d5c8528a6f2b3a495a96dcbeb1e1e3c5476b921925b64fdca658c81299e4a5478792111e12566c6318d55179a12f4654847d1d763afc34d8c81216e200c0098f4d1a8a5684ace8e8926c20e247588d4eab37532c25295eb24b24e5caa48377240d4b6e73e935925b624cc8f7959b1b653cbe60594771b124952abfcc63195211f475d8ebf0d363c8c7508ec71cee326473c8f06a68f0f241de85a119024d1c9b7517d9902533a96dd59d24b14fde5e684a52bd62f249278b5727ed3ac63ff9410ab430ef4abe8db72a393bee6058efaa68f4abc4018db7268d51a66318c0b195211f475d920d1e0e))) (q (ReplayFast.packedGroup 6 0x4374654847d177245e47a1917b289e3c9c78492e71c46590c7898f3b133230cc86288d51c3e24742ec9465223158ee83a8e1b20ba58ec767561f9a5e39f470e84a1158638c48058da12c3e3ddc6c689df294b30cc72c94a5226d51964ce8ff2ab8f318c5f496351e1e3c249cb8ca908fa3aec90690dd191a2eec78a8bb925ce39e4ae38f09272e0cbc9d192330712480c7849397265d571ead6916917ce163404090ad216646d45e389692b8d4bce6a992f2a36b38f4a6588f31a5d4cbe2e58f1ea4c74b9c931932f1e75546e49991f71b1a42746cd9410ab5f318c654847d1d763afc34d8f231d8e55fc77d4d2f9c7a39f469794caa4c316348af817922e6248c99b50b3995211f478485cf1c3a12845618e31201636841fd8d59216558d6784939717762ee4973882f2c6a469ca0d51dda52a32a423e8ebb241a43746468f0f24223c5473b94ef1d423d6c8ee8e7924c2532c5e395af119e2b0ca8d9206ab5f3234ad78ca908fa3aec8ee8e791e1e3c54a7792612996323473b8ea11eb62f1caaa8e84ab5f51dc3688ca908fa3aec90692611efa39b477f8da7190649d2a8dd00b1f1a546c5ab4f7d98c63c3c78a94ef29962f1c73b8ea11eb632a423e92e721463df4aae549b9b4e52147365261a52a32a423e8ebb23ba39e47878f15191a39dc7508f5b241a320c86e921111e64984a4d90dd195211f475d920d11e649848ee8e791e1e3c546468e771d423d6cad790dd195211f475d920d11e649848ee8e791e1e3c546468e771d423d6c6418f090b9e38742508ac31c62402c6d083fb0c623d1c5578713010246d4a328c991a9e304494f9410a8cb51dc7af8fcd214635f408c905eab5f34bc8518acd023256bca3b946502322b341fd8f3507f63c242e792031a9e30448ff8cfb2466172c69f51ff9c62368460892e712463d1c2878aaf29063a1a79ac6db154a1c4c82f8f9f1ade26745ec8f34a8cb402ca3291ff2406322c70492332c61322e94a8dab191a3c3c78a88f31a5e428c73b8ea11eb60464ad794770da22b3464192e719163c242e78d7d1b2639a47bb880d1bde451c726909b2125322e7bf84d319164a544798c831e1e4844973880d1cc632440098e9f203a384c9199392991743649208e231b82322c80e8e1327265462a32cf091952173c36d905f1f463e7c6be8d931d2a26747348f771fe63bfc617834f1bde2954a32549ba40e233c1c68d2f1a6e428c5d4928d2abe36fc8058fcd11c238ec6c7949b292558c62e5904aa72730c49c9509ba136295477254659016425a8eed5a5252a318c7878f15191a39dc7508f5b29de32a423e8ebb241a320c86e92111e122ee497385cf1d9e3a7c1af8b6923ba4a547878ecf06be484474f8f15191a39dc7508f5b29de32a423e8ebb241a320c86e8f090b9e51946318f0f1e2a323473b8ea11eb632a423e8ebb241a43749738df91eca41a4b188d592856402ab18cc63252a3c3c6468ca908fa3aec90692e71e2a39dc7508f5b1eca37e48348bc721ba4844ab38f8d240e50ac9a9900b0f320854b188e94a8cb532c4798593203a2ea4930946518c64a542c98c83203a004c7708d451ca62ea478792111d3e32a423e8f091e2a173c697942b2642587c70e88cf201638c47bb9207042a368c61b8b7306c24a9489b5465a146363caaf900b042a368ca328c112ae64a546ae8a73234a4a7c7eb8c0eaae73dfc70d833721021b7c7bb5465a52a363c4798f0f1d9e2da49088e9f195211f475d920d21ba0854b1891631d2a21fcadc8f7f12e23fca8eed4772a623a34748949529962f1c8ee90a31bb2315c90390050f8a4e2c3da882f22f246ac7a194652bca1dd47bb8c312906396431551dd98c63c3c78a94ef29962f1c73b8ea11eb632a423e92e71bfa3df48ee549598c63c3c78a88f32c514986654847d1e1e3c546a98d592146402c5618d2eaacf2f1c4178b5729f246948b18d692acd2fe663192951aba3c3c78a8ca908fa3aec75f92111e12173c5fc8beb097a49845fc84bd1e1e525436895732a623a3420194472a621b447468403097a3c3c22d94e51d9d511ea2385a129ca3b3aa23d295288e2fe4a4a95732a621b447468eff10163a44201880d1b5e2fac5dd8c5f1e1e48447848bb925ce173c94d939b1dbe39647bb8ddb23f256fc09b84771a5a37846f581790712469c8a791812406356c9168bcd0cda419484b82b11a02389c903902b199a512c32c811d184a406c74f51f99e1e3c247898ecf06be07a432290f4a4c33e548d78f792a8243747508ed7182e35549308e95077a0f2422d91f9299644846e7910317d63c3c78a8ea11dae116c1e48d55179a12f4ad292951e1e484474f95450ffe4c9c71d8c9918623482881ce79220638ecad28ecf1d3e0d7ca7290e32a66296c8f28d61214252a447e95e91eee48246c891fd224d448694a92611e1e3a548fc94cb08b62fac78a8ea11dae35545e68ca908fa3aec25e921121464644a898e3b220639e489092951846574c9f451219d3e1ffc8b18b5727d1440e6e683c91e1e490420194e51d9d47e622d8ca908fa3aec90684bd1e1e3c549a390a323f24a545f58f0f1e2a3a8476b8d55179a4844ad28e9f0ffe458c0bf9103190237347e651039c7632647d551f99cf22ef440194e51d9d4d1e6e79346a4c32fac7878f151d423b5c6aa8bcd1952) (q (ReplayFast.packedGroup 6 0x447e6318f09223e3e545fc8edf26952fe6631911f1f2a302c7878f151eba3c1c5fc8c8d195211f475d94cb11e63b449798d5b1aa654dc7af9477216e3f5c00995df1d294bce6318f0f223e3c1c78a8f5d29963e545fc8c8d25e651dc6c493cb181636546ae959d24a23f5c0bc858d12664a64abd8d7aaaaf36ac08a9386a5e7318c94a8f0f195211f475d8f1517f2323476888f325e64844368955718c6447c5fc8c8d1ebe54dc7878ca908fa3aec78a8ed111e64bcc78485cf1806028c0948f77261a398c009901d20fe402c6318f0f1e2a2fe4646911f1e0e39dc7508f5b1f2a3d7ca9b8ff7126647bc4e98d8b1b5e377c78485cf1c2e36acb028c631e1e3c545fc8c8d223e3c1c73b8ea11eb63e547af95371fee16340bc8d8b195211f475d8ed111e636546ae8f090b9e380c6e692991cd245ac77f8e631afe202c009901d1c2645840518f77185e3df28b0cc63223e3e547878f09272e3c545fc8c8d1e0e39dc7508f5b1fee46e4059858d22c205e44e98be924c6313c81e56059d2a17fc82e80a31eee376c9868def2b8e203283fcef10b263e2a601cc63223e3e547878f09272e3c545fc8c8d1e0e39dc7508f5b1ebe54dc7fb91b9016624cc8f789d31b1632a423e8ebb1da223cc82e85ff18063a548308dcd1c2641fc7345557a40e50fc85b920f002654c473190d8ab8f4a3c8a74f7d9c362dbc84b834f1fe54bce94a8c631e1e3c545fc8c8d223e3c1c73b8ea11eb63e547ae92111e123264a3b92f318c62fe4646911f1e0e3e5464c94771e1e3c5473b8ea11eb63d74654847d1efa3e2cae381151942402c6ac955718c635641fd8f0f1e2a2fe4646911f1e0e39dc7508f5b1f2a2f1cb028d3caaaf532ca6b8fcd2a6e3734aab8e94ab8f318c7be8f8b17f2323488f8f071f2a3c3c78a8e771d423d6c90c8f5d195211f478495c71aa63fdc9c1838911c23e5c805952f1b56532c4799386ab8f46d476f934aa5e7481c9cb832f2696532c7af92f32a6d3df66318bf9191a447c7838f95193251dc3688c83119e526ca1f8f7c9933326477d511f98c64a545fc8ca908fa3aec75f8f0f2422437490691dd1ef2447c6318ca908fa3aec90690dd191a3c3c7848f151772173c9cb95c72c3e4864ad6832f274605e41c4917922f6480c7a1944f1e4e171c0a69141188a30cc7a291a72c6a318c7878f09272e0e249018c33234e302c6ca8d5d195211f475d8ebf0d363c8c1ac82d91d9e304c5b48bc1177e4c8c9308ec720160c7c9e8563591aa39647bb8ecf0c8a58d28a0cf09272e0cbc9d18389240646e40bc89ed25ce3cec39284772282389c7f68e2311aa30c4a084fed829a3c3cb1a8ecea23f481c88f92951e1e48449038fed1ec64a547879211240e3fb47118be91e12173c7bb95491b1a565c6698e9f1862562c67d92db0b9e3c247bb8d9b2a920e242c6951b25de40d48b089ab24c94b6e92889ed25b5565e7878ecea23f39e4ad2929517d22eec78792111e122ee497385cf1d3e1ffc88f8f772a9251a46c68d9b1862565c94f925113da441a88fd2951e1e484474f88cf19061ffc78492331dbe30c488f84772b1623546b79614a23f318c3ff92331e1e3c2476f95971df630c45f48bbb1e2a32a423e8ebb1d7e1a6c7918eab24362ee497385cf19f63c4c71883391b3e4a7c952882f220e027c742911f1fee3c7c90c94871c2656bc7e694452a69565e61892e702f20e24901903511aa367c23b8f3aa23f27b49288ff71afa39f41bb94389ec71b7c7674fed9462233c6418c8d17d23c3c7848f150b9e3b7c7f68f6324323d6c71e89ed223e3c3c78a8be91906233c7b192191c7a32347ad8f091dbe28c4654847d0b9e389423b88271e263c9c76782c7029a28445b490c503760b2c8048e53239e1a047668ae71a12191486794cb1cba3ddc70d852527363964a8d9258a23f58ec7bb857b223e0e247cb95971cfa54bca65908106be3b3aacbc57b1bba565a88fc9ed1fee494473e8d7d2b2d3d8e6318a311fda3c3c7848edf195211f475d8ebf0d36173c7508f6318c63a847878f091dbe36546ae8bbb195211f475d8ebf0d363c8c7558f1517724b9c0a2844913da3a248c092b125b60f2488f93e1178e3b1ca4a94ca9ec73d8c7128477104e3c4c7938ecf058e05345088b69218a0b2c80491cf0d022b9c6848645219e3a247bb8e1b26c23964a8d4f6398c63c2476f8ca908fa3aec75f869b1e46173cb1d8f771ec64c4474896429ec73b1c6c493e11ec53fb694a8f0f24223c242e78c15186630c47188fed1d3d590e27d8a311e1e15ec78c8eceac773c2476f8d8d1cb23d8e9288f6311a94f469e88e8ca34f318c6058ca908fa3aec75f869b1e46388ca9888d51d8e0b646c48fa09fdb1c6c6f88fed102558d663192951e1e32a423e8ebb1d7e1a6c79192111e12173c6698b690bf23a7c87a8c311d2223549f08e591d8e4c447bb561f98c6571c7878f09272e32a423e8ebb241a320c86e8be91e2a173c71e961f0b522f1c5f49635234e1f149c551a78b522f1c5f496351e124e5c5dd8bb925ce45a42c6925714de1f14819561fa99623cc2c98ecd0026394c6a28ee12c3e004c77088031cb632a423e8ebb241a164c4798f0f1e124e5c86e8bbb17724b9c6a98d8b034242b40bc83891266469c8bc917b2302480c8f78f4313da513c793814d2c76) (ReplayFast.packedGroup 6 0x4774654847d1d763c242e78bcd2a260274a6691ed241a445470e80e11c6233d49ed929523ba354c7879211014655c4ad28c68a7b73ddc6eb8d2b286a4f6a885d31f2216532c52791eca7cb34c473e9155179a4864a658ea110b251fc7d7806b0f8a40e27cbd069241a3c1c7ae95371cee532c6c78ea1178e53e4a6a8f5aa8ff318c88f81b723ba32a423e8ebb1d7e1a6c78485cf1fae3a2422d91711eee4824a0851718792447c6e58f0f1a5649345d08ffb214223f476751dd98c64a5488f8f0f195211f475d8ebf0d363c8c9088f091e2a173c8ee8c8d17d645c46be8dd51ba6375c7638f7724323b5c71e8e7d1aaa51fca6591911f2e318ca3f8ca908fa3aec88f91711ba638ec73b8f07241a43746ea91dd036e51f4925800b0ff60fd472b91d123b228b49f24f97a40e028c7cb905ea8fb51f4784547f98c64a54654847d1d763c3c88f91711ba638ec73b8f07241a47740db84bd24223c24a3f8c630b9e3c3c784911f22e2375c7bb8ca908fa3aec6e991dd17d63c5475f869b1e463b1c76b8bcd1baa486473e809d277a46a2a3fd2072b1e086472b947ea2e3318c94a91dd191a447c7878ca908fa3aec75f869b1e4648448b89207240a411404e8d4b29bd41166318f0f208a477488f8f15195211f475d8ebf0d363c8c73e8d4b24314816902800b1dfe540c631920507ea463c0058e570ff64f5c7879171208a47745f58ca908fa3aec75f869b1e463c547638e3b24323b5c71e8e7d252a3c3c6aa8bcd1f124844903936f29963e5c9138b691d9d489e94a8c631e1e39dc78390dd2422481c88f81b7097a32a423e8ebb1d7e1a6c78485cf244e364c6c28f771d1234ac22d8ffd21da0d3c0a08e1f1fe63d149218b6f19ea547ca1a8e791c3a416a913d0dd08fa3aec82f922721862b347f98dfb1cf2242c8714f97979a1b6c7cb87c52071481688f91dd036e3e3a8d4cd930146354c72c905f14e61b6c8d591a9240a353c9978fd3213a366c93353d798c63c3c88f91dd17d632a423e8ebb1e2a48347838e7728ee3a847dc517198c6447c8ee81b71a86002c77f9171223e47740db8d431cae28b400591d91dfe47447c483f50ff6411425e8ca908fa3aec86e920d2b1e4f943689240a2e33c1ca3b86d124814f966318ca9223e47740db84bd26723fcc5f58c8d1e1e11f475d8ebf0d363c8c7848f150b9e3b1c71d92191dae38f473e8bcd1aaa532c8c893e5233237ec22d8e891b0a489c26986db10fe45c47cb916527ae429c70e887d14de43346938d2b112e3dda9f2d11f1e12173c2b4815b1e8a331c67a85210b6a50d49f28f770db65712822cc63252a447c8ee81b7097a2fac7878ca908fa3aec75f869b1e4648447848f151ea63d848088ec71c76002c5d083f524323b5c73b8f891a8a38f45e68f07241a4f5490385691e26437470f847d1d7655e4ac7933902b639e4a658ff31e4e0a5ca61834d122a05bc82253d59e1e3c5490c8e3d17d63b5c5e693d5252a32a423e8ebb241a437488f9011174235140058f8907ea3d8470f81b7097a3c3c9088f09294a3c4c62a85db240e55e4ac7933902b639e4a658ff31e4e0a5ca61834d122a41129eacca908fa3aec90690dd27aa2fac7878f151dae35545e692191c7a447c8088ba11a8a3d8470f81b7195211f4aa68f4b29964f0480590051c360dc47e19056a7ab39e488f90111742351465493d517d63c3c78a8ed7179a486471e911f1ec2387c654847d281a319ca658da9200a402c1b8905aa08b573c82254a5a52a3c3c9088f090b9e33dc2b48e310876481a8eecc63252a447c7878ca908fa3aec75f869b1e4648447848f1525ce173c8ee8f0721ba4834a52911f1ba61b446498eff2481324e6318c5d18be4394654847d1d764774783920d223e40bc7318ba1198236bc6418dd319263e3c7b985d329d952969348ec71c76320c90c8f5b1c7a51ec90394a518c632a423e8ebb241a320c86e911f1c0e3afc34d8f0f1e123c5497385cf1bfa354caae811911e62fe44798ca908fa3aec9068c8300163e2485b4bf9a87a2fe47448dbf1afa375c2ff88f11eee028c82e84d310fe47bc8b9960b22be23b479387c121762ea4aaf928d201638742508d9d20aa38c45ec8b7326692fe663181191aa6447c654847d1d763afc34d8f090b9e3f447c78f731c5634ac7028e8b1e263ddc6c285ff0e4a11dc58380a317f24172a52ce7d1baa369c9a587fb1742557c990928d1a8a402c7188e1d25a23684a5287751cf242cc2878aaf290630cc74354a598c632a423e8ebb241a4d2c88f8dd5174235149688e1b1906369c3fd928d1c3a173c78493211c624374aaf900b1d7e1a6c7bb8b73294a361cabe8e88a94b3684a52534b98c64a546d3911f1baa32a423e8ebb1d7e1a6c78792111e12173ca1e900d1a9a3e3c7448e2b1a563d1478985d31eee396423b8b072a4e361cb098db11d3d51ee6318e3d1906447c7038f0f195211f47848f1525ce233cadd8e7d2aba23cc1c690bb175208649468e571b7e51ec7e855bba23e3c246ea8da72b764a342df87fb1e8a16d47e84bf9a056134a8eed11f1e1e3c5473b94771d42374c9878f5b23ba560c5f08bf9101a3bfc4ad800b26964804a97806b23de3e8c74a82c31a854d2e631930f223e374c6d78cc11e1254dc6d3900d1a9a55f47a2928f19fe453a5fcd477205e)))) (q (q (ReplayFast.packedGroup 6 0x3c54654847d1d7653e494a8c632aaa465c88f8f0f2422520c903947d23ba381c62f8c5d195211f478a92e706da41a480687fb2296320cadd54f9a41a3c1c7ae8cd52a5239dca658ea1178e3b5c5fd94f91b1e360ca9b8e951b4e545aaaad29518c6465c88f8f0f2422520c903947d23ba381c62f8c5d195211f478a92e72aaa51ec94a9555223e3c3c9089483240e51f48ee84bd036e492c1fa8e57145a3cec8ea8d531b1e3eac8fe86db28fe4a548ee91d5223e3c3c9089483240e51f40db924b00163cec7d5817f1aa62fac7f88bcd22c638248ec91d12aaa5004784547fa3324d6c6fd8e1b213d51ee834900d0ff6452c64188cf2b75475663192951e1e484478a8ca908fa3aec75f869b1e463aac90d91d5191a34c45e68d5528f639f490c8ea128fe05fc8b190dd2b4a4a5463191971e1e3c54654847d1d763afc34d8f231d56486c8ea9155191a34c45e68d5528f6532c73e92191d4251fc0bf91631c123ebc035911f2422520c903947d036e492c72b8a2d001647648e890dd2aaa189499690ccab4b402c10a95a51d3d50062b4815b1e8a331ca0051d5a52a447c78792112906481ca3e81b724962e846a2800b23b247548e88f2d0ff655547848f612af25052a3dd29518c655548cb911f1e1e4844a41920728fa47747848f151e0e3d7473b94cb1d4251ec64681b722ca537c925951300161fec79690a323a247548ec94151ec151ee94a8c631e1e3c547838e771d4248649089483240e51ec66a54158ad2056c7a28cc70a4233d47869415252633846f25555a52a318c8cb911f1e1e4844a41920728fa4774654847d1d763c549068f071eba39dca658ea1178e55549f091dcaaab3db466a95291eb655548ee8bbb17724b9c9768faaaaab428c6ea900d174235149688925241e55547424f6da52a318c8cb8f0f1e2a32a423e8ebb241a3d74a658bc71e0e39dc75091dd1f164844a419207223e32348b294df241e544caaa90a329863db47b051b7836e492a79dd3e123b9459694a8c631e1e3c1c73b8ea1232e3c547ae94cb223e4844a41920728fa477464681b729be492ca898ba121463514abc5197a3ba4f8494a8c631e1e32a423e8ebb232e48349089483240e447c479947d1e2a459466a81b72496002c7c490b918c64a5465491971f163c3c9089483240e447c78a847d1d7648348b28cd5036e23cca3e924b07ea4ce47f98f071c2603d413f920f1e4e0a5c79d91dd1f5610d48db4f3ba146413e7b089ef278146de8db8479209d45964798c7f216e4a5463f8f0f2422520c903911f28fa3c245d482191cae3f449258dbf0b7e4a341958f44a32f4a5478792112906481c88f88f328fa317c62e8f0919020e3485d88030432395c7e8924b1b7a36fc2df81b70ba63d14a939196a9074774654847d1d763c3c78a94831f5e45949f091dca93b39dc7508ed6a90747749f091dd195211f475d8f0f1e2a459404f92e7145e05fca41949d1e7611dc46a8c31282145967d5959922ca48348b88d2f24323a8463191dd2b323c3c654847d1d763c547cb94e31da2447c75f869b28763a22697cc631e1e32a423e8ebb1e2a3e5ca718ed111e637e488f8f091cfa34bc250954b0b7e3d128b8cc631e1e32a423e8ebb1e2a3e5ca718ed111e6447c75f869b1e463aac987930b1d423a2caa5516598c6538c88f8f0f1e2a3c1c66a95371d2a369ca8b54e3a3ba3c3c78a92e729c64f848b28e7d24323a848b88a2f02fe3ebca41949d22de027c23b88d5186250428b8cc6323ba447c7848ca908fa3aec9f081b71d7e1a6c2e795991d12116c8b8948f1eed45968ee93e117d64b9c6a98d8f1f5628bc0bf8faf23fa3fc4a41809f0db62f3404e8f1f20be03548b254e398c6447c0db8beb1f2e23cc7878f15195211f475d85a12022503463393c12a960fd49068f8b1b52386c5e98f07201639dc7508ed706e2538c90794e51d9d3e5e63191dd223e3c3c78485cf1f2e47b42d093e51b22360c7bb93af18c6447c2e78f0923ba4f946c88f771b063e5c8f685a1036e3754654847d1d763afc34d93d51d4245c474453af9e0e3a541e48ffd11fa3b3a9f2d2951f2e447c8f690111e1e3c549f293af269633ec2ed8e3d24320fd42d084bd242255fc7d7809f08ee235461895a51d3d55fe8ee8e011e1e4954abf94e51d9d4d2e9f091dca7cb47b45f58c8d23ba532c5e394f927ca537c7f8947f1d414ebe2e78f091c6247749f0925502fe3ebca4e51ed98c63e5c8ee8f0f195211f475d8ebf0d363c8c7558f091e2a173c8f68e3d1eba4ebc90c920d1d424d2c3fd93211e8a38c49f0910b24aa47749f0817f1f5e52728f6cf9723ba2eec5dc92e729962f1c8f68ea126764a545e391dd1e1e4844a7c8d6d2acd4ceea6a933b18c6447c8ee8ca908fa3aec75f869b1e12173c6c88d831eee3a2c744879922e14cee9f291691fe24cec92983bb298147b694a8bc723ba3c3c78a92111eb640149f694f91ada559a885cc6323ba447c654847d1d763afc34d8f090b9e36446c18f771d120f243cc81411ff94f965e388590f8a40e2ab3d5a52ace3a7a7cbcc6323ba447c7038ca908fa3aec7878f1525ce3e5c6318f0f1e2a32a423e8ebb1d7e1a6c7918eab243632349f28c6317d632348ee8bbb1e1e32a423e8ebb1d7e1a6c7918eab1e2a2ee4973910b18c6354c88f81b717d6) (q (ReplayFast.packedGroup 6 0x477688f8c3519f611dc2e78f091f363ddc36c88d5159250446cd8417252d3e6e7878cfb223e30d47cd91dd08ee32a423e8ebb1d7e484478a8deb25fa3a7c77b8e2b1a560ac446a8f95235e3de49038733013e46ac86e8ea11c76428c5dd86cd23e2354c5e78f711cf23a8c956911120553bde8ee8cfb223e30d47cd8e9f25fa3bdc8ee8f0f19f6447c61a8f9b1d3e4bf46f592111ec65334704937f08ee447c61a8f0f24223c545dc92e71c3615ec751920721ba1b34a40949f1e0e1ccc8518bbb17863dfc8c0905ea6ff41944058417204233c491254cd9ec637ac88f8c351e1e33ec9088f15299a376c7ba90650af63a8c90390dd0d9a52047838ac921462f3c6a99162a99b3d8c6f58f0f19f611dc88f8c35195211f475d8ebf0d363c8c78a8ec71c76486473b91af179e39f47838dd721ba53346788ea320ca4dfcab4860b029a1c6c9498f271c3a27d425592eb1a7d53367878e3b1cee3c1c86e8ca908fa11dc88f8c3524223b3c810835f26fe386c2bd866d240e402c36694811cde457c5644ef7a42a4412815cc2f1e1e3c5476b8ae10e4a3dd48158e27212d4ab65dc92e7023246027b8c60529072b3482552159bd630bc90a90651c36520c67d911f186a32a423e8ebb1cf221cc3028d3f013e47c482554839f2a48f477f800b27e148564058eff185e4c42882d11f186a3c3c654847d1d763afc34d8f231e2a3b1c71d92191cee2f3c73e8f071aa639e443986051a7e46ac8824e9f995211f475d8dd71bb646bc71d5181813a46027bac80b1dfe3c3c7ba8ece9d47447c61a8ca908fa3c3c9088e1b0af619b43d4920720163fcc2ed86cd290215d408892031d454dfe6a98dd7223e2f3c7b18c3520ca202c76991bb0d56149c70990749ec73c3c7b152fd9e1e33ec88f8c351f364774654847d1d764bf494a937f185e38ec8d78f631ecd4dfe8ee92fd252a37746f58cfb223e30d47cd8ca908fa3aec9bf8ddd1bd63c3c67d911f186a3e6c654847d1d761dd4832880b000e3bfc7968ecf26d638ec80691aea6ff4dfc88f8c351e1e33ec654847d1d76484473b91af1e0e437473c88731a7e480c1a08e9f1c360ddc02f8169240e3fcc80585db022248529bfce3b26e23e5473c88731a7e027c8f88bd71dfe202c9bf90649ecf3c3c654847d1d763afc34d8e3b1cee3c1c78a8ddd223e30d473c88731a7e027c8f8900d174235147b3911f195211f475d8e7910e64dfa7b3cfc125a249a29bfce1b26fd4dc6806800b1dfe48f29bfcca908fa3aec8258e789d3f37746f59065000e3cb48064f9b826e3e6a94ad29518c638246ee8deb223e32a423e8ebb1e1e484420b86051d3e33c49bf9569185e1f5c71d8e7926e1578e63195e2ac53318cb14555d98c6557266acc6319a93f267e49294aa87318caa15007a00e4a52aa0cc632a8146be63191aea0d3318c83453df98c64f7a7aecc631eb9577663195dcabc3318caf055e598c65792a94cc632a5154de6319536a5c3318c9704f4f9e9e4a527f2cc631fc9481e90392949d7f318c75f50f398c643ca7b7cc631edd45466319150a3c3318c8f04cd998c63362810ce9f25293fbe6318feea56f318c60f8c19256e3f92783cc631e0d3e566318f94a6ff447c654847d0eea05a47ef52fd98c64a546f591dd1e1e33ec23b911f186a32a423e8ebb242238ac69582b11a06340446a92070e662b2404f86ab22b646e46968f95235e43747508e3b185e4bf494a911f179e30bc6f58ca908fa3c3c9089451201605a49bf8e9f082e4a946bc91baa5fb4bf470484170c0a4c5474f8e791b52408297ed11f22f21b346fe8c35223e2f3c7878f15243246cc8dd86ad25fa3d9ca6f8bcb23694dfe6d4937f0116280484951dda52a318c2e78f0f1e1233ec8ee8f7708ee447c61a8ca908fa3aec90894831ee24a542e78f0f1e1233ec8ee8f7708ee447c61a921125ce0ac490386cd255a49aa7b8cf7108ee447c61a92e70d9a4ab492a4f71a40e0ddc7b8809f1f5e49527b8c52711aa384c0de89f510e63b7c62e8c5f1ee23bdcade800b0ff62e847c4914b1a8a5434a6695791cf1520e94a85cf1e1e3c2467d91dd1eee11dc88f8c352422520c29386cd240e0ac494a8f0f2422447c61a8cfb08ee520c29386cd240e3c2443981bd1c26173c8ee8f77179e49540bf94511cce354c8b184172821399e6318f0f1e2a32a423e8ebb1d7e1a6c7918eab2436428c8aa8f072996437473c900b0af6273c84386811f1254327b8cc63223e32a423e8ebb1f2a3dc47338e78a907027c7d79254a3bb11dc88f8c350db2235404f8faf24a9447e94a8c631e1e48447848ca90b9e447c8ee9483240e51f4aaa9197097a06dc7b6924b14620db43fd8ba107ea395c7fd91c5267228b49f095bb1e7633ec67a947b08ee50d46e08df11be63ddc7678e9f21a6364436c961316d24d6c7138b070eda32948508e951fe643747834f3ba3ba465c9f08beb1e12173c7188d9718663cec04f8cc31f5e090c9364f3ba52a3c3caaa92112906481c8cb85cf1e1238c46198f450ad247749f0911f28fa06dc9258f2d1c263c7c29387d31c4a3ddc87f86451d9d51ee67a9292ab774a5488f8f0f2422520c903919728fa06dc9258ba11a8a1fecaaa8f6d06da3c246ea8f610b4215a44f78f45211633d4a7ccdc72525465e63195551c26465c78791dd223e) (ReplayFast.packedGroup 6 0x46e49b092992a6e3654654847d1d763afc34d8f231d563c2478a92e724a234b48b58e051e2645bc6bf945d18a14c1e9d1930722d158ee25595bb8a4251ea819d5371aba447c61a8d95179e3ecc5dd8bb925ce06f481984a50a4a45a2819d1b9236640cc32792569e3f3c7c88f9637186a3c3c654847d1d763afc34d8f231e123c542e795bb2b7e04dc23b963b11aa04747bb8e2327c2384c0de8bef1bd64d3c7638e3b243239dc71e8f072996437473c8f270af642649878c65194d56ee88f95bb082e5042addd53725ce45bc78f911f2c6e56ec2e78f0f1e1239647bb8bef27c2388c973916f1e26447c5e78bbb1772456476e8c3522b632a423e8ebb1d7e1a6c7918f1528223b3c613864522ce387437984f122d22fac5ee85cf1e1239647bb864517de4f84711911f186a32a423e8e2503ce1ab4785943717de15ec7ba8f82a86f3bc4793900b12da259450880c7103e473c13c90ce9e172fbc654847d1d7651dc78390dd1cf23c9c805857b14620d7c508937d1e1650da5eec11d037a2f746ed936b1dfe202c8338f831bde15ec9984bdd9d8e49a4a3b92191e0e38f486e94cb1e4e2f74805539b995211f4784911f0b9e35fc6f78deb201638c42789166a69f32a423e8ebb1e1e3c546ed8c951cf23bc47ae8f2729960d1c9a790b8992b376c5f7857b1eea41925f3cbef195211f475d8e3b1cee3c1c86e8e791e4e15ec0a68a1120ea3c2c8464bdd868e555aaddd11f186a54dca088d9f252d54de6058ca908fa3aec78792111e12447c2e78ac92a6e30d476f8f1f2b76447c5648f091dbe58dc61a8bdd177616345dc92e728361b34a408be70c5644bca088bcf102e1dec614876f1dba16aaaddd20717de56ec7118f63185e235473c84771e0e504467d9477082e38c46c48fa115e23252addc58d1e1e3c2476f936115923c7ca9b8bdd1e2a32a423e8ebb1d7e1a6c7918eab24364844add8beb1fee27b4a0d93a30a4a548c92892071b124e6c654847d1d763c3c78a837728b2001c75992d119aa39e47878ca908fa3aec75f869b1e463aac78a92692ac231e407a8bd71c8a42e29cdcd311cfa45549cd921929960f2476388f318fe3e1aaddc58d1e1e3c2476f911f195211f475d8ebf0d363c8c7558bdd17763c545dc92e717ce441c6ae8bcf2b762b247878f1f195211f475d8bdd1e2a3b5c7508e771e0e39e475f869b1e46447c7848edf2c6e4374793858d26c23a245e78d5d17722eec973910717ce1e64b1795d51f7a4942addd2d91b1658bc9284bef9e120ce41588f44a8b33c3ca2c8eceaa6f2f745dd858d223e2ee4973954913da2f9c8838d5d179e58baa91cca908fa3aec75f869b1e1e3c546ee8dd12a4556be654847d1d760ddc2bd95af1cf254dab17cd95223e4b9c09b81452c5e44baaa4cf090b9e3ddcaa4960e97bb3c2476f8bdca8b30ddc784935128b23e0a5eecbe917ba2b242c68d951e1e32a423e8ebb1d7e1a6c7918eab24223c2478a911f0b9e4d84a309207260e2b1c5f98bef2b7649446968e0519f63c4c7188c852b762fbc5f98bdd1b2a3c2488f85cf28ba3ddc6cc945f254246fc6af9410990b4c3c9858c8517ba447c6cc945f254246fc6af9410990b3ddc19c8377190a32a423e8ebb1d7e1a6c7008c2f2ad532166428c051d46367ca084ea3a8be4a848df545d8ad22fbc5f984a517b632a423e8ebb1d7e1a6ca2e8ea11cee3a247838ea31ba230bc86e81410672447c61d8ca908fa3aec8cb90671f0635fc6f7857b1d0e402c73c81fb155e3db2a2ecf0f1e2a48649ac8e3d06ee532c2d0945c9d470ce42b484a5158e2f6c7038f0f1e2a32a423e8ebb1d7e1a6c7918eab243605047518ea11d8e39dc7839555195211f475d8377193239e47b1957925d63e0aaaad5af22aa39e4a65857b01ea31948464ea39e1e3c5490c93591c7a0ddc4a494cb28bb1514a2e8fc0ab772fbc5f984a5158e2fa45ed8ca908fa3aec75f869b1e1e3c2478a911f0b9e35bc6be8d8d1b123ddcadd85cf1e1e3c246c68f771b1235f45638bdb195211f475d8ebf0d363c8c7558f15223e33ec6f582b1186a58dc78f847711aa04747118e1318a2399c7508e771e0e437473c8f271d46056c8329555211956ee7a28e3118763a1c0fd8aaf2b7648647ad93591c7a15a41bb94cb0a8a3f04aeb85a114b638ec8cc8b591d1156ee19c8f0f195211f475d8ebf0d363c8c7558f151d423b1c73b8e89185e3c1c0a095bb10163bfc8cb8bd7261556ee86e8ca908fa3aec88f90671f0637bc2bd900b1eda39e28cbcb59000e46840e091969edb0fecb04519788b64282aaad1e91459399e2e78f091b1a3ddc6be935906ee41947e092eb9d66001aa33cec728cd4c1e784911f0b9e496492b9307026e33ec7185461a23e4b9c58582a528c1460640180131e9a3514ad04f1f9e12447c43992331dbe3c7a5e1c8f318fe42da73ad11f1cea5042a4fcddb26d54dfe6eb936ca8d351a488f8c351fea2b24a088f7198723dc2629d09d18a6414aa66cda719a956be7068f0f195211f475d8ebf1e2a39f485192192b5e3de2888cdf3139e4a4a956cca908fa3aec75f869b1e1e3c546ea8dcb2a453bde67d85cf1e123e6c7bb911f186a11dc36c88d515923bdca084f719b3647c60f99296a35743747838f951d2a0704a3e8dd31fa2002c77f92b89def366c97ec417252d))) (q (q (ReplayFast.packedGroup 6 0x481c5f7911f2a6e2f3c654847d1d7646bc7508f951d7e3de478a8ef726e239e42bd91f11b1e51348514f759e8a3dd47879537195211f475d91af1d423e5475f8f7924224e5c9038f151016001c7698d831dd654dc4058eff195211f475d91af1cea3a7c71d8c2f24793bae73c857b1ec647c4775911f179e3c4c61a8fab1aa63ebc8b1809f1c1218ac7098f929dd7428c6ee8eb3223e2f3ca264f759eea3c3c9089397240e2fbc2bd8f631f0619147674f759cf239d474f8e3b185e419c3228ece9b073e54654847d1d76457e9f0923322bd5136a2692d1261d56fe7cd8f0f2a6e3e5486e903324224e5c9038bef195211f475d8eb726e239e42bd8f6320c93ade5f78ca908fa3aec71192331d6e41927cdd5371afa3a7c9f08f9a9e273c3c9089397240e54dc654847d1d763c242e78e2b1e2656fc36c8f771bd6360c71193e124663a7c94a91af1f2a38ec73c857b1eea41926c1c5cf1e123c4c36c8f772b7e38ac88f8ef71ada360c7069371242a3bac8824d839e2656fc77b85cf1e1e3c2436c8f771c5648449cb92072a6e32a423e8ebb1b0651648ae915f1f294a56a9b8e9f1bd632a423e911f22ba4194a289330a20b56fc88292951ecd48567068ef71afa54dc90a53719c1a3bdc6b68d7d2a6e32a423e8ebb223e46bc77592151c75457e8f88e78a8b32ffcadf8ef71afa37aca9b945920ca15ec90a9104a2bb001c79695bc9b0735f47158ca908fa3aec7878f151b06363ca808e791e0e3e54851916926a23b3aa80cdeb1c5632a423e8ebb1d7e3c3c78a911f193615ec83280071d6645a47bc8e9521461e6480a5169800e3cb47e84f139c563c3c9089397240e54dc784911f25ce173c789916f189a1f4c7bb9169282254047878ecf0c8a50448ae915f195211f475d8e2327c230a49b88e790af6480c7c153719d3e3c3c654847d1e2a3c1c7ca947726e248f48518eff1aa6202c99b93311f05540620b9500a407001c8f894619e5a4dfa8f8cca908fa3aec8d78f751c752ffe654847d1d762ffa998c57b103e4cc28b4d2e722de447c919941103e654029cbd2e7272e176c21d916ea72f447c61a8f090b9e4e5c3b78e3122d248cc77b8d6f23e250428b4d11f0d9a4e5c973876f22de2ee45dd8b0b22d211dc61a94810e665184392920315c244f4713834122fe173c7848e310aea456c8ac9537195211f475d91b30232418470d80a316de3ddc6f591dd17722eec973911f161645a408c86cd0ede45bc61a94810e6651846b58d690f263ecc4819498a3bb477471193e11d3e50448029097185217fc909960b20163fcc76e86ad263634ac8d78f951d4238ec8158e78a42743747788f071eea51da802ce27130546ce88f86cd17722eec9739397161645a461a876f22de520435591b328c240145dd8bb925ce484c9c5500597d6173c7848e311bc215d470e9537195211f475d900521ba39e48058df325e1401688f86cd25ce3c3c3b7916f17722eec5859169186a5204a3086ab23662fac70e8f151e0e335473b8ea1243240148da52f19e1e3c54654847d1d763afc34d8f231d56486c9789561299636ac8aa95411baa287c7a59439036232d4a8b95c6a5e332a423e8ebb1d7e3c3c78a92f118be31747878f15195211f475d8ebf0d363c8c755921b270e34c48a58dd503623d2a978d1af1ef23a84978921923694e1e6d588f3270d4016802938aa8c32f3c88f5397a23e2f3c88f8c35272e50442e78f091c62518477b8d6f082e4a5aa30d11f0d9a30d4a08915b18523b8c2555397a23e30d48b38d9f28212ffe7b18c2f1cf238ec7838e76a07b40f45ff90589dbf41946849096aa6f3c2488f92e72a6e3b7c9cb9461071246e49018c350d9a5204315916f2822309cb1654619e123b7c9cb953717762ee4973941b28c245a276fcf0f2422481c7848edf1e3d513675990dd195211f475d85a12af2422c73c8da928994c1e888860aa06745748af8ca908fa3c2488f85cf1bde37ac8058e31001e3564b04545d865649faaa4d15d22be3cc42ea8bd921a93c7ea9b8f09223e2ee497385cf186a3c7c355920323725524a2e8f1f0d5646e49b0911f186a54dc6ca8e071e1e32a423e8ebb1d7e1a6c7918f151aba2f3c8198fb3260e302c6c493e120624942983cec71c764c1c90c8e8917b63fdc71e8d331cfa37443cc95af2996369c8458c5112b54c1e78f86ab23722eec9838bb92a6e4b9c8b48d551aba3654a2e873326c24a648b58bb917764b9c8b48bf31aaa447c5e78bef186a32a423e8ebb1d7e1a6c7918f090b9e35bc6c491671d8e38c49ac9295237545ae696916b22de367ca0855499eee5524ae489ed22de366489a86f3177645a2628cf8917854c1ea9b8bb925ce4c1aa2ecf1f0d5646e4a9b8bb925ce2eec9838f1f0d5640cc6ae8bbb185e376c70091b926c2447c61a95371e122ee497385cf28ba317c62e8c2f1bb62fbc5f58ff718a20ddca2c80071d664b4464e4c519e1e3c54654847d1d763afc34d8f231d56486c9859155299631fc7e6545da2d235545f9945d1ade31448b38e1313ea21cc7188deb269d31467878f15195211f475d8ebf0d363c8c7558bbb17724b9c8b48ac717e6447c5e78c2f1bb638045f7915b1e12173c6b791671c6237ac64a8c511cce3a8473b8e891e0e070473c923f0c0a58ec406545d958e2fbc3998f0f0d56) (ReplayFast.packedGroup 6 0x37546d38c8f1bbe36bc3688e6d2a2e20342018eff2536002c8a78fd11a9a33fc8a94cfb919e320c75d8ebf251a06c467d90dd2016098c9688dd91baa3de4a3b4f7798c232347ad8bc7106a3e3267dcf951e0e5444a3b517999d6419a93ec08b24f939066e9936d1c824daa9cbc9cf1bd142061af9080a23f3c2488f85cf186a4e5c564917919f63ddc787917919f611dc9cb8ac902fe447c61a9537195211f475d92111bd63e6c9f08d3f11aa1b344398e2b240e4a2c73c8c9b0af641948f88fab2b3254028f8d53722ba47c2945d11f22f233ec61a939715924f8469f847711aa38ac0de8e131f3654dc9454f779eee39647fa53e1a2f23e6c6f58f0f19f654dc9088e2327c248cc71585db240e360c75b8f071f2a51dc91e8eff00164fc2919d23327c2388c8bc8f9b1bd63c3c67d8477272e2b2488f8c35242258dc08e960d1c2606f49038d831d6e3c1c9a794769b0754dc8ae8d82a2f3447c61a8f0f24223c242e78e3122f213c46d08e870fa6396489c4e879eee3a1c7878f091e8a4e5c0bf95371e2a2fbc944916f25122fbc7848f45272e2b2488f8c352a6e32a423e8ebb21ba39e42bd8f631fd6384c5b18f27104e149c89b800728c2360a7f5cca908fa3aec9448e791ec615ec86e8bef1e123d149cb8ac9223e30d4a9b8feb195211f475d92891cf23d8c2bd8bef1e1e3c247a28bff1e123d14508857b17de47a4516908c97ff3e0c3228ece9fd73c9c4fa88270a4e44dc0038d831e5a4dfa8b7cf071f2a375c7e88ba11a8a45bc9f08fab2b32428c74a837714c23fac9688cd4a2df375c5f78bff22dd3a1e903843b227244cc743941122e62abc6148d592c1144de5f78f0f226e3e0a944c5cf1e1238c48bc8da1223e13c461a9233153a5044944903522e61c4c6ac9336a2f3173c7878f091c623d149cb8ac9223e30d49088bb922f238ac21d8c49189a1f4c9038f771de238ac654847d1e1e388c9199331237a54dc9f08e9f000e360c796936c9de33bc44398527104e50440f992a5167e160476e8bcf0b553bc69cb8ac9223e30d4a9b8ef10a4e384c4fa8be7223e4e5c5648c351de2149c4fa81bd1c2632a423e933102fe54dc75d8fab2b32548c94590dd1cf2402c7938f631bde284483291e9145a42325f3cbff1d3e2f9c9568ca908fa3aec86e8e79201637bc64a52ada2de3e528bcc5cf1e1238c489c911f272e2b24b1b85cf1e1e3c247188f45186a54dc9088bb922f24f842e78f091cb23ddc74f8ca908fa4ab42e78f091cb23ddc5f793e11c4632a423e916f21ba402c6f78eb7000e3cb49b652ad9f2a360c86e8eb71bde402a8bcd2070d9a1dbca088d9f185244cc743917908d23b745e785aaa5173c3c78a8f951eba532c7e88e432a193bc6654847d26624e5c0bf911f186a54dc7878e25104e504476786451de2202c00391e923b240247968a2d251654dc654847d1d763d8c5ff8e791f5656647838f95255a3a545309246a5174a2c75d90dd1cf2402c7938a1116c6280c865937d18f94a2e7ca8dd722de447c5e784171a413bc6a9b8ca908fa3aec7c18f6317fe3bc473c8fab2b32402c7ca92ad1bde33928decf83226f191476751399b2e4e5c564911f186a18ac46a94111abe367c7ba9139226e4a943fb835923793dd66af8c350c563dd42148997251545be783916ea72f3c3c9088f090b9e4e5c9038f13206651f47d78e2327c248cc72c8f771bae4a5ca3e9294a52f3d1494b85cf1e1239647bb8dd728fa447c61a90dd27363adc0038f2d26d94a5e783916e9f5f3c3c9089397240e40cc78485cf1f5e3ddc94b8e3125ce45a4a28911ea2d332a423e93311bd6375ca3e8f0f22d23394767516fa8ee48f477f800b27e14b9e9738f0f252e45bc2e78f091c623ebc7bb9211272e481c819947d1c1a485473a9104a52f4a5c6cf9410a52f447c61a9411082e4a5a7d7cf0f24224e5c903903328fa3c4c88f8c352a6e32a423e8f090b9e3ebc7879211272e481c8199537195211f475d8ebf0d363c8c7848f1525ce173c77b911f1b3230d4a088417252d3bde718916f1dee51a46b78d931b22361c92f8e1d28fa447c61a8ca908fa3c3c90893f10ff646ac7d99293222237c4805902106464a5a92fcec71c76486473b8e891cfa3c1c3cc8e79124a497a7d7cfaf1c623bdc6b78d6d1b0e459c9f887fb23563ecc888900b001e55228b3cf0f195211f475d8ebf0d363c8c78a92e71ade364c6c88d8722ce3b1c71d916f243239dc74494691cfa3c1c3cc8e79124a497a7d7cd9922cd3ece7879211223e33c48108417252d3dc679690f4a0673c4c9cb911f186a54dc654847d1d763c242e791af1aba2f3c8198f771cb23dc47d985cf1e1240cc7bb8e59223e30d47d78d7d1dee38c46cc92fd28213ebea9b8f95195211f475d8f711cf2173c7878f0920663ddc72c911f1d7e3de49089397240e30d47d795311e1e3c546c98d8721463a543cc81c1247e3bfc4ad8f409f5f3bdc7188f0f2422447c6cc8faf19a64bf48104faf9e1e3b3a7d9ce3b1b223bdc7188d971b323ecc8b384f11eea027c7d791f523ee3eac836909d0ea642a27bacc3506b223527b8c5cf1e1240cc7bb8e59223e3dc4a085033aa6e3e5486e8ca908fa3aec78791af24224e5c9038f0917de40cc7ba95371f2a32a423e8ebb2b7e457cadf80071d663e6c7879211272e)) (q (ReplayFast.packedGroup 6 0x4db49218dc89edf4c445bb8a751edd4cde201931114ea0fd476793ab1fa1490e77f800b0d6a3f429b6c73926d941766c980a3023241728d6d1ad1d9931be63790769a2f1b44a1f55659aa60464ab2552d982e20d481c90a5221a240c88e87c52a5951c663086290e623b5aa79cd59178e53ca9a9cc831b4e315c9a988cf28e254f2a99cdd52a653ff61e48ffcaa674b4480a85a1261d34466ea8fd09f3330d47cc4bd798ce4c3a8b9c9b1106a0f14a5d4e87a61e369c7435277990649da81aceff1c56202c8334e11800e3acc2d09014a7933a248d78fe7894a53fa814cc8d2826333e6308d5d223e20d4a6f9219182e2f3471e94cb2322447448190a49b4b318467891e0a0c731847c484bd191a418ca7291e1244a2194098950d194236928edcebf0d36504a9a0d11f155612f4808800b1f123d845d08d451f8242e44f78e131c3637e45dd8bb91c3e2fac6fe8e071d864d048088ba11a8a3f0469a87751ec212f40058f89217227bca0690b7197a1684a8a8ebd238a476c79683f51baa38aca628ccf273e2c048144ccf9c5606dc7f084bd199d4d0683093411fce4f242324ccf9d3a33240f4864519d2333a7f3d06117e64162974cec31c562dcca628cd0a8bb437475d900b262a48346ce8d56a1cb317c62e800b21de46dc6e090e51f5643dc678945cabc331846e995e121df002c7e84e319c6a38c2650c3cd0daa4652764cde11bda36c46698ddb2a1e2ddc91e880d08063bfc731914925263b248c9880b20ca419c368808511c6589c794857b026240646508c9f21de453c1e6839f23293b261d2947aa6673b8c5e7911f0a162d6c999911718723b249748cf71fce0ddc7ef937a9fcf3b8c88f850b1f82256c7c4950d1c2630d425552e99c724dea88bd117095544de61a89f509553f7e88f8b291e923474ae48e34a66738ac6ca84171d924ccc741847ca6671684a178605001e2f3c88f8ebb26663f7c73c8fc1299e512478381b1197a51dc888913729593b2690392111e9238e467b89751c6930ee5f98d5d179e447c6ca8b29187644740a28ec9046644c288bc67510b931666308bcf223e316488b89ed1dae3554379910ca22f318462c94ff24322f3c88f8b2924ae515c9278c4d1cfa35f46b68d89221a537c76b80d11b4e32345e1916f002638ec6a28e2d2afa37ec59b8e89222e1a6c04a8ebf1d8a3aea62ccc612432447c5948c5918c24ba4a7f8d5d179e447c6ca8bbb25aa2ca45ed93a71aaa4f647ad910d1fce318490c8e1d1c224b546be8d8d1b12362c81a8e7c9fcf400c897912b225a4a848918fe71b3630827f3d22b13ea309c9ce4c59a9be3b5c6c193a31cfa31646d38c7f1c3a49d47c48bc298b32394630911f16523b5c4f6924f1afa537c90c8d831cfa369c62c8dfb1c5a256c7c48bc298b3447c59489ed249e36346be80d127462f3c2858c59222e4b1404a8c3513ea3b8c5e184ab0026003c6a292d106ee05a402f8ec31fcd40d62d08545206a16848b95035aa1a42dc6588cbd206a256c0d883b91dfe474c8ef91e517ae38eca3c847d1d763afc34d8e8907920ef4850906f0d6634446779244a8f33b0c69a947919a140d62d085451f8238b46db8da9206a16841e483bd2b4254cc17191a11ff6474c5c190eb0d6627bc68b8905248540d674a8f0721ba402c23e8ec306ee34d28b9c013230235147318e2d17ae36a471d8ed51d12504675f869aa5d327d4711939c9e1333dc71c539da23e26c49ce53e1a7c23c229cfd39f1e1133266648f089e733ce4668850b2b193ce63be8f390b9e4ba477955759e1235f4aba53ada75a3c229ded3bd1e113c867908f089c6338c478452c5a58a3c22963d2c71e1134e669c8f08a7a702749e9527f9bd633d4290927ea777372c9dd4bff9b1a4962692c6f3276736649d94c87990e15a46925461a6fe375c5d08ebd1dbd335e9af8eab2562335c7bc8e7697df447c41a8c6124323d6c71e8bef1cf944de61c8e3926f53fae88f8bcf2be64c0ca64900b1d0611f25f0cec31fe53ee65f08fb89ec72b0c93a4f019e0233ea8b7d4ab1ebe3bfc8f8523f92da48fa5fecbfd24b14a266ee816920c92ff65fe925097df54bca654f159bde3d1633690649c9741947259092a273369c8394e878f324d12674cce919ce46529a7c64506723e0a75bd4d91d114f1e6d38c7f1fa2002c5d08f891a8a4f1c85b4d83a23e2ca47fb52339d3a3f8272cd11f030a494aa09cea1223e06147919412a2bb447c5948d8b158e44346269258aa03354c070809d179a443263bcdd10282419a63dcc7b18ee45327d5c5bf249547c662e8c5f21c939264678c831c9132a675d847d1d063aec23e895505663b5469a8ca9042a4c2264dd1291d9d4a2e7418ca913623c249f08c311a3e3d2468e8e35140a3fd29f0cd591a713e6e6d58da91a6154de6f8852125254e5e6548e83297234d290eccf1048e4a0490e8521272d3c3e7f28f78a5773b1c7f292baa2a7172c2ed89d4a5371b7c8948ecea9d73c8c88f81851d423b1cacc8e88a9ff447c59494fe99f7317c62e92d1202a537c2d08c711d8e452c4069240a1af360411e90d6a95f447c7bc91af295e3f92a4dcc83119e526a7bbcc61243232347ad92d5178e20d47f0847d1eee481ca978d3d17f639f467d8f951e0e323ca3b4cfb9b4e3aec5e38e79059a4834a758cfa991f) (ReplayFast.packedGroup 6 0x3254a918e95018627b49e58e771d42524492c935926924c8ca3b5123992a31847ca8f071d2a3d7473b8ea1224632546308f071cee3a847ca924f24a23a546ca92d317b654a46aa8bcd26b24d24a3b92a3223e365462594aca54725d495151239dae537c7fb90a32bbf2f0c6d395df0025542e75d8d1b08fa09fc7614c2ba23e548c6158c272a154a8ea91911f1aba44ac89692a32246477c7d08c21048630ac88e51df984e3082a48d11f028a35746ca949d179a44746aa8137189644b49519123185647ea7accc951e0e3e547ae94d91d2a5334a6d8d41293953366308d8b1b12428ca3b934922dd536e64a94da9f2b548c7ca8f07299a4acca3b8f591e0e53347ae92b328ee52445d08ffb0016477c8e98e57036e350c47983c908b6372c85090ed1a26400465886b3248a41ba800d52318c2447c1e494cd08b6372c0db8f071eba4acca3b949117423fec8008db717d64abc8518d8f24aa39dc7508ed720c6548c783916d1b963f5c74a516d98c2548c88f88f317423fec1fa8f07179a2fa460b916d18c2002c7c4950d209e54a28b6d0a31b1e57cca648cd5036e3f5c92a94ad1cb23a546ff82d90186116c9bd916d214246647a48e271a26387c71a87f5227d418e6b1809d200d3d667eb8e94a94f33043ba87f10b424044a5393c11eb2002c3fd83f516922564831524599da2a0492254cd98c23d744798f0719aa31fca66800b1f1242daa66d5232b0651dca1e8fd71d29350ea918c611eba23cc7838d4319aa31fcac190bb28ee086472b943d1fae3a526a1d2b328ee52440058f892a195246a91943d1fae3a527aecf071eba5244a3b4f5d98c24a94a91911f1eba532c6a18bc72072429443e890324a649b45cc946aa92331846a18f072922533474a94ff1f2a3d4c6478cd4a93b31844f6949ca56b325492792571b1a552490383d10c664b12a66cc61292252ac77f895b26925334abe4d4398c23d7478394911a863e546608dd5256a548c63094911eba3c1c6a18f951fae3a54a1e82c3174235147fd951d1b6e55f295ad4771b5e52ac7a9880d1dfe398c95a8cd500164a3c6d38d4d1fa2453c67f90faaa5b548c92a8d9126f63f241bb8d1c9a873184a6584a50a4a3b5c73b8ea0a9233c1c73b8ea117de31849528c951e0e428c7ae94cb1cee3a84a38949128ee1b445e390a514de515c7ca81b71a85554e5f3911f2ab6354c5e38d5d1b26564c82f83372aa654b26a1cdd31a86002c77f92b8a923548c9528c611eba3c1ca6590a3178e524473b8ea128e221f485251f5a54a2f3442c87c5207154c6aa49206a5fb31846ee8ddb1f964b62adbd37d1d76346c23e8fe11836307cadb55499a3a48428b3cf131e8e3cc46ce92c4a06f491c3029036a85331845ef8be3256131d67468c75203d3c066ec8f012a053ce688f8c391c56332419c8ec30d9a3ce46cf9428a467447c91993091f49332e88f8bc7161635546654fb38abe3b1a8d5ca051d05497e95281bd17f53d8e6418dab1ec5534688f94d1241951a65e8911e9def37b43eb953ea20b483c7a4521d99be338466e9435243a02148604e759e260bc47a3520f9e1238d27f3ce770d36374c6e68f791fce3a22606d47d223e30c46af8ebf1fde3aec2e58f2527fa11f46b983591fc2447486d8c0c97e351f41ac8e771d424b5468f847d1d7639e42e593fca20f310c8835451982e53f2756cc611d594b9e6308fe11e463aac9b2558da1965632998d37b2422202c9988be718c2447c9bd92111c36207c1bb92e728a23c1c8518d5328ee53246c795f31efe417c5f8949ca6634d3c9988ddb273643da7ffc8fd1ffd3c9688f8c310ffe3c929cdcdeb05624192998c80b269e4cc415890f6a6634cc4405934f2736483c23e8ebb1cf2318488f8ebf0d36202c87b8deb24fe419490693cf1e46521a907d0cb1fc2332460c8c1f25aa0ac4763927f1e461a6c7f28c391f172f3c20b885ca737447c405934f292e3fbc73c869b1d7611f47f08cc925aa37ac15890651ba2504a998cf0728ee3184405934f2662548c6c793a0a66343dc9a890a2a8a3447c86e8ef9252a3afc73c869b292e5144760911ea8a3402c23e8fe11e463b1c96a52e79bb6207c9bd921100164b9ca2887ff042a3be499892d32735514688f8ddb26d6398c0098377103e386c94a945125a63c1c68f916908fa4a5c7c5920f1d82402a6f0cddb1b5e419c32288fd1b923784ae3521590160e1490a8dc91bd6419a90ac8fd19d60a0c92486b319664a0c6e45451a23e207c547880b21ba39e4906927f1862053c7609287201635fc23e90670c8a3322973c81f1c364dec9088417252a4b9c789911f18c2105c1bb8a8f1c364b4c7838d1f214611f49e78fd126623e546d18d831aae527294aced51ab24a528b4cc61223e53bc851940529954b9e88f90cb21ba39e47608fbb20164e6e68f847ca52b3c4c75d8ed508fa368c7f08c191e614a5e64088f3071a40727d7c405223d51f64d8911ea0672aac88f4f138626447a9bec8b7223d432e285911ea48f03ec88f4c959652447a956c789223d548e0c2911e97cf0a1488f52a5906a447a778c5931de13a7e63092191c7a34dca6551bd9e5a4032778cc811d9931263688e8cac2f12846418fd127fe585c3fd53ff99ea320c25093fe9edf375c35a8fd0a66f374c99b8c611ede374c4068eff0016))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0a85ad47d178e1b447f2869b1e463aac6ae8cbb182a332485a880d1cda48bc6688d4906b23e42779cd051fc24ec4668843b1f2218ac71288271c463a0c74e8d1b18463efc6ddc0c7216a34d4322890f02a1341634d8f231d5630fc96a939f28524de475094cb1cee575c9718cf51ef24accac192e699eb325447290acabaf575c8b7522fa45e4b8a65dd529197a32ec65b8c1519ee311467a8d051d06326c6dd8ec316d23bcca3e952918c2379c6dd8ec3193633d47418cbd182a11dca4085db1c261b342e587c50e9e23547f2920d1ff2346c7118a050d360d7c2fc82c71a6a3c8c8648e911ca6527c76694669de738d48828ef325aa3e2c95d8ea11fca483473b869b1e463aaca148fb32a52384c2e587c5235a3fe27d9cfb3192a1a6c5b488f3242a32f47318013216d4856a8192b92aea3de27d9d4cb2b6e2f1c06382c7245e4b8c6ec94ab264e203477f85a10f32571c6d391f0a45f4a945279038a35b532c0e991ac9b7751f488f95291d06311467b8cf51b7634d45028c151fea38d477993091c12326c7c592bb1caa08549068ff91daa11c40e9835f18923ba483d4dbbaa523c4c6308c9b1d0633d467b8dbb1c6e3d2471a8477245e3ecc7c48de7242a356c70d8377103e445c77c93691fde39e434d8ed51e46368c6ab8ec729be48647084d5b98c2447ca3e92151bce3ecc7c48c9b245e3a0c67b8dbb1e9238d423b8d5f1a0a34046838cbd182a356c7918ec7243238f49518f8919ea38446ee935125d64b42951d30f29be305c5e68d552546447c6808d07197a30549a894cf23d2532c51693731c26421a951cccf1a6e384c8808c290a4d3846a3e9529223e323465e8c1517de39f469b8d531c26149c9fe8c291ff22f3c8805215a54a31846f38c9b245e33dc6dd8f491c6a34146808d07197a305494d857b242a356c7918ec7243238f4a658e112a5e37f49518f5a9c2331842bd8c5f18ba521c73e8ce5000e384475992d119394a8e6468cce9ab732546ad8c15000e47a47968a2d25463f8c6eb8fd09ab733946be8dd71fc625d46964de7a85a3a0a7d9d529223e326c4058e8319ea34146808fb31bce36fc6ad8ce5103e445c77c8bcf2201379ea948de717523ecc405868114020c6c64d922f19ee36ec7a48e3519ea34146808d07197a30549ca881f250a424467292a31c463b946e88dd71fc63154a758e13219e3a7c2318cf89bcf3ecc5008d051a0e33c467a91431bce54a488f8c61192a326c4059351245e36ec71b8e8319ea34146808dbf19ca43bc2bd881f222e48c49b48be91fde39e434d8ed51e46528c2af94771d8e3de490c8ed71fee39f26f3cde7272a207c8494fb39936202c9a88681245e33dc6dd8f491c6a3a0c6828d011a0e32f460a929b0af6339495193011bae4d7c7f1921520522fbc7d994eaa42b03d48405395aa52447c6dd8e3719ea3a0c88b93691cf24e5476a522f99ea34146808d0719ee32f45338ddb1c2a29d49ba880d08063bfc7488e631dce3aa48c786811016103c9a88ce51bc215ec9178fcd191a4cdc90a82c721614a8ea3e847712ea047470990869b77326c7418cf51a0a340460a8d1f1b764aee96a8f8b285a4aea7c5d0cb183e30647c55117aa52447c90691171ff136ee5338ddb14ea4dd477f880b266215ec6724e1594ea527c6ed881f1c295276a3e847712ea23529e5c95b101641cc6e38ce4a1f7548c2af8d8924d52f6688f877502d250c67f791179d823b5286ac55f1d05349688f8e291fbe3c240138d24a6ab447ca9492071d863f24aa4847d29724d527b4cd531aaa3da2615c5a121c531d60158c75247a0df46e09220a227447c6cd8d530ffe2434889542da23e30c42af942c9ae735bc6b98c2a98ab51f43158c550a4d39be78990cb1ab22f3c5dc8da3174a30e42ba8e6f10ba435488b8a6b1dba50c45ec54919e2635bc6b68f3099ab1f5c5f651239ef251da969d329223d533663086df0fae3362783c9251462573286ed0dd2a513e566ec81b1101a38b463892b8a9fb447c5e7841722023554a7e4f5da8fa38ac08e5529992a3184a948e051eba3e5478394cd249e494471592d328ee448c6308f0725a651dca948f5d077a373466a8c7f1f99448e74a912318fe5242891ccd517d601b46519491197a32048918eff1d22398c4ad90fb11e6004c85c8beb279651249a292c9298a1d2c94153cba6b239dc7505123a9564d6473b8ea0a5a7325463095291c0a3d747ca8f07299a493c96995231fad4b4e74a83bd19aa577c8518d8326b239dc75055299eba3e5478394cd2a5232c4969949128ee29fc72c549198c253fca6b90a31b064d6473b8ea0a63b447c6ca931ca5a73c1c74a8f5d1f2a5334a948cb125a652448918c6111e64f2ca4e8ac72146460485b5491992a533492c9491249d350e6e68e68a99b3604a668e94aa533c1c7ca95291a8654a47ae8f071b7616848b792a328ed36ee6dd8f5d1e0e54a44798f59189652ac993840319da54aa625d2a328ed3d667ac8c4b240e3d74a178dbb1e0e54a447991df28ee52ac8b79449264e100c1d88ea923124664662803b0d65350e63094ff2146360c9ac8e771d41477ea918a7f24a536eea918f071bfe1b449299476a59337049644dc39b76370a625d5291f2a32549b0823312ea44168829210a547548c7eb55299e0e3e54969912318c2) (q (ReplayFast.packedGroup 6 0x508e9be9422aa873184aa154bdaa4652f2994d329223d4fa695293e8a96352c488f50a398c2428aaccd5232b314f7e63093dea14f437495290a6a9774a94a3e94baac6f51f4b1b54d9992a5362a59d4b3223d3f5ea918fd6a917548ca454db397ce36ca8c8cc612321577663095dcab5756aca945389a712447a719cc951c6534f69528d3caa5f4a94a97511ba54a446aa61d2a529852f2e9528bcaa97f437495294be9ac7358c88f55e598c25792985cc6126155016a02911e9f633ec488f4d5baab6447a958cc612561558e9529562a84b4a94a125593ab26447a9fcd3f9223d48569fc911e9f67548c7eb5457992a515aa74d4e9223d519ea91948aa927548ca4954ada95a447a9e6d3cd223d379e9e7911ea16b51f4a405363992a4d8aa0fd41f223d4e369be938c9b7751f49fe5409a812447a9b9d373223d4fb695293eca74732549d15377a6ee447a9f3d3e7223d4e2e952938aa33f508488f53d9a7b2447a9b2cc6126c94f7664a93dca76b4ed488f5323aa464c8a7dfd5231fad4406880911eab634c0c88f5305a60a447a943d287223d4bde97b911ea21b443488f4ef99df254a2777ceef21b931ae80590dca62f4c5c88f4d2d992a34b2801cc9520054b9e90695289ff33fe4a944f5b98c23d6a879cc6121e545466309150a45f31848f0554d98c2336289dd13b223d3c9e79390dca8d739e4a94521998c2486290dcc61243546b6630931ea5b3318496c52d7a1964b5a7e9cfaf1fa54cae5f3932a9eff2f9c7bf52ffa1964bfa898d131223d4ab688e911ea62b4c54a945319aa524c6488f4f8da54a3e325fdd2a517f534a664a8d289f2351f47c84d3fa8fa34fa7d0d5231f413eee8658fba9e8f3c4c7a34d27a55a349a936d52324d949aea91926a9a8332546a05259992a496292bcc9524ad429695290a4a5cb548c92a5253aa46494a84fcbe7213d42767d7909ca4a33254928524f992a493a74dd0cb055132ce865885ca0db3ebc8364f319e263cc2830d03320c13e7e5f38f9ea0bf2f9c82f504ba066416282acf1320a9404e7899012a0a73ebc82950519f5e4142923d2472095472ea3e811c9fbb51f4315503ba06640ea81cd2a520713b7e86584aa9db351f44ea4f71a8fa2352779d47d0a4d40b6952902ca04b4df48124c6398c2318c4b04e85a54a3a12807cf131d7e3fbc76a900f1ab20fec6688c4d1e8d520ea168e82a863447c75f934f0af6207ca184d49a8fa325488f8d951abe23540e4835924a244746b78bc1250d4ea632293a926e9341688f952928fa32ec7418c9b199250b45b481e91a0a334421d8d9f1e4a4f9c6a48e23140a34d43229483223e3bcc64d8cbb19923a0c6828cd1087635245028d350c8a388c6cf92f7124638749f381e916d250b41af8f712336100c6248e3b1db23b5418f8e23140a34d43228def0cda466c8f194c703fa36fc76f4ed9992a318475f91af0d36506c76c8ed6a9073fbc73c94832336031c68d88271fb9520e6308c950d36100c1fa949f28ee3b6476b941b1ef2375c9b64d49a8fa447c65d8cd11b3e357460a88d5250e0d645e08d489a0b325465d8ef31992326c0f48b691d0650b460a92d51a0a520c7e58ec71db2472c88f947d25aa520c76c8d051d7e32ec6648c9b03d22da47418cb3182a3954792814f0b964ff469a8d6f0c56072441394db1c56346c7f182c71d35472e7f7835f2396388c5028d350c8a3dc48f18fe305c62394a6c90ad1a764b8c97287b72359472ea3e8c9518c20d7ca148b69239651f488f8faf285230fc2df8f711e424ef46cd93090c5623545e087c506b2532ca35954d213a028c97151cb9fc62394a6c90ad0c56235469d92e30f8a0724a659257268e577c8e551ad8f3242827b8c1e90c8a4a6c6eb8f7126d93a6e2df8e9b26fd520e88f947d1a0a30fc65d8ef31992326c7418c1529063adc8d68faf03d22da41af81d31892100c748919b09f6389c684864517ca39047908e1b1fc628146cd8d8d20a546b67f78e551e4a053c9fe8d351ade18ac0e48a7529b638ac7208fe2a907341464d8cbd1e463aaca1494831c26172c3e291ad1fdd520e63092471e463aaca148d051de6326c5b48cbb19923a0c65e9483192a3c8c7558d051d7e4b547508cbb1de6332461f9379193607a45b48e83196637e45e395b7245e0b1c06394ab264e100c2d087991d524b9c74486b32a22536468a8c0d03a6466aa41d4cb11e6575cb1492e31fde1ffc0a794829d6f3afc0f48b691c26172c3a78fef1a360d7c0e982c71892100c72d919b1a264312682cc9525aa3a8473b8cbb199230fc9bc8c9b03d22da4659869b1e463b647558d050f8a2f1c91794ab08063aa475b84bd18d656c49734eb78d6616fc3db8eb71ef13bce7f2869b1de63efc76c92d49f7f3f9434d8ef31f7e31847918e3d233e48627dfccbb27623efc3e294cb2a5223cc9068cbd1c26172c3a78ff91a363b344cc814d1ca643227dfd52928fa32ec668843b27623f849068c151f2218ac71288271c463a0c74e8d1b18463efc5b48dba9db33c8c8cfcec7285a3a0a779d52918c23f9434d8f231d56486c9068cbb197a32cc3688ef31c26172c3e2874f1ff2341468d95e327622664163814d203a4324a658e91233e38f4a778e6d25723e148aa8f791b063b62779d52928fa1b449068fe51976305477990b51846) (ReplayFast.packedGroup 6 0x51862568f7ea2a7486471e92d51a3e375c9d5915328c239f47e893c71742532c6a294bb06ee4b428a9d4df179a355488087ff1d0551866f38d532066518496a8d1f2756375c7f0915317b23a0a8a9ccd1220a32ec23b91531d863f443fd9111286a0cac29092eaa8c334d48898e82a067053c74152eba9be4b9c5e68ed507f644025eccd9f1e493a7e90c8e3d2996320474f54219ab213c47a3539b9dfe202c748939aa5fb0ddca55880d1dfe3a449ef880b27374e6c87c934f193532b65e38d5d037a30d49b954879afa2f1ca438e33195a4bf49fc54879bae37446ed8ddd1afa37e47f19487282649547418bef184a40a2a43cdd71fc64d7c6e88ddb1bba37e4763948717de50148148c2d1d054bf625286a725f932b66ca8bc7195a52b46128e8297c32f8c5f04c9da5aa3b5c5f0cd1f2586506aa5dcec329762f84472843b0bb6441464e9421178e1f149c591f51dae3a8473b8f791bf24a6c6068e82a8431f148fa8bc727163fac9af8eab25b23b5c75091af1cee3de47f094211bf23a0c5ec8c0d193638349758fe5285a40cc7634c9d9d861f145e38c9d1c463a0c6188ef30bb240b264ecec317c210ec2ed91051fc21f147f588e5284252ec64e8d7f1bd63a0c64d939f1e4a2da49b6864503d2002c64491e31c2251aa64ecec317c210ec2ed91051fc21f147f588e5284238aca5d8fd117423af48338c9d28c2386c7e88f2d183e306460e8cbb2502474c25080991f6e4b9c76a9013042a3a0a8e9ccbb1fa23cb49408ba11d7a419c0058eff26221fec8e983f51982317c62e914b097a06dc7418c9b18624aec5b48cef19d623f439586b3251e32bc8a78c531b5932769cf864519354bae61a958d082e3a0a951c16918d5384606395b698a716848ca5461a0ca51840fe948923392f867418bc71d861f1461891cb0bb240b2a30c73928c1522635a95a71edd3fae5e38a4f207140ce91d84031dfe3a4400584fb20663de47f7835f17c940ce7b98f6f233952ee7618d350f8a4ef47418a052975416620b94b6a5d3364492a83611d0550868fa8bc7271650846e98dcb1baa4ba496c8d3b1fae3f2aa10ced726be3f8c75592d91bb2373ca0952e99d5637548fa92d8992b4824741538b91a64e2a6dbd2e31a3e34d46c68db71c66496425292d89fcf39f490c8ea1214635f46e98fe71ef238cc96c4be783a6326a63acbe917b63aec75f8bc70da237e48d78f791d423d6c25e8cc5214645a466791911c12305461690a5297e554c48a8f27029a31d42018e91232a13ec6fd90771c363e7a63ad24118ea376caa49020998b12f46ec94ab0b42100c77f91f529ca256c7a092f4a1832f1c60b8d5d214a240c9568c2d1d05455ea3591af094a4fa27ead4cb1b064ac2a8ecd951ef2514270acdef1c2931ee63d880b0d02326c74192d51c6e547494d8a7521f63f2c7638f230d363afc7f787ff1e4a3b046bf8ed50c4a207c7ea8ddd22ae0e34843551d90164cc42bd8f829b6f34d4b13cfdf004e3c2263dcc9b24fe19146644d65846625d488253dda43645546c193dd158e4ac28abd2e328525014a65521da6be4d8469d51c59f4a347c7f086d1186247147d28c311b2e31146cf93b122623c948e08d3514ea1b449ba86d127520d7ca358ddb0c8a387477f880b243a3bfc405880d1cc245148a18cd30da219146ed93a9269e419c1af80c722ae35947fc521da0ce3b0c6f789231da9471671c9105197611dc7b88e23140a34d46ed949f1bd6203477f8ee72526202c83290671bc233bc64f883b23e248c425e8c2aa38330c46ae9309140a2f047b883592559475e1b08d9124a933766cd8a050fa64272a68d4d12a51338677f895b1bb24b4266fccdf19c233746d88cd31982375c7e8800b0ff62e841fa8e571e5a475c8e091c51d7a28b4833906511c648746eb8cdd19c23f445d08ebd20ca419c4718cc119be317c6d887fb18f6334c0b496271b6e36c46d393212b8e05046e44db7a2963d846898ddd1fa206dc63391bd174236dc03b8ffb2a3a3ca40039066a43b48746e48c771a26571c34796272462430464688cf19063dac866914d12ca3314650505d97ce4172ab2cbe72ac9435e64a90d6aa4753cc88f4f99a8fa3e62a47d523291d45ce8b9911ea8bb54a488f8da925aa2aac189945d08fa3b0c9748ec3155650845858cd120b238aca6252e9a41a3b541b892e920b13c4ea948f1328b944de8659136a77351f49dc503da06640f25ffcc9517fd43767f590dcaa03540488f4bfd992a2ff27bad47d1ee94a969529488ac1f3254b07500ba1ba402c094897117c1402e805847d1d8a2dbc76153b3a766447a9e9d3d3223d454ea3e9152a4ab548c92a4faf9f5e314a7fad47d1fe949a66309268a6c332549b05403a7f6500a91ad52324693fce7f990dc9aaf3c4c6ab54d5a54a5352a05d40b223d3b5e6308ed6a90f3184a4353a1aa464e82ae4cc952b91506e64a941a9ce33ebc73853a7a74e447a904d523241158feb1f911ea76f4edc88f56099e265822af9d5f3223d525ea4b911ea96f52dc88f54a3a946447a72ace55223d52e6a5c911ea6134c2488f560da8fa5832760cec1223d4da6a91948e97a32f4488f55e398c2578a7dccc611f71509ea919426a15b3254856562998c258a2aaecc612ab93ede8658fb6a993532488f539198c24e42abacc952ae9))) (q (q (ReplayFast.packedGroup 6 0x2f3c20b86cd09565634a40876f1616441a89bd39d1bfe58dc89b90211bba1dd47118e2b1c1237b4ab454cda99e1dd49ce5181aa1a46047df8e94aa5b3574a96950d1c2630d485a92ad220a0d647c84fb39d86481c23e952d2a1a121c79390071bfd54b62d084bd1006539474e527b9eb649eca9692191c7a49eca658bc7261e3ecc6d38f5b1d7e53348e38fb3261e4e645189352a7333ecc90c8e3d24f6532c5e3930f1eb63afc34d94bb08fa4e647bc85251c66435c7b292a513da4e8c6be91231c764ad471594d51d121dd44ad83b90f320f24a8f91e91e4e4c0457292f4a733486471e94cb178e369ca3b8fbf17f63a546e7879907924e6405c8f26a99b51aca918d3d1f1a3de4a3b8fbf292e3a547e48e831b9e233c93b847d1a8a31ac13192d0aa5b4b9c90c8e3d29962f1c92f4bff8a4a2ffc80180272209471e75f8f5b24f6388c8e38d7d22464c3c7d992191c7a532c6b6952d28d653540d88ebf1eb649ec71191c7224635f46b792191c7a532c7d9930f1906369c94693212abe387446794bb08fa31aca91946b299a2f1c3ba95491f1a481aa66d07307725334aa48f2125ee481aa96cbc7220234f47c68bfb0ffe3de470994772a5a4dec7e49441282e3472a6acf5b243238f493d94cb178e4c3c7d98c5725a21dd4aa494d5240d47ce3cc87752111471e90c8e3d299638cc7bc92e528ed49ee9878fb31b4e37f46ef8c5f243237e463f8bc3236a577c4018ba9002608647c48e1d24f635148e391f31f664c3c5e180131d7a35145d491491006461c7548c5f1f12577c93d8dfd1bf248648da88f31b4e377c7718e9b1bba38b489c8c7102d20ddc7078cf71bd6340c9248c5b229e4b3c65786b319c645e274dcee31f664c3c6fe8df9243246d44798ebf1d3547ce97384a1119e2b0c8f9953f217e467462395c91cb6462c75488f325aa164c5db847d18d635646508c7318e22cdc7f9904718e636c438d8cdb180218dcae35047a08e459c730863714b2453c6578cb70d66285468c91faa2cf300470491670baa29aca98553f9bfa4c3c6fc9219236a12845e188031bbe369c63f88f32bbe2ea475480131a8a46748f982192b922b0ca9f930f1786200c6fe8df9243246d42508ac3119e387496a919d188e3b7423e8c6b07f635648b385310c6254c2a9fd46b0b2654fc7708c7318e254f480f871b208e4b3cae391cf195e3454359553fa9ca4b24a9f9150a3f743146634ca1a9ca40548a88ad3194258328f9d30f178637f46fc9219236a128456188cf0026351470e8ddd2272386c3ba946b25aa3b7423e8c6b07f635647a38f311c72368c9bd4edd9fc24a3c76155c98f9646740f491512c1b36c46798cbe9d372f3c70e92d51d36583489b939d08fa045498a4e9ba5aa583423e8c35179e38745dc8e9b2a92502cae491049d373a6c76e837f0b0247cc8fd92d52c1a11f461a8115065631ac98a8d592c123c84ae48c42a3f7481c3668edf082e47ea74dcc35179e3a6c65986cd262a555c90355c9ab923fd47bc80c928ed583670e8fe11a6a502c668910506561b6423b960d1d854e764fa939d2c6e0f4c9de9530a17f42fc6698e2302652ede69a940b19a137fe4fa939c98df164c839895b1f123b4c63790bc9cb346bc71d501391ca41066b292069f673d6c90c8e7d1f6638ec6c191ae9f674c3c75f8bef18fe486473e8d531eb6363c7bf8d831ef23ecc74a90411c46404c7068d8f1cb237fc6a98f7f1c362edc16c8e4711e6383470d92d50b263bc4adc90811752004c74e8ee11fc23e4cad5831f2015391e9738bcf2be6105c741847d1c8e384c24380f51e4e3f245b794232362221492e4e479d9a391ca74501398fe51aca68949711c22b347418fc908fa0e348098c6aa083360c7bc904128ed404e69b8f891ec532e690c8e3d29963afc34d8c8d0b42116ca6f8e7d1ab6544c9e48e3aa083363c92a4c018b2630047785043a08633dc82051239b2236348914f2992d6182c832906711c63ca288bd1171bae32e47415117a22e3f8468f928f1d864fec7e88ba11d7a445c68f8fe1251e3b0c9fd901322a64be47638f230d363afc74191291d8232e46728ed4a5f3002c77f87fb1f6e3a0c65cce551a69445e88b8dd71a6a39547415117a22e412c65c8fd100161fec77f92f9078a2f1c81685d91b763a0a97cd4cb2852404c7e58fb71a6a3954741504b8b6a12bc9cf5117a22e50a460d8c191d86412c8e98dd720263f2c7e8800b0ff63bfc7db5117997252eca654fb7a7be534a825d04b1a6932e67068cb91f6e347c7f092bb1bae4eac9478ec32b7a002c5d08f891d7a3a0c8948ec119ca445c640838d25f23bbc41388fb1b7533966f7881f19c94a3e81985cb19d630c47414ceba16a3f74677c43b22094aee69a8e551d0539a62e593bd1fb93ede7db8d351caa3a0a825c5cb20954ace62f8c5d1ba64accac18e691dce439a7dbd1531f6e002c77f92bb1f6e2e8475e800b1f12474c6eb90331d7e3f946408e83193630c47608ed51bde339440f8ec30b963bcc4138d1b0f824be295dc69b1e464c347639013a85a3a0a7dbd1d31bae3f428e9c7390d6a4e7a825c737277a412a65cd3cd1af23c947414d3f986a34fc7ee9105219632e29a0cc5f18ba375469a93ab1a224f1c3fd934122954bae74294691dad454e8a98d351caa3a0a5eccd531b26) (ReplayFast.packedGroup 6 0x32f47e65629a5ce51ac64096289b0749ec6c194ad1b06486471e92a31c36360c761847d2656168470d8c8d29be3abc9a292e71b523c4c9819548a547532c8ec9359191a537c5e68ec308fa4fe46628d8d28d65524a9192a2a95b51248ec5181aa1e3d3a6c1cf5b243238f48ec916f1a7a532a8ecd2191cfa47646c18f5aa6b312942928ed6a657486473e8d8b1aa63dfc9ac932aa4f73afc34d927b191a537c5e68d55230252b472c8e1b1f62589c72c8e1b295a49ec64694df1aaa2f3490c910129923e4c93d8c8d29be2f346aa91011f6252b48c08ebf268e3efc6a38e951ef24c8c6c495129f2739f46c7905f013a3f22b13ce3b235e4404b138c8d29be355490c82a5265653fc7c98e7cac4f3b0c903847d1d7e1a6c8ec93471d124d84908962702d21dd463583fb28d53e4e9a38e88a6ab287c0b49354ac4f589caa452e59e62368c7e44d638d9a4ef461a8fdcaa27030ca6d4fb1a43238f4a6594ad24f63234a6f8d55179a44048fa8d471c7649ec64694df243246bc25294ad23ea481c7d88e7d1cb22f3475f91570eea485489195489a8f53247e44e59a95a49ec64694df1aaa2f3490c8e3d1cb251ac6a3918124f63964a3594ad1d7e3234a6f8d55179a2fac90c8ee322fa39f4a898f79220251dc3ff8fc9013a358a6a3d4cb220247d43ff8fc89cb352b48c0927b191a537c5e68ebf2a3a486472c85931a8e39f4972927b23023964a5685930a8a3234a6f8d55179a48648808e09217a004c6a28ee11f823e4c83b8e7d19ce4f4c97a52e5977a4b9490c8e7d17d64d648ec8d8b24b2239490352e59ef251dc97295f29a8f15147e08d472179396672c94ad24f63234a6f92191c7a532c8fa8ec308fa46045e694bf24f63234a6f92191c7a532c65c94ad1aaa2f3488091f51c124bd41af807920ee13ec25e91a29cb3486471e94cb295a49ec64694df1aaa2f3475f869b279238ec88091f529923f227d8d18124f63234a6f8fb11cb152b68c0927b097a52b42d094fd14622494abc83b914b647948f394e51fae373c1de83c92332428499c856924de3a3caa64fd7a43238f493d94ad230253f4492917d299655e44ad8ed314623234a6f8d55179a3afc34d93c91c763f5ca748e951b123de2a7ed27b295a1684a7e84bd23023234a6f8ebf0d36486471e946b28ce3de477d8e3b1b863afc93d8c8d29be51ac8c094ad28ce3de477d8e3b243238f49a391572995370e74493c926c2532c7158c81071a45f474f83770762098c4018ba9002608647c4918b228639846a28dc324e2334c5b48de5232a031c6638f0d1cca00dc853935ca4e3464c8a8927119e654dcb06935d2b92174c2b490fca14f01b48cc4efb89ae3beaa33cc8d29be35545e692191c7a51dca4b946722023efc1fd8e951d064dec9a3847d1a3a532c8538c6b06ee505c6d48625210e3a947d354ada9fa49ec75f92191cfa52b490c8e3d29fa39f472c94cb23022ef490c8e3d29fa39f472c94cb24f63234a6f8bcd2be62ea48c08a311c1a486473e94fd24f63234a6f8d55179a3afca8e8beb25aa4b9471d91af26b247646c5945720be3f847028e192b5552b6a3595131ef2524ca3b5513a43239f464694df17d636cc9ac844928ad396693d8c8d29be52c4a898e58a5cb320470480131dc22ea473088032316363c97294ad1c46305480f8a15029a331aa7ed18124f63234a6f8d55179a486471e94fd271251ac7da927b191a537c6aa8ebf26523de4a3b938928d64604a7e8bcd124a55e44ad81b11da6451c7268e932b624404a748c6b1c12448c23e9079253634d27dace7d1f6257cca6595b1082e151464090bd1f6a200c5d4918d1c9a3a4c6358e8308f94ca693d8c8d29be4604a7e92191c7a4ca464694df29fa486471e9233191a2f44a6f5233a8d648cc2bd8c8d29be35545e68beb25aa151464090bd1f6a31944018ba9002646347268d451d263f049ac910d27b23874635908708fa505c68f5233a5a6532a994d329299648cc5e8946aa46732042a28c8d29be35545e68beb25aa42f47da88031752004c8c68e4d1a8a3a4cabc9359221a4f6446b8c6b08fa48cc69a5329a4f6323499494dea9fb28c4a34946aa30349ec64694df25ce46045e8946aa6073234a6f93a71d8611f40b48c6b2606447a8c0d2e724f63234a6f8ebf243238f48c08e7d1ab6532ca7e80f5243238f493d8c8d29be4b9c8c08e7d1ab6532c25e8beb25aa543440180132316396c7708c7d2bea437471d91af26b2476462c8fe1179553f664694df243239f49e9920723b23de4a7e8fc8979711f479350dd9aaa2f346c790dd08e253a28ecd2191cfa3234a6f8d55179a2fac6c5935922ba400c8825181a4f6168425e91812af2296ca7291d901ea2d8c74e8bcaa3b349ec8c0957912b6476463e85a1097a296ca7290091f125434afa8e9d1797486471e94cb25ce4b547f0847d17963c9aafac15b2be94606973927b191a3afca8e92191c7a46049738ebf24f63234a6f8fb326523de27d9d4df199653f47e45181a99646042d084bd191a537c9d38ec3240e11f47d98c8d29be4e9c2438f2718b230ecb1b8bf326653ecea86880329ca3a728c0cf7928ee460496a8c8d29be2f347d9952d1fc211f42438f27299a4b5464694df179a3ecca968fe108fa121c7938b0b17d632f489b90cb28fa30c45dd8bb91dc6)) (q (ReplayFast.packedGroup 6 0x1b7c1af8d1f282e41ee83d87751bba1b7c1af8be51da64f2a83dd1e90772115c073907b1e96378a8f4d1e9269e4d4467e542f882e4c22aa1d54329be2f3460b930f0a8a486493d8ebb08fa3a0c64d942f1cfa4b5468f8f491fc235745b491d91fc6417485c88032bc63aa4a728dfb08b6093c6518ec5285a30c471d92ad1d12301c0a282430d66349c0f48a831c69417670980f51d86540461890b522094e2e70985932715461661c8d9f0ede44c2aa1d27b1d7611f474195431936105c90c942f1cfa2f3caf9554398fe49ec75d847d2a862fa476b8c8d24323a0c64d942f1cfa354c1af92d51fc223cc5b491d9216e200c5d48013230a462ca728e611dc237ec82e95490dbe50b4a3b8f791fca164caaf8be5203e3b5470d857b0f5238246d18f311d863dac70e8d0511fa198c8cd85f9198d41766a98ebb08fa417476195571daa0854984542f9bf24b5475d847d1fc248646fe942f178646d40098e1d1a8a41ccaa48c3128162814a34542fa5aa3aec23e8fe1261e537c60b85a10a8a5394a178a5b1d863f043ba954913ca470296fc59319024b7c77850739b4e37743ba9072a8d33fd48824f41a5aa49ec75d847d1fc2334c74e4d83a976532a93dd2191c7a49ec6c18f4125ce51a4a358ce11cfa54bca6588f317b6543485b80f518fe481c9e994de97b71b44af14ccb9b364162670d2191c7a33849038ccb29963d7c5ed94dea8d3380490c8e3d1bce39f4a348f771ebe532aa34d46929bd3d0693d92d51b063f8423e92191e82481c7c68e7d1aa6356c90c927b1b063d047c68e7d232231d46468bee9ab751ac5668d5b1bea32045668d5317d23b5c7bf8d7d1f9937d6a6f8bcd013a5404880910d2966417c70487ff1c3a31ac6be8d93204237d4a818cf3101a3bfca878373208651ec7904f8da40e486471e8eaf299647d476b8bc71f193dde7068f77223d3d0693d86d125aa360c7f0847d243238f47a0946b1cda4c3c94b927b0da23d04a358e6d29be35545e6930f1b0636bc6f391011c121ffc6ad8f2f19e6408294bce7d1d5e1684a6593452a4636a46354e6d991a526ca1f8bee9e8349ec36891911e823234a4d8bee9e8349ec90c930f18ea39f4492944898eb537c90c8e3d24f64644a6592d51b063f8423e94b118e9360e93d92191b063d047368f411b0649ec6d78d53252e37f47a0927b243238f48c891d917de532c6469471280a537c860847d18e94a5ea358de70da2356c640929711e650fc7e688030026086498794df1afa376c7318bcd2a92436488084ad1c12427c7978dfb19e633a4aa64e6d9cfa3764736892518ae51249874e6da43238f475794cb178e3764a3595230da252aca4d8eff29be256c6aa9509220231ac77c8e8308f9356e90c8e3d299651c49f44f419b0649ec90c8e3d0da23d0497392191c7a356c709927b0da24864a8680131cc639b473e95e329a1356e0de94ca9e833d04a658d5b243238f47a094cb11e61b4497394ab22de33847739449185651ac70d83771c1640dc57d95489ab739f4a6880f52bc654327a0d2e7243254bc73e8ce128d651a488d8ed699c352ac77f895b1bb2249467085a11e813386a558ce1261d54bea978d5b1dad360e93d92191c7a360cab292e727da332ca658bdb2aca486471e8d8325ce332ca6588f324f64fb436894df18fe578c85b4bdb91e61b4490c8bdb27a63d6c73e85a1289252ac9938e6311ce004ca86538b986a42d476f876f2209332e5e78ccb14ca4e2a9f6d2e7179e486471e946b29a2130c73e93ed0c0a130c5e78f5f29be2c2c61a8edea7db532c8fa938ba7163b5aab2cd8324f6486471e9565191a537c9f68eaf23ea532a9f6cc8d29be49ec90c8e3d1cfa4fb48c891f529954fb664694df013a355490c8e3d28d62b348fa905f299635f46408fccaacb49ec3688d831d7e486496a8f5b261e320cab28f5b243238f48b794cb11a64fb2ab2ce7d23b22fbc08c8f7911e64644a358acd2aca3e7c74a8dfb1a86100c73191950026382c80e8edd0f8211f49c68f269f03320c6ec8da71f0231c463692169e27486471e8c8d29be332c9e994cb1d5e39f28c8c6d12bc63bc26c1d27b1d7e3b0c23e8d831ef246449878f1328c251ac5f794ab19c2386c5a48a1f0eea3fcc63595491b3a3a1c74a88971b0e41441e99052a7db2f1c9f65461a43238f478994cb1eb651849878ec308fa486471e94cb2a4631ac6d58c8315864c3c3688bef290a39b2a30d11b25cd3c4e9878f5b243231fc8b78e7d1aa61b444798f1311e61b4463f95e3216d3c4ea3594d11e2640740098e6324824c346be94612a913c4e761847d1c261f0479388271b763f228c8d219191a537c8c88f13191a537c6aa8bcd22021b442a28e091aae1b442a2962919a63a72b14cf4f082e444cb144d57aa9252b4a878f4f082e1ffcb144f139cfa512470d85a10a8a3b0c23e86d12956535c7579327268a20347318cbd25ce36a48a1801318d64c54789950d1aae55244738da31bd246028c8cc8d29be486471e94cb23223234a6f8d55179a4404662946b0ffe3f228c8ce7d232245a46678e09182a30b47a795532a1e5522658c6d10a8a2f34761847d1e9e4bd40e995e31d1a2ef42018e9125ce3aa4a728c39194642dca868cb11c26121c3598edf25fe3c9c0f48e1d18d658dc9ce935d1bde38ac94054ad9bb6) (ReplayFast.packedGroup 6 0x1b446f1838d19021894a8695591ef53dfe90c95431cfa364c6a992d524f63aec23e8fe11efe3b5c5e691011d06366c614909d1f5e1f4c8824d17a5aa49ec75d847d1fc2550c8ec8f41277a3fbc7bc95f31d86486473e8d5322d244045e78bcd1ff2345ca6f53bda4f63aec23e92d51fc2550c90c8e7d277a4864aa18e7d1bce49ec75d847d2be63b0c96a8fe123b2347c71e941719c6564ca6590431daa207c787838d19025074a03930e9e1f3c3c93d8ebb08fa57cc76192d51a3e505c7418c9b292e3854a3b53bdaa92444c74150439aa623841fd8f7f22022f3476b55939aa651c4ac94ce39ade49ec75d847d1e4a3a0aaf9d2d524f63aec23e8fe12a8647647a08e212be63de476e8feeabe749ec75d847d2be649ec75d948308f957cea3b95f31d0547ae6a9905f1efe2f4e04e8ed6abe757cc90c8e3d24f63aec23e8e212976532caa18e7d1aa63d0496a8fe117a649ec75d847d25aa347c89492191c7a3884a5d94cb2be623cc7f08c8118623e4480e80130432398c8f590d9261a338c82193bd23892f4e7fc91130ffe55248808ddb17a63f327c8ce130f8242d468d9105104e3e42af9d27b1d7611f4aa192191cfa2f3caf984171d05550e7a092d524f63aec23e8fe12a864bac7f791e91d863a0ca5b8f1318721b342af8cea9e273c4c9d38c9c9e273de4a3b8f131cde45bc76a85a12c393c4e7898f81261d52de93d8ebb08fa47a490c8e3d2976532a69fc8f3216d4f2e61a86cd216947a6aa192d524f63aec23e8fe123d24f2c6ee954919963a0a9e5d1e924f63aec23e92d51a3e3f84aa192191c7a4f2ca658d3f1d3a3a0c20b94b72946366c6cf8ed52a9233446728cbb260d47a696a927b1d7611f47f091e92a923a0caa18417243238f49e594cb24123d049758fef0d363c8c5e7927b2b62440476a8d5504c63b5c7808c949ae3355488051e9a4f63aec23e9543179e3a0c20b91e9220235c46b6963f0486494a8f4d27b1d7611f41bb8e2325aa3f84aa192191c7a4f2ca658e9d23d20ee46ee939b247e3d049758fef0d3651dc71d8f7926b24b4ca7f94df1d12369c3cc908a9a7f38aca0b954923563e629e5d54324f63aec23e8e83186a37e45e78dfd25aa3f8468f92192252105c98495491bba0ddca0b93cb1f125434709838d1dbe34fc70e91b51c464c3c8f483b91f814baeaa1927b1d7611f490c8e3d25d6532c7418605179e4b5475d847d1fc24e5c6ee88731d8240cc76a8d3f02d23204a67959f261d4bae97595439e8249ec90c8e3d2a863fe47f2907b1d2a532c5e39557292e1ffca3b91011ef235b49ac9214aaaf49ec75d8e8308f93a567a095431ff24b5493d8ebb08fa347c4798e951c42555c987913904c63f04a67895b036232f47c490b91c26542c41392bb20663bcca0b8c331e8d44e693d8f412a863fe474a955729be35545e68ed507f644027a3d11119a1555e6fc88f31bfa4b5475d847d1fc248645e191b52aae004c70e832b1daa35146688d5907f63d1c70d853122723774aa44e95a5aa49ec75d847d1e82550c76e8ff8a0f73aec23e92191c7a4b54a558dd91dfe256c83d94cb22de3f0474a83771db93a5675d92bb08f941ee75d847d2a4652eca848ed4aa873d0493d8ebb08fa486471e95430da252ac6ec8eaf1dfe532c4ad8bc72976526ca6f8d552a12440477c8e82aa873d0493d95431fde4b5475d847d1fc2486471e907b17d2369c6418ed71d2a233c93b928d1a8a2ea45e194cb192a55241bb948725a13a5683d8be91e8249ecaa18fef1d7611f490c8e3d1d8652ec64e94cb1ef2577ca3b8fbf1d29325696a927b1d7611f47f08c952246514ca3b507b9e8249ecaa18fef25aa3aec23e8fe1243238f498794df179a41eca6f8d55261e12f42d08f4124f6550c7f792d51d7611f47f092191c7a45f4a6f8d55179a3d0493d8ebb08fa44049c782631df23a0a9c7d27b29be4c3c25e85a11d7611f496a938f261e16846a29014a71f03742fb8279271e14849d8806d29e94e3e5e6938f210a54840ad8cc6aa4335545e69101271e54828bed4cb22fa563c70d837704c632a45d480132a923b547628d45224636749648d291df23a0a694ce751e6244146688e1d0eda51ec7159050a0f73b0ca5d94cb22fa4d1c83d8d291ef251dca138e94a0f755240b48ed529660a947bc94771d2a4354acc5427a84e3a0aa17cef91d054e3e7098965271e40b2aa1cebb08fa550c96a8ebb08fa3b745f48ed71906369c90c8e3d119e4a345d48bc31d0a532aaa1d4df179a355488087ff1d053d0696a927b1d7611f47f092191c7a3d047418c9b06be550ca65942f16d252ec6f1892520f655249048d9b20de3d6c9878da717fe49ec75d847d1e823a0caa192191c7a532ca178de319360d7c5b494bb124a41bc9878da712b6351477f94ab26a241747f24bffa02a4b44abe8b371afa37647628bff1c764d447f18e891fca225c518944126a638ac711906ca0bb233c93b5351a43238f4aa194cb24f63aec23e8f411d064b547f08de320f65524904947719360d7c5b494bb124a41bc7ad912328a72ffc7bc506f8b4212f483794529bc7486471e94cb1cfa2fbca028c8d185a333a83dcebb08fa52ec96a8d1f282e521c2bd8c9b0dbe0d7c83d542f9d7611f4a5d92191d7611f47418417280a39f496a8fe1193650bcaa487751bba)))) (q (q (ReplayFast.packedGroup 6 0x6dc90c940d1cfa23cc96a847d217a200c5d4801304323e248c68ee11cae348c72f8dbf1b82375c6878e4d179a354c749831f298e3874681910d1b9202747dc4d0f98d6524c687809d2965343e68782151f91524e2da84af1b913ee662391b49bf349d4a6f8bcd261e4864a068e7d1aa6550c6fc8fb925aa11f475d8ebf0d3651aca6894931902440471d87ff1a7e50ec10c8e891cae36148f59543036e11f475d8ebf0d36397ca1e8dd71d12427c21a84ad1fe6552470c9206a13f354c84f8b9f1fe638647e451eb959a47aa93acc7f2a8634fc5d482191f12395c93a8c7f1a7e341c63f8d3f0432395c5d488f32a8633049e38cbf1c2638744018e5b04324b5423e8ebb2a86340c67e8c471a1a342c39c91b50e9e3c9c86285cb029a51aa683ce1d1ca63e2410c8be91dae4864a068e7d11e64b5423e8ebb2a864f1c6838e2b1a0633f46238d0b0e7246d408c903d20762b34094832928d631ac793814d1ec6121c8645275a4ea36fc6e28fd11ee637246808e7e9a1f481caa493091f91552eb1b8f269a0f086472b8ba918fe550c6608cbf9fa2492c7d58dbd0ba637246838cbea36b481caa4940b22094f1e72b832b19fa12bc7d5540d91e6550c6fc92191bfa3754a0693c718fe2f0c8da954b1752340c6878dc8a81b4b5423e8ebb2a864c3ca6f940d2022319c973800b1b5230d47c48c6b262a3d049ec52d5aa86486496a8d1f217639f48ec934111e63be49e0954325aa347c90c90bb1cfa47649a08df91baa4f1c8da8e1d1a06502c66853c1a61e537c8088f61036e4f04633800b1e5a387caa58e1b1f1232f485c8e13209e51728ecd2191c7a532c5e39543243242ec73e91d922a64b5468f90390f8a02e476195631eae3d6ca358f6102b6346a85dcdfd2176500caa18d051d8654946fc838d1d3e086472b8fd11afa4b5468f8e431aa6476482f8e1b036e392498750bb9bc63a0a682d2d51fc2550c90c8e3d1fd6532c6828d7d1bae47ac05195489a0b500ca928d5323b2550c6408d052a4a3204aa1940322a64b547f096171fa233440058c331f1223ccaa390bb1f2251aa682d4df179a4f4c8868fd12202341470e800b1c1255427f5c7c51fd5500e6a991d925aa3f8468f954327564fecaa494031d8554966a991d925aa3f8468f95432a4a3b0ca8093ab28065522a80d2191c7a5494a5d94cb1d86540493d8c7f2a8623cc6608d05216e2ea410c8e5724963f442e99644aa0354947618d5323b2550c96a930f29be06dc6918bcd27a644341b895010ff64b9c6828e1d1daa51d466854039b26028c82f55259bfa5494a01954325aa347c9fd8f49185a3f82a01d54325aa347c9fd91d922a63f84a019379276a31fc69f53b5aa86354c98794df179a44349da8e1d1ff203d46435403a806395c3fd954325aa347c9fd8e211aa647647a492191c7a4ec471a8c4519764444a3c8c7f065653e493c5479a61e537c5e6910d1c3a51e494991ab0db237047e98ed52a52447c90681b7279e556c7c78e792996002c07a8e6aaa4b378c7415403aa864b5468f93fb19823eac92594031fa24ec42e9930f1b7a36fc65d8c7f065654928ecd2d51a3e3d24aa191531fc2486471e91d928de3fe4688947117a6532c76188f327f603d461690b89a234764aa1915328de3fe496a8d1f243238f473e8f571d8652ec68294cb1a2246f4479954300162e847968f891a8a2f0c85b90b92a664c3c65a94a6a37b40446a6930f2762340c8da4d1191e6550c6ea8d11278e46f4005930f17ae3e249e08dc5294e42e2616c2191cae3eacade8e831c6a55249848c2d18523fd27abd54327f624948068f572a6551beaa192d51a3e486471e946f2a864b5468f92191c7a3294a658ef91cfa4ffc90c91d91c7a3294a658ef91cfa3204479954325aa347c7a48fe119ee38d47b78cbb24323be473e8c811c1239847388cbb1c12557c25092df285d39c6a6f809d1d860e3429088129edf2ea43fd90bb1ede0e34aa48ec31b2646ac7388e82a7ff33449d885bf1c863b0ca8081191dad51bea37954325aa347c90c8df91df239f45e98ec327f60e347218e9f0b7e06dc7c493b1261e43bc6e093fea8df532c5e39405297639f49fd8d7129be369c64188cf28dd2f4e08c8bd29c87486471e94cb2a864fec1c6924b1c863a7a77ccc8111e6550c96a954b1a7e50342df8ba9261e4c849d84ca5aa864b5468f921928e252ec73e93fb1baa3f448de87fb1742163c6a28ca504c6249477c8e82994b550c6ea92d51a3e4fec968935b261e32942b4908b2762371cadd51d9a3b2105c74151d9a43238f48ec94cb179e35c492f8ed6a3b3486493d8e7d25aa347caa193412356332c741527b9aa62f3c88084171d053d06a868e13179e3b7c69f8bf318fe537a677c5db19dd550eaa18f4125aa49ec75d847d1fc247649de8fef1ef2363ca3b8d8f24f63aec23e95f31d864b5468f8fe11efe5524a0b8f411d06326c70a8ef8a8ef51dca648e829a2f376ca878cbd1f99363e96a927b1d7611f47f0954323b23d049de8fef1ef2363c68b94769b1f49ec75d847d2432550c73e8d8f21aa49527bfcf7f24f63aec23e8e8325aa3f84aa191d91e824ef47f78f791a2e475ca3b4f7fa4f63aec23e8e832432550c73e8f7f066e3b5470d92d51fc247647a093bd1fde3de4af98ec31c12105ca648ff928ee) (q (ReplayFast.packedGroup 6 0x30767418e2b1ad335a48e04c19983230746ce89df20aa35b484e4c6f9caa3c8c34d8fef063e2f7c90d942925c63e6ca659363143e31ba7d0c3611f413cc66c88e8306c24952935cd911d060d849354d5197de35445638bf3235e3cc476a4e559caa326c7d28f251af24f3291dd39b247539567418e55206640d272ace551a6940ce8198e831862445c64d8d5f26be3c8c6ca949d0d363f947298d351dae541453a928311ca08cc76191051fc22f7c5f18c7b1f1243ec7e592b11a6e532c5e383c526e54a0e88b935f1d0630c48198d489ca73634096925103923dc2a82ce831d823c8c34d8ebf1daa3f9488b935f1bde541488b935f20663a0c6188e531c563522729ce8319363a44a4f8e531d823c8c34d8ebf1daa3f9488b935f206630c49418cc921f619140f48fcb201e07f46a488e504663b0c9bc8cd128522da469b919b1c22532a807ce832066445c9af8f230d363f947608ebf1daa4a0c8d08e0d201d54160038ed72a0a3c8c34d8c9b286231dc8e18ec2aa0b332465d9504a387536469d4ed7a0663a0c6188e2b1dae3f7466485cb06723b0a941cdef1862326c65d872b286a4a0c30591c31e0a4a1440f8d4911ca3b0a807cf230d364d7c64d8cc90c8a3ffc7c18d3b243a386ca6c900f103e3b0a7ffc7c718ee37443db8db91ffd3dee6408f7a9a6f32041c68d369a5b25d46964c47846630cc7b84c3d826e441281ad40d17de3aac88b8e831936525c7638ddb14ea527c77f880b206a30f470e8c9b14ea527c6ed8e83188e4e6c5fd8e1b2449311e70e8e831d86311c5f78ec3193629d4a4f8eff1016376c88b8e771bde425c7618c9b14ea527c73180131dfe202c6ed8e83222e38343958ac31dba40cc80c928f1c6e4d94a948c61223e30c46468d5f181a51f486594511ef23afc7f78ebb0ffe172c9fe847d104e3f8468d92a9256d514688f8c31191a357ca288bf1223a2f34a6f8e771d4130366068f7929de51445f894f72995425e7f2869b1ef2536474488fd20ce425c7158169215a4b8c76e4c3da35e4b9c61890331a9240644728c3ca06b503464d8e83292e3b1c53a949f1cc6004c6ed91171c1a40d47ca95171fca3b0476a8bfb1d86172c9478c0d1b7623cc6408827203a1f0468d4f9597de445c73b869b1ef23c8ca8b4c3d8a423b0a623ced50c62368a5fdc81f2735545e819940d1d06525c7638c9b2a2e4dac7418f251afe3bfc748880b203232ec76b9280a0333a0c7928d7f1862326c664864520ce38ac6a4503597de326c7418ebf28d61a6c88b8f23235e40d4a068f2319363a0c65d8deb1dae4a4c40690191c4629d47638d8924d540667919018a06b33243229517206630c47928d7f203240d46a45517a81a388c53a8ec71b1249aa80cd40d292e4c447634ed79d0638ac1588ec3186240cc2e58fdca44b3b546d1cd59042a3cc66d18f30a2931ad46eb81b7249a2e8475e87fb286a45246468deb20ca48940428ed70af64fbc80c4ed78d6a337aa81ceff2a0538f684e8d9b1d05439e62e8c5f21cd4d3e2bd934ea433305c90d50039b162b1c80152d59ba6299c9204c17982e3aaaaa1cfe327212fbe750940c982f50447915421801e5082a06d40d182e32345f7954325aa11f475d92191c7a5034a658c1717d23b5c742946b2a2e2fec6238c3d1f2a38ac626900d17423514a999073124a46d27cacc33178e35746cb92ad1d763e546d38c8328564a346358e1d1b4244c27cad2e706b23e52623cbfb2a2e4b5423e8ebb243238f4a0694cb182e311c5fd92d508fa3aec90c8e3d281a532c60b8be91dae3a14a3595431c5640345d08d452a6641cc49292072a921b648824c47988e4b5423e8ebb243238f4a0694cb182e2fa476b8e8528d6550c6ea8c57124a4b9ca9996371f32256c7938e231da62d8c0a69074988f481c8828c471a9a4c846e44d4da5ce11dc61a8f95837a472a5fdcc1717d23b5c90c8e3d281a532c5e387c517f5545eaa192d508fa3aec90c8e3d281a532c60b8be91dae3a14a358da72a2e37540d887fb0aee3e54a998f4b20e63f446a68e1b169224946358e2b207e3fcc622906125aa11f475d8ebf0d36523c6ce8e3b1b0e3a22830d2750f8a234c28e90609b0f361c44b9050982f537c60b92191c7a5034a6592d508fa3aec65694df261e486471e940d29962f1c96a847d1d76550c73e94df1aaa4c3c90c8e3d281a532c5e392d508fa3aecaa18dfd28e250147f58de3199e4fa488690a52aa63054619946b1c3a24547938f6124ea1e947e44f61836e492c3fd8f61286a37245808fc918c20ce42bd92fb26b619143408a2d1dee478297dcc61067228c42bd935b25f628b40f48ef719b13d86aa48f21240e54dc8104e7d9cfa3d848fa8d712af251aca6187ff1e4e056c7e44cad995a4b9aabcd30f2a8640445d08d4507ea486471e940d2996537c8fa85a1097a55e4a728e9d240d49d6aa48f210b6a481aa06d2d508fa3aecaa18d5d243223cca068e7d24ea4c3ca6f8c17179a37e485e92e7186a4f4c9568359283e4b5423e8ebb217a4b9c6fc954324ea4c3c0db88f301ea543440182192316396c72b8c7d1a4657d4715954aa83f507c6eb8e5f00162e847c48ebd2172384c7ae93b91c463c5497f541f986a481caa4941f220a3fd45028fc8a5ff3aec9738c6b262a4bfa85ecdf924ea537c5e69543261e) (ReplayFast.packedGroup 6 0x52ec8c894cb257a306c60f92bf0f3242bc68d874f104e408c8128df71c16438a811d37d20454af68568fe11a824af43cc90af1a361d3c41391cb18623a0a9e6cec317c239547fc8fef1eea23946788fe11a824ac4a5d93cc99e339547fc8fef1eea46446c14ff997de3b0ca818e771ef23fe468f92c31fc21a6ca6c8e891e463aac5f08f75297635049588cf129964d1c8b74d419a820a946b7925727ce30f27fccbef0d363c8c75595031cee3de47618f751b063abc67a92e29e632fbc76195031eea39dc72a8e2317ce51ec7f78d350d363de47988fdf1e46347c75592e31d5e360a746ce8d14ce326a6c1d4291b0551ee53a8c9aaa07374ca8192d700163f426f8cdf128f53dd672a8f751ff2332c741940d1e02337472a8f751fde1a6c7918ec71ba63fe461a92d71f16326c68f8a6714ea3d2491c8e411c6a3bfc9e5800b2b7a3b0a665cd3519963a0a7bacf0125ae3dd469a929b1bae4dac64d92d51c8220349218dc8a6d750349b58d1f1e9233747638f230d363f947808f751a6a375c94d92d722525224a06936b1fc233747638f230d363f9475f8f751a6a4a6c78092d71bd637bc9d88cd11daa4dfc9db8ba119de3af49a78ec2a91338fc9d88e3527963b0c2bd94889c7f375c9bf86451c7d4daea068cdd1d8e3c8c34d8fe5186a3e2c7414f75a81a33747ba8be71e02374c9b58f011ba64b5c77f800b1fa14dae9b58c9a9eeb3b1c791869b1eea3f92780cf0118623a0a780cbef281a337473b8e551e024ea47f1949f1a6a3a0c9d48fe3230a35947c58fe0a30b39549d4869b1fde4a6c64d8ebf230a58dc68d93750bf2280c90e88fd0f8e37448cd90f523c607f483391a11bd63ffc87b4f019ff24b9c7f2869b1ef23c8ca4f8eab1d8e34d45f38ddb1e0250345f7949f1a6a33747918ec71bb62f9c7558d6526c23a249c08e371d86506c8568f190eea19b496c8ed5054a2f34a594f19a93e34d45f3938108060b446b28f191d3a384c47e91cb183245da78ccbe727023a4427d8f191d393c067f08bdf189238dc7618cf525c61dd47804c198bf2280c8cd4e378af64e6aa4fd1ab1ca54ea65f7940d230a337473b8e551e463aac76393a91d06332c64d8d3514ea376ca4f8eff1016412c71b8bef1cee15ec3ba866d1d863064a574e379fde3de44728d651d863f8471b9330a7533c8c72a963727523afc7f78d1b26ea3a0a9d4d3a917de39dc7bc93611d123c8c9bb8c09028a0d649288f711ada3a0c6149100a6ef4ddc5f7940d1b3234d49088f4919ba3b1c6e68e771ef258dc8c294111c4a11dc74e91051c6a385453a88fd1ad21edc9d290ff14223bbaa08d40d17de39dc7bc8d9519ba3b1c72a91cb1ee2388ca088e8327362fecb1f8e1b0af610a4a358da31da94dde76193cb1b3a44147418c2726ed4ea67f08f8b1d054dd6a068cdd1d8e2f9c8c28c9b14ce280c2fc8ccb1a6a376c9ba93a9101a3bfc664880b197637aca1a904b1bc21dd43368c9f2461332e8d58cca9b3346ac7fa8d99220948ee5f38ddb0af648ea66eccdd18623a0a66ece8319ba35bc86a94c9250d412e64d8f8320ca19146f58cc899bb435492a53a5a30a3cb474894111ba64e92a08cbef0d364e047448e771ef24d840968c9b293e34d2619ce831866368ca084c33a81a3c8ca168ec69eeb46ac6658e829b3346ac6cb8d9928161f4c7ba8e829e6314dc8564c1998724e9c7c58cf11a3d38fe71f906699e32f8496190ad25b1550e86a8e8324da30c416c940914663dc295ed2bd22aa2f84aa154119daa5042764ccf11d9135a611993b6a30b3a0c79c91851d853ce660e82b10672332296bcc1d2756474c68f51859c561b3461a91cb230a4b5c7f0847722094b5e5e78c1d082e4b5c79c86cd05623b0a60ecd35235630746658e82983b503460e8ebf0d363c8c7558d6928523954a358d3525ce3064a5d8f31299646447634d6997de307469a91ab1a3e3f847ef91af27f63b0c6198d68983b34d460e8c331fc246ac7158ff51d0644146cb91c09ad346ac7158fdd1fea3a0c882940b01aa35a466e4c3398623a0a7efcfdf1ca630cc7844c1d97de34d47158e77183a3b0c8258e211a6a3074761904b18823aac9af91ab1ca630c47414c41a81a395460e8ec318323fbc8259429188234d47158d9523823a0a620d35f187e532c8c894831d8d38867108fe51ef236548e08e82987f50345188c3f1882441469a948f2b6e3b1c0a68be70da23a344068e91228e393427d95e51d26386c9f08ed4a79b4644a654e21a356332c7414c1997de50348258d351c5639dc34d8f791e464d847558e89285249ac763957503823deca6594b11b6e4d24a4d93649ef70e347bd4c1d9a6a307471591ab18323b547108e371d7639549e68f230d363fbc71e8e551e461a6c7f78c1d1c5646ac60c8ed51c6e3aec7418ecf1b3630c484e906d1fba3dc405187cd0bc6389c366874f0f8a389416c8ec524b23f9468d87c71f42194c9af943d18de002c7e58be723c538f669d921d1c7a566470d80a30f9a3b149b18fcb1b3a3f9418f905517ce46ac7158fdd1d9e384c2ae92d51dd241c29b1ce551e461a6c7f78bdf243650a49718f9b2976532c59b93631e96256c7c4951517864d929e6d40d17be34d48d58e2b1d563cc47638e831b36427470d80a31e024b8a82acc311d05367661a86cd1fb9))) (q (q (ReplayFast.packedGroup 6 0x3cb647e807921414ab69568f2d1fde38ac6ce8d7927f53fbea068ebb1e5a380462f8c5d1d7e1a6c7f78d7329d62f7c9dd800b0ff62e841fa914b1ff6318ca044d79979e532482c8d7922015026a358c3510e650226b9cbcf1aba35cc82c4c639d7650340db8ebf0d3653ac1e4845b214223f40a08c6326ba1f5c6d291489e5b3cb4715942d29f6365a796cfef1e5a439c72b8fd0a9f74eac9bd4f2d9d7650340db92e71c023afc34d942d29d60f249dd8dcb08b61fec5d08f2d1ff653ec8508db917be395475d8f7511fa05041a78c6321f23fcc6798cd5250254dca35872b1f920f3c63585cb07f6491a7f7cd7d24a9540e25e845b29ca48ba5efcd1d26f54ab675d940d1d7e1a6c956940d1d763afc34d8bdf25663c8c7634bdf9dc63aeca068e071d7e1a6c5ef8e2b1e463aac7638d971fde540a5efcebb1c0e3afc34d8bdf1e721b446e981b7249a002c77f92409e7347c477f94ab1e723c8c75552ada55a4acc7918ec6a55b3aec9738ebf0d364ab49748e2b1e463e646cb8eab1fde55829fdd37b27f63f225e0c00b27e14ab675d940d1d7e1a6c7918ec6a5d34ba48738e5727e1365e6ae8d1d26f630c47b8835908ee4b146cb8d9f255a2f049434fef836e374c7f78f8e97bf3aeca068ebf0d363c8c76352e98da2374c0db924d00163bfc9204d35a3e234d49345503a3e23ce469aceff29553ce675d8f751d7e1a6c756955d26153fbe00587fb1dfe3eda75dcebb1eeb11f472ad40d1caa3dd47f7869b1e463ce469a950325d23b1a7bacf7517be320c79c8d352a063f84a41926b1f962f8c2c98ecd10062ea40098219231a39347708e5726be3ce460e8f751fa2492c7d58dbd1b7e174ca93939ea6bf4d7c09691ab243a577c9714be3a4d63c8c34d8ebf1fc22f8c5ef8be92a06520c7e592b117ea3ce460e8f752996360cadb8a311cba053497194b126be392474c8e1b08e24a2c76a4bdf9e72307469a95031eea49ac7f08bdf17c6520c7e5936528522ef44018ba9002608648c68e4d1dc2395c691935f025a48748d5934725b150a67f0950329063f2c9b2942917ea49ac791869b1d7e3ce460e8f75236e360c2d094cb14622494afd95b71d66056c2c7908ca36f3f845fa926b1e461a6c75f8f39183a3dd4a148d8326ca4b8ca658a312b6e52c40a6815b26be46dc74c87fb1cae37245168d74a3573ce469a812d24d63c8c34d8ebf23563dd467a8ec31fa63a4c76a4d23836e348a7f0cf391a6a46ac7f08c9b1f4a30c47fa91051b2e1f4c8e0526ba81a3ce469a950324d63b1a79cd40d1e724b5c9af95031d8e3a0caa18ec2a5af5034a818e5525ae3fbc34d8f231d8e3a0caa18ec2a5af4b5c6eb904b0ff63f42825d04b25364b5c64d8e3f1bd60a0c664937f03d232240054e3fa536326c825866d1c364b5ca818e3f199232eca1a8e1d18653ca63fd8dd727764dfc794504ba5364b5c6eb904b000e3cb47e84e83a81a3ce4a818e831d8e4d7c6eb92d717c23954791869b1fde4a6c82580071e5a3f42741d42d1d052f86a06857b1caa3fbca81869b1e463b1ca168e829e73503479c8ec319ea23945f08e771d0630a464d8e552a0643547638f230d363fbc75f8fcb1c463dd4a5d93011902164c8408e1b0eea19b496c8d4125294c0676188e517c2532c6c192b11a823f8279cd40d1cee326c72a950321aa3b1c791869b1fde388c7ba857b1e724c046b28fe118f60d7c7698be4a603503479c8e552a0639dc86a8ec71e461a6c7f7857b1936388c7038f75243a4c044058ed306be2f9273bce83281a540ca418e771fc239547638f230d363fbc94d8f751862326c6a4835f1c5623947618c7b0af63b4c5f24e779aca3a0c6188d48988f35946969251220a0724623550397de540c73b8e5517ce3fbc7bc869b1e463aac7988f750da23654a3d8d351fbe04b468f9361285255d47448f7b299652c46db94ab293642d26cacbef2a0639dc72a8be71fde3de46ca954f17de1b4472a8be71fde1a6c7918eab2a0639dc7bc8f311eea376c98892fd08063bfc748939b1e9a202c547927f21f23ffc74493611aca3f847bd94291ff1553e69a812d23823a0a85ad34918933b9c8734fff9ffe326a5f3cbe718923dd47988a312a063bfc34090b517de553c74884fb101a3cc4a818f751e0e553c79895032476540c72990daa477532c91d8c3f1ca64d7a61fcc3f1ee93c1e75f91af0d363c8c75594291e0e3fe285acd1f1fc242d47a48e371a6a307468d91ab1fea441471a940b142238748664e3797ce3cc46ed8e369fbf34d48d58fde9ff3532ca5892e29ca73cc491d8d352356394c6188e82aa9f398c0098f752a9e3cc268dcbef1a6a46ac68f8fe1216a3f7c7fa91af220a346c3e988271ee13cc6a818f751caa3b0c7988ff91d7e3fbc9e6935f1d5633c468f8fe11e9233bc6408e8d0b26100c7318013203a02dc31790b51a361d3c6754cef97de540c9e6935f1d5633c468f8f491fc239547fc8fef1d7e3cc47618f750da23124a5d84031d22532c27d8cef216a33ac709874f1a36053483a901f1c36382418f8ed519363a0c6d193051d6e30641b8865903ce38d47138cd715c244ea85acc311d0533ae6778ceb239642d48d588271c6a34d474e8d1b0c8a30629e6ce551ff23fbc7988ec329b24f347558d3b27023dd447290ad1dce100c1688ebf2a06) (ReplayFast.packedGroup 6 0x4b9c73180131dfe202c40691431a2e334c7a790b904fe35948ae512f9a3a4dea8aed6371e4d334e6698e9c9f374c34731801318ba317c406936f229543ce87992ad2b163e6c8ae92e718ba317c7119311101a452c65591090d363c4489750f39a3a4dea8e9d219255a46bc84493f12995457662e8c5f1c464c44406914b1dfe202c74891090d36457466a91af23a643ca8aed46b22ba4a246358d5907f631845e69100a2bb46bc884869b1e4648649108eab27e24084a658f6922aa46b45e6915d20064412ac5d2ad2b163f9c96692c71956442434d8f231d8e3b049724fe7a2121a6c7f38c5f18ba4ab48f892e51a6a52ac4068ec1229534d6884869b1e463b1a8f8d1090d3647c469a9109255a1a6c77392ad0b4212f4884869b1e4646bc90c8ec70da252ac9938bed1dfe3a44a35895b1bfa532c60b8ed91aaa2f34a558e911dfe202c4068ddd1bda33cc5bb90652a1e49f470d83771c1231ac73a94b3242238e46238df11c3a5242a59d4b3240d3b6681090f3018e3c9c6b288fb104e3b62773cf1125cd47c6884869b23e24ab47738ee322121a6c79191af24323b1c5f6946b27e2532c8aa8c171b662b1ca7f4ee7a25e4b9a7f3cf231fce3b1a754c5a1277d4b1611992c4ab174424956869b2b16317c62e9109255a5474985930d101a3bfc731914b1016004c754930d1cc6004c62e8c5f101a452c77386d111e63abca248c2b2a1a4b9c70d87751c16384c81b946a9d533aa46f492e7179e30e4a51841720b231ac6b78d7f1e8a53448518f792c7e051490c924f1a622fcca868e131dbd3aa69868e630026100c7548c5d18be20348a586d11aba4dbc9738bcf235e4dec6ff8f48ab173c8c76391af17be562c8c8946b18625274792558ba5ce41646b78d9f2b164b12a4ed49d1b3e4b128b7d16f1d5e5124a5585a12bae535c4068e911cc64d149d68cbd0026371ca6292930e9654327a2cddb13d23d126f4d30d1cc6004c9b74d179bb640849038ded20ca345c40f8de89bff30d498e8dff293a301c7938f851c694c2e884869b1e463b1a7f3c6d118ba317c7f394ab101a452c77384bd185634745ef8ecf06be031ca358f27186223ec4138ef29fcf4ab48d791090d363c8c7558d1d2112532c767921ba35e1b4490d91090d3652c49f88fe71a624c2c92093c9097a100c22d94e4a113442434d8f231d56486c7b49155235a400c5e6915d25893e6e884869b1e463b1a760d4ab1dfe256c2d0880b277e51ac40693df10164a247608c6aa5cb442434d91f125ca4424a8e91af24323e6c90c91af22121a6c84486d11bb612f461189e9248220342018e9109f635248a8835f29ca2f9422d857b1d1253649035089a8d64fc43ff94cb182e3da45f74f9ba5ce2f3c82c92d32c7e35bca658145249e305c563915497df2f348804d499aca30c46a452e5a2121a6c7918ec69e2316846ee8f23235e3b1ca558eff12b6202c9df8f1128d618146308d59113e4e9ca248e1b06ee4b92788cc6b02d23c429dfcddd0eea27a49df54b3854a52ca6fed46b1bba37f4a918bef18d63e6c0b49088a3e347c49348eff1bb61b44920512f979e357488492ad2a3a46bc90c92d32996305c7b4915522ba362c8018ac7225e44b4a7f93d9254248ac6bd52d3979e4b4c6988d8b0d4e4fe29f8d4b117de34c2910cded19e649f49108c6b1c1231846ac8bcd22012fb63688ddb13d249044068e9117da43cc8e9c6d11bb6490474884fb13d220345f68403097a0d7ca728be508b615ec74494d91e9d4ab6884869b255a3c8c96391d327e23b1c91a8feea7e32f049f88eff1f6e1fea90ccebb2431305e75d8c1723592fbe75d915717dd4f265f78ebb27915036a068ebb23b5318675d8c61223e3afc34d8f231d563234a6f931f1d42532c97094f31cf1534675d94d0a827504ca06555d9eea55728d7cebb235e2fba834cf7518c241a2a5fcf75297d4a865dd92a098d73dd463552e79d764b9a884cebb1d7d3b1e763940ca59b3aec9664f279eea3c9aa35cebb28d53a267448beea6333dd498c4bb997722eec8844e8b9d162fba622cebb281a3afc34d8f231d8d49d67ba8477104e38d47938d0918315526aa49275240e311425793aca9a7484490352ada55a534c91ad4eb246a318c691954721ce157c75d88f31a46375c7718ba11d7a002c7c487fb1c463e0c6f58f75179e19b4a86857b216e4c544329007197a488c9c59020a1cf157c5ef5235a46a439c72b8dd71fa148d62af8bdeaa8f3aec0058f8925ce551c26b946a98c7318c8738e571d762fbc75f869b1d6a48d2a75c55f29d54a266f7928898c73aec6318e011d7e1a6c75a90111d7606dc6eb924d17423af43fd800b1dc6388c7c18ffb1bd540465ef8c23292e30e4a359011281a380400583f52a06504a808d3bb202240a26f5c4d728d53e0e8328f831bd637b46e48645245d3fee7ba866d2631318e75d8bef1d7e1a6c75a8c631d76380475f869b1ff6375c6e58dd517be30948144ffb9d7606dc75f869b249a002c3fd8ba11ff65024a168ebb281a4b9c7008bdf19aa48bc5b48d78a813135ca354c63a1ce395c91ad3bb24693ad671594eb1d6a447aa75cbdf27564dea6bcd41308b623f485054d3a55a388ca69940d1d764ab47118ebf0d3606dc7918ec71ba648f477f800b1f1d534e75d8ebf0d3647c49348eff29a5)) (q (ReplayFast.packedGroup 6 0x1c6c6798dd719aa37b43eb87fb1e52487c9b686b5233945468d78be922a2377c771958322121a6c79155839d56560c771902f101a451463e84030da24cdc8cf81d32bc2463c9ce8f26a33f40bc99b8e9d1d9e467c77f8dd321ca43bc61c9020a33f481c8cf8d63279644aaac1d46b29a2560c88d8c8f25b1560e622958322121a6c9c894cb191e45526efcc4522a2377ca3592e7266e374ca888bdf1862053c7928e691b3e5524b0b8f20991f323c622518f991a463c72d82c70bf242bc60c96030fa2405aa88cc4522a2377ca3592e72a22560c884869b27223c8c7558daf17d232349738e85178e0f1481692b125b21764aae8dbb195536bea658daf17b24552767cd1d1d9d377e9738ddf188a57840e9835f205e3a4427d8be51dfe0fb4201880d2a221b4499b95dd2abe237c29790d121ea133ca7255e1a05e2034a4995e0a2a3442434d8f231d8d43964068eff292643926d7cbe9188a3aac76392b12b06532a6efcddf188a40bc4068daf25ce320c8a88cf3229a174caee4c8d991a31125f4cbe91889377e6ef8c45988a4c5c95c8d9124a9311695c80c9262d4ae698b92b9025a311470392b9262e317c62e8c45257232049204c5fa5ce317ca5c946a98bb4ae498b812d188a4ae462e90b49c0f4ae470391090d363c8c763520f804e072c9074e07a62e04b47039173262e36345fe937aa483442434d93611d1237340e08f87248215146245173a62e4b9c36888f3190204b4884869b26c23a246e68f869c0f3174a3593171c0e442434d812d22e64d84a658ead1e463a2490c93491d564fc285ace0722121a6c9b08f231d12486475590b4a6f74c5c6558c2126f634945dc4c5da62e04b462fc6d118be317498b8e2922121a6cb0793611c0a3a246e6956f101a100c731914b1e9a464c25e845b214253948ca90eb1a26242c93752b9a57231146cd91ae987338aca5c946b187228149848ff51ac63dc47ee92f5132e4ecc7184d639c5228146b152f5a5ea534c53381d325aa3d2493a84029b374c5c6cd951d28d6243488987ff250e304469894ab1ea63122698d2191ae234c2907d20f1e9145ce8b99316a57346bc95c8e2b22121a6c7918ec717823bfc81752b9a572442434d8f23235e486475592b31d8d38c62da84af1c614acea8e946b25664c5c73d951d28d635549598dd327f6558482f81b7013a3e3c3fd94931f9139ee73d94cb22e72bec8b953fba3ea4fea6aacd55262e364c9f4905fa566532cab08f5322a9364e6c9905eaa3b317c62e902f101a452c0db95dca573442434d8f23235e3b1c5e086d11dfe4ae282fc4ad20bd4c5e98b951d255a34b66c48d2d04664e84895cc21195644aa98bd2ad262e5472962cd2d25894ab695691aeaa3b54746ae93df0da24ab48d78c5f18ba38ac884869b26c23a246a1880d0806452c22d96369abb547471592ad22121a6c9738d5d262232048d793611d1237347e653119c564c4491e8e231b2d48f698891090d3638ac95691af26c23a246e686d125ce317c62e923d101a100c8a58f4d077a116c8508d09275a4d248e9908927de4b3a6aed1090d363c8c7635637ac6e3c9c5e78d5d263a30d45f5886d232a0534a3588731f76472c7ee847713fe053c610918324a244ac5dc8d6f0de644ca9efd1090d363c8c76353119c564424956869b235e4c444f48f2324324f7c755880d29564fc2988ce2b255a44248d7936125ce317c62e869b262220348a5931108063d34748880d1bb63a241de845b1e5a454466a9220a16b4fc485a94aaa7e34fc49ee94caaa3b4424956951d0d36562c711912f278a562c8978c2918be317495690f322de4c34406914b17a24c34731801326dd2f465e892e718ba317c986880d22963bfc4ad880b1d5223cc73180131f9e2f3c61191092a3a46bc90c963f028a4e9c90394ad1aca3aec6584d659aca34c46c5925097a351aca688bd1261a3a4440694492bae535c2d08377268a32f4a628dc897a348649738bd11a6145be884869b1e463b1a9e2cd1d1e463b1c8d79219278a23cc8b790d91cc6004c8c892e7179e58fc0a293a729a63f3c90d53c59a3a3b3c8448c5f18ba52ac4068403229612f42d094e5029e51aa8c8d1912437053ca355089a55a46bc884869b1e463aac844921b29954e9e9d393c529b543ce6148e2318be3174884869b21e64c44406914b1e22388c614930b18ba317c988880d22963bfc4058f69251231ac6ac8c61179a44027b4d1090d363c8c7559219235e4fc4a658f6917de46b2788d2e71e222f3c884951d0d3645a47bc963f028a3c8c90c8eab25a6532c8d69155158e515a985d3111dfe202c4ad8c5d18be20348a58ea922121a6c7918eab243246bc62e8c5f262220348a584bd1cc6004c74884fb0806308c8a894e506be486c22d8be529963a249858e1b0cda46b46a894fea61745549b794caa1e7442434d8f231d8d44be89790f32b16388c956930b2286317462f930b261a20348a58f9b0eea51227cdd0f311e64c2c62e8c5f261a20348a58e6300263f3c7cd92e717d63bfc405958b22124ab434d8f23235e3aac7a78ddb1c4637b48328f451c3631aca10937b1c723c247644f4f9e9e4dec9d392c3215a53828a1cf9b29a24b9c62e8c5f261a20348a58beb1dfe256c2018f4d11e6442434d8f23235e3aac8a193a729b25384ad08e88a287) (ReplayFast.packedGroup 5 0x6c491af1d224c8c9284e91a35e34b47485323a35e3a4406193229b133a446c491ae9d233a44884869b17d23114884869b1d223d7c7918ec697d32fa462291af0da2442434d88f318fe3b8c973943f20264d847448dcd1f0d2fa67918ec69dc73b8c6228be922121a6c7918eab0da231fc96c91af188a31fc7e68d7d1bb64b145fe52d9a5b25344af18d3e9d232fa462291af1d224faca3593911b4e442434d8f231d563b1ca558dd91dfe256c5e794cb2562410467d957d06ee3a246c092c526c1410677f895b20814b168d7812d25892f3e5f48ec729563bfc4ad8dd9179e548c63590392a124d5467d53eb97d231149c88e9122121a6c7918eab1d8e52ac6ec8eff12b6202c9f58c45235e52ac77f895b1bb2442434d949b235e442434d94d90b523a24a1287992baa3c9aa4dd49b1d124d8483992d1124a3474a6953eba9964ac49f58dd91faa534c8d789ed22121a6ca6c941b065e3a2471592b50f324efa7eacc45235e369c884869b1fa934769078d1ca9373114a558eff12b6369cabe5039a35e25a42d490389d232fa4973939122121a6c7918eab1d8e3a4462294ab1dfe256c368949b20813a4695894cb188a52ac973880d1d22557c8d78be9178e34f427d92e7297e573470d8775143e31ac6ac91011a7208546108bb8aabf51aca91955f18d5404e80991aea08331148d789ed1b4e442434d90411b0255f47445041a35e2ff4a6d90409fab3f546c68d811a3a47cc7444fd5a35e31145fe920f20e634729c8d1090d364e447918eaaa7232fa48d791090d364e447ea915525b234f4a654fd5a35e2fa4a588fd4a35f46bc8a88c8d26d251ac9c48d6d297932366228c8d1bda4544a16946b292e522c5ef8e01281a23f465592e719063ff43cc943b20d14da69b48e291d9e375a9b4cbcf186a4da26ebcdd70dbe3a7471187d71ae640826ebcdd722121a6c7008ffb2632504c6f795a727753b3e5e78c351d9e4da69b48bdf2992586a767ce29188a3b3c36f8dd72b6236ac6354e299c5238ac9d587a529d63674a694dab958636ac18f866d1bde392a767cbcf186a3b3c66a94c90abe348266ace9d19a93b3e9b48ece99ab3354810542da2a250b4a7d936917bd53ee65594fb1bda1b7c6eb8fd1191a4b9c8a8800b0ff62e847c48ebd1de23e0c3ba90689bdb442434d91511d3a37b4a35949729163efc5ef8e8b188a375c973946b292e40846798c83297a135c6b6926d1f1e0b6400587fb23a2557c63583fb220230447b88ef31c56384c5198cdf1026233c9034ded9d3a4b9c8a8942d204233549b48ece99ab)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000000040180010000018000060440000000040401800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000000040180010000018000060440000000040401800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    exact eq.mpr (j18.mpr trivial)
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
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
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
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [5,8,34,47,48,58,66,102,106,113,114,135,136,160,175,176,186,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b24,b29,b33,b51,b53,b56,b57,b67,b68,b80,b87,b88,b93,b117,b120,b121]) rfl
