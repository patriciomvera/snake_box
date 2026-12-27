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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 43433863553039)) (leaf 54532587)) (.fork (.fork (leaf 53017886822) (leaf 1262776220732490710621275799678)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4538773)) (leaf 629)) (.fork (leaf 53823291506) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 51133264076869)) (leaf 134705812644067)) (.fork (leaf 4342103) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4456857) (leaf 106115557138605)) (leaf 85218258313243)) (.fork (leaf 59928820162629) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 123709085573325)) (leaf 62129453998121)) (.fork (leaf 1252872095844639916863203786938) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4292893) (leaf 141303956119769)) (leaf 111610833232003)) (.fork (leaf 4407711) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 62127843434573)) (leaf 1084509830362490931464203714614)) (.fork (leaf 70926889607261) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 54843921)) (leaf 54680061)) (.fork (leaf 1163737994057491022556762914902) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 137997233135739)) (leaf 4538839)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 138003542139035)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 53331750395921)) (leaf 445254361817)) (.fork (leaf 4522431) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 139103322218709)) (leaf 56171187)) (.fork (leaf 4530727) (leaf 4374825))) (.fork (.fork (.fork (leaf 43756789853) (leaf 66524279119897)) (leaf 31339772813337)) (.fork (leaf 4555201) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 861672761804897222335639683100)) (leaf 52229017165851)) (.fork (leaf 469013799703) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 51809779796) (leaf 68727732084829)) (leaf 250)) (.fork (leaf 70927023611969) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 119311307448473)) (leaf 4440557)) (.fork (leaf 56187573) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 40132468775) (leaf 99517815234611)) (leaf 35736342700049)) (.fork (leaf 455456154355) (leaf 34638307647519))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4424137)) (leaf 615)) (.fork (.fork (leaf 53565813) (leaf 33538661785629)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 822053844696854088489839919116)) (leaf 141304224555201)) (.fork (leaf 99509359501333) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4358523)) (leaf 57088803)) (.fork (leaf 55528894341157) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4211031)) (leaf 74225826193411)) (.fork (leaf 4497955) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 85214097530899)) (leaf 53778831)) (.fork (leaf 4473237) (leaf 53002939))) (.fork (.fork (.fork (leaf 54696447) (leaf 46734412161093)) (leaf 4571547)) (.fork (leaf 35738356228129) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 118209782145159)) (leaf 4325749)) (.fork (leaf 53330676293663) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4292987) (leaf 118207768879239)) (leaf 4325655)) (.fork (leaf 35738356211759) (leaf 131404458745903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 92919001391241)) (leaf 4407759)) (.fork (.fork (leaf 4489697) (leaf 55531042086981)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 457335431929)) (leaf 96214716899343)) (.fork (leaf 70927023825015) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 70926621089889)) (leaf 4555181)) (.fork (leaf 137997233119323) (leaf 713101823203226734181224775696))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 4465183)) (leaf 4227357)) (.fork (leaf 138003407855771) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 140203773255855)) (leaf 1247920940039705215139034103928)) (.fork (leaf 70927023349823) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 35736342732825)) (leaf 599)) (.fork (leaf 4211023) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4227369)) (leaf 58384685)) (.fork (leaf 58022805) (leaf 442032743119))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 1188490447982663666200514658400)) (leaf 4243739)) (.fork (leaf 123709622493385) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 29 10 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 57596769)) (leaf 4309317)) (.fork (.fork (leaf 53332690051161) (leaf 458677773053)) (leaf 44535120453701))) (.fork (.fork (.fork (leaf 460020114175) (leaf 767577834835439091427274276902)) (leaf 822024830477183337389646970892)) (.fork (leaf 122609976598687) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 841863304062557166928214507588)) (leaf 139103322218701)) (.fork (leaf 4276505) (leaf 4424141))) (.fork (.fork (.fork (leaf 54352341) (leaf 443777786579)) (leaf 671)) (.fork (leaf 48856629288) (leaf 4538761))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 478275953455)) (leaf 70925010313305)) (.fork (leaf 1119166711812874212685653246020) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4522395)) (leaf 99513654485013)) (.fork (leaf 4260169) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4522453)) (leaf 114912455172233)) (.fork (leaf 99516339658901) (leaf 4227345))) (.fork (.fork (.fork (leaf 122) (leaf 141304224768237)) (leaf 4407803)) (.fork (leaf 458812007165) (leaf 112706183602245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 135805324288227)) (leaf 139100905971885)) (.fork (.fork (leaf 4374801) (leaf 56924943)) (leaf 56859399))) (.fork (.fork (.fork (leaf 455724622579) (leaf 96211495673871)) (leaf 58383297)) (.fork (leaf 123709085556881) (leaf 51129237069837)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 57072417)) (leaf 1143928535060736335292688089166)) (.fork (leaf 99515801968661) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 69827109511223)) (leaf 470758843163)) (.fork (leaf 4506001) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 78624276406403)) (leaf 46732801122309)) (.fork (leaf 812149115309177476872504115208) (leaf 681))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 117110136348821)) (leaf 4596271)) (.fork (leaf 136901614297269) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 1218209169838954549289179250796)) (leaf 4260161)) (.fork (leaf 1143928535577249675705230868558) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 57056031) (leaf 87421711769627)) (leaf 57269049)) (.fork (leaf 68727329169461) (leaf 62127843434569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 4292929)) (leaf 4309361)) (.fork (.fork (leaf 67626206978075) (leaf 473711993635)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4506029) (leaf 461630923525)) (leaf 461765157637)) (.fork (leaf 4456905) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4588003)) (leaf 123710025179351)) (.fork (leaf 4473267) (leaf 56711925))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 693292363247137775041065943048)) (leaf 4473301)) (.fork (leaf 4555177) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 95118293082253)) (leaf 57645927)) (.fork (leaf 92918464454791) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4489723) (leaf 58384737)) (leaf 42336097181701)) (.fork (leaf 4473335) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 438945358537)) (leaf 136904298930377)) (.fork (leaf 66526426865689) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 66528305913909)) (leaf 24740957888517)) (.fork (leaf 4424149) (leaf 62129722662957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 673482904471784551806394269704)) (leaf 141304358985975)) (.fork (.fork (leaf 4276601) (leaf 140204577906811)) (leaf 4325717))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 30239724216359)) (leaf 101717107974313)) (.fork (leaf 110511187435657) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 35738356146207)) (leaf 693292364427837485998026178568)) (.fork (leaf 44) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 29139004465157)) (leaf 463241732871)) (.fork (leaf 37934560485379) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 881482221023039860632889884708)) (leaf 95111849811981)) (.fork (leaf 44535388905489) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4473303)) (leaf 4424093)) (.fork (leaf 583) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 4358445)) (leaf 51944013910)) (.fork (leaf 4211071) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 4489613) (leaf 931005867666333557036501762104)) (leaf 5218911)) (.fork (leaf 56531679) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 42951385169)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 118208171532423) (leaf 85218258296859)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 42334217674757)) (leaf 110512261111943)) (.fork (leaf 641) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 58384753)) (leaf 53332690001951)) (.fork (leaf 96214716899367) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 46173003905)) (leaf 136901614280857)) (.fork (leaf 4424129) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509502063450554376) (leaf 4456951)) (leaf 457066963705)) (.fork (leaf 4243837) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4243787) (leaf 34636696870927)) (leaf 134705544077493)) (.fork (leaf 76425118900227) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 4489645)) (leaf 35737953542169)) (.fork (leaf 50601672770) (leaf 4571545))) (.fork (.fork (.fork (leaf 4424185) (leaf 836910939368709853920291733522)) (leaf 4301323)) (.fork (leaf 85214231748619) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4391293)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 120407060602907) (leaf 62129722695761)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 58219437)) (leaf 931005867666333555936184696888)) (.fork (leaf 4325697) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 911196409186092210183895384112)) (leaf 87420906365063)) (.fork (leaf 4440475) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 53762445)) (leaf 53582199)) (.fork (leaf 55530505150469) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 762606125262424593148619816980)) (leaf 1015176725534081272640691126410)) (.fork (leaf 123709622509781) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4571541) (leaf 4243781)) (leaf 1153833264669796396540917596242)) (.fork (leaf 70926621089897) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 123709622460617)) (leaf 45631544647683)) (.fork (leaf 45636067449) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 51129505521691)) (leaf 822053845287149898848545570828)) (.fork (leaf 35737953558581) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 29139004497941)) (leaf 139103053652125)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 53975463)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136903762043093)) (leaf 4342043)) (.fork (leaf 4432411) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 124807791796355)) (leaf 105015105675311)) (.fork (leaf 136905641205941) (leaf 4473289))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 61027123585063)) (leaf 139105067180253)) (.fork (leaf 58384761) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 101717107974297)) (leaf 4506061)) (.fork (leaf 42334217707533) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 4358521) (leaf 55040553)) (leaf 30238650343447)) (.fork (leaf 931005867408065628105368862776) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 66524279136309)) (leaf 53332555767885)) (.fork (leaf 57105189) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4391269) (leaf 110512261243017)) (leaf 4506085)) (.fork (leaf 1059748007188411278803332268172) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1025081454921766890906921844766)) (leaf 99517413531813)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4456849)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4276597) (leaf 4571575)) (leaf 85214231765019)) (.fork (leaf 95117218521101) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 136904835670185)) (leaf 4440573)) (.fork (leaf 1247920940039705221736103870584) (leaf 4243789))) (.fork (.fork (.fork (leaf 4538779) (leaf 4506057)) (leaf 139104127393965)) (.fork (leaf 51132727140365) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 47830836387863)) (leaf 98)) (.fork (leaf 444985893593) (leaf 4235779))) (.fork (.fork (.fork (leaf 57285435) (leaf 57219891)) (leaf 18144022437905)) (.fork (leaf 99517816021045) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 70926084087889)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4489725) (leaf 39192829977))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 732911281978543932467369508872)) (leaf 56351433)) (.fork (leaf 4391241) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 123709622395033)) (leaf 55401045)) (.fork (.fork (leaf 31339772813353) (leaf 871577492225609516479219892256)) (leaf 55827081))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 92919001325703)) (leaf 4456879)) (.fork (leaf 123709890896077) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 95110776004621)) (leaf 911196408632676376074215096368)) (.fork (leaf 4522423) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 58039191)) (leaf 140204444672231)) (.fork (leaf 55073325) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 140204578824415)) (leaf 1183547452611514839355532492894)) (.fork (leaf 47834058006599) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 4227393) (leaf 1109271653573455062323789299776)) (leaf 4489675)) (.fork (leaf 53331750035473) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 66528037642341)) (leaf 4342049)) (.fork (leaf 53332689936415) (leaf 133))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 1158785629363652716749034913876)) (leaf 119311307415701)) (.fork (leaf 871577492225609516479488393248) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 42280214599)) (leaf 96217938911367)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4489665)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4342041)) (leaf 105015105904687)) (.fork (leaf 4588027) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 66526963769429)) (leaf 136905775440087)) (.fork (leaf 48051224604) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 53332555702301)) (leaf 4358451)) (.fork (leaf 4325725) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4506059)) (leaf 54876693)) (.fork (leaf 673482905652448238364382035976) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 5021876)) (leaf 4571537)) (.fork (leaf 112711552868493) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 14844950634499)) (leaf 4276521)) (.fork (leaf 136905775308983) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 4260113)) (leaf 141304224751809)) (.fork (leaf 4538783) (leaf 475188568873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 54712833)) (leaf 66526426767385)) (.fork (.fork (leaf 123709622493337) (leaf 585)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4538837) (leaf 140200686117047)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 464449839883) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 40266702889)) (leaf 1208304440598833875861399470184)) (.fork (leaf 99509896388629) (leaf 47245819920))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 66528037642313)) (leaf 455590388467)) (.fork (leaf 4587985) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 926053502751125314043747418166)) (leaf 99509627953173)) (.fork (leaf 4358513) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4342101)) (leaf 4456953)) (.fork (leaf 58399683) (leaf 130306960662733)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 67626072694811)) (leaf 136904835801289)) (.fork (leaf 4407767) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 4538769) (leaf 4489631)) (leaf 110510650499207)) (.fork (leaf 807196751205662006868798095366) (leaf 4292961))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 2698708711537573147103288501221146424141955106)) (leaf 4227353)) (.fork (.fork (leaf 58384665) (leaf 4555257)) (leaf 4538835))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 861672762837914890463374573596)) (leaf 653)) (.fork (leaf 68727597867061) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 443375084243)) (leaf 62129454227497)) (.fork (leaf 95115071037453) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 47380054034)) (leaf 792339655980340863884071403552)) (.fork (leaf 48934106505241) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 451026428647)) (leaf 70926889607285)) (.fork (leaf 58203051) (leaf 4506087))) (.fork (.fork (.fork (leaf 4325659) (leaf 68726792429613)) (leaf 53332287332425)) (.fork (leaf 83022322917507) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4342039)) (leaf 87421443301511)) (.fork (leaf 127007083520135) (leaf 70926084186217))) (.fork (.fork (.fork (leaf 4440533) (leaf 7129)) (leaf 4506063)) (.fork (leaf 792339658304644129070137081888) (leaf 4456935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1084492905179650891422031331382)) (leaf 72019286728707)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 70926889590881)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 454113813233)) (leaf 4210999)) (.fork (leaf 4473319) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4473337)) (leaf 98416693764227)) (.fork (leaf 141304358985951) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 56367819) (leaf 4366867)) (leaf 56138415)) (.fork (leaf 56908557) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 53331750363153)) (leaf 54494462076)) (.fork (leaf 4292909) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4563499)) (leaf 53942691)) (.fork (leaf 4506031) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 57990033)) (leaf 639)) (.fork (leaf 117111747322053) (leaf 4276553))) (.fork (.fork (.fork (leaf 4342099) (leaf 137997098901595)) (leaf 732911280207620468745741565960)) (.fork (leaf 70926889525345) (leaf 123709890863261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4555259)) (leaf 68726792233005)) (.fork (.fork (leaf 130307497500845) (leaf 109410601984131)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127005338443943)) (leaf 114912858317001)) (.fork (leaf 4243811) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 35736342749209)) (leaf 45501833335)) (.fork (leaf 1134023806189555049689116655690) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4407775) (leaf 140202699514015)) (leaf 123710025162911)) (.fork (leaf 4358501) (leaf 59930430972003))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 39058595863)) (leaf 4587977)) (.fork (leaf 141304224751841) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4588005) (leaf 48934106112023)) (leaf 841863303177095435342177665044)) (.fork (leaf 85214097530891) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4243741)) (leaf 120407194820635)) (.fork (leaf 4325729) (leaf 57730333745223))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 89619258433539)) (leaf 4391281)) (.fork (leaf 635) (leaf 96216999387271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 56695539)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4227361) (leaf 980510172086854270676569718796)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 469148033815)) (leaf 123709622509769)) (.fork (leaf 136904298930329) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 688339999733990172990103502854)) (leaf 4309253)) (.fork (leaf 4587981) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4555261)) (leaf 4440493)) (.fork (leaf 4424105) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 55974555)) (leaf 29140078370853)) (.fork (leaf 453979579121) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4260137) (leaf 990414902064898750246649167888)) (leaf 56892171)) (.fork (leaf 1188499817268455153417153937504) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 55630449)) (leaf 4530727)) (.fork (leaf 4571549) (leaf 54483429))) (.fork (.fork (.fork (leaf 4571585) (leaf 633)) (leaf 1119161876109595754168954421316)) (.fork (leaf 473846227747) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 121509793800333)) (leaf 135805189939383)) (.fork (.fork (leaf 54663675) (leaf 4407779)) (leaf 55024167))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 44535522664463)) (leaf 70927023743073)) (.fork (leaf 52212482138) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 57730333745221)) (leaf 846815667870933741150711365654)) (.fork (leaf 4243795) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 18144022454287)) (leaf 1129071441495734758279361364040)) (.fork (leaf 130305886871749) (leaf 4473299))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 466060649233)) (leaf 58384717)) (.fork (leaf 113811198697607) (leaf 4522493))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4260209)) (leaf 123709890928845)) (.fork (leaf 473577759523) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 123709085556937)) (leaf 4522491)) (.fork (leaf 4235779) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 54499815)) (leaf 4506089)) (.fork (leaf 69826572574767) (leaf 96210421899279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 68725987057749)) (leaf 4424165)) (.fork (.fork (leaf 42682916941) (leaf 106115288703129)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 1178586625400023222798062420060)) (leaf 469282267927)) (.fork (leaf 128106594902153) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 139105067032699)) (leaf 35736342749201)) (.fork (leaf 457201197817) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4587983) (leaf 140204310323383)) (leaf 1143928535577245169356555534414)) (.fork (leaf 46734143692805) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 48934106603545)) (leaf 645)) (.fork (leaf 51407077454) (leaf 5021748))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 56875785)) (leaf 4596271)) (.fork (leaf 4538777) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 127007486189767)) (leaf 439079592649)) (.fork (leaf 1079557465668652625655670014100) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4571561) (leaf 34637770743847)) (leaf 4309293)) (.fork (leaf 101716973658265) (leaf 4538781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 100615985504407)) (leaf 5014110)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 47832447000599)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 70927023808609)) (leaf 4399639)) (.fork (leaf 58384693) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4243717)) (leaf 53331750412361)) (.fork (leaf 64328477483107) (leaf 4440517))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 57629541)) (leaf 67626341195803)) (.fork (leaf 101716973494325) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 708149458509379421723259224078)) (leaf 4391267)) (.fork (leaf 461496689413) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4440501)) (leaf 4555235)) (.fork (leaf 655) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 87421577420827)) (leaf 4588001)) (.fork (leaf 44535523123217) (leaf 44025258081))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 56515293)) (leaf 1064700371882249584611865968782)) (.fork (leaf 4342093) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 127008962797667)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 4325683) (leaf 4243805)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 673482905652448238364382052364)) (leaf 140200686117039)) (.fork (leaf 120406926319643) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 85222151577731)) (leaf 57730333810761)) (.fork (leaf 575) (leaf 4276579))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 118211393151111)) (leaf 118211393167559)) (.fork (leaf 140204713140347) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 441898509007)) (leaf 68725718556749)) (.fork (leaf 53330676293661) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4374829) (leaf 72018481422339)) (leaf 55056939)) (.fork (leaf 100617059360903) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1138976170440675999679115264076)) (leaf 4325661)) (.fork (leaf 141304358969569) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4506083) (leaf 4292941)) (leaf 41877512257)) (.fork (leaf 52883652708) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 140200686117023)) (leaf 4325759)) (.fork (.fork (leaf 136905775554777) (leaf 841863304062557166928214392852)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 139104664461493)) (leaf 53332287299617)) (.fork (leaf 437334549187) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 123710025179345)) (leaf 127008023060679)) (.fork (leaf 140204578660475) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4309347)) (leaf 125909315919971)) (.fork (leaf 105015105871919) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 55531042054213)) (leaf 4440531)) (.fork (leaf 100617059377319) (leaf 4211015))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 86322064891931)) (leaf 4227333)) (.fork (leaf 101716972740661) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4292989)) (leaf 131407277777123)) (.fork (leaf 693292364427837485998026178580) (leaf 4587979))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 127005338427527)) (leaf 54335955)) (.fork (leaf 4309265) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 66524816023605)) (leaf 4210967)) (.fork (.fork (leaf 55614063) (leaf 136904835899561)) (leaf 4325657))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 625)) (leaf 53330676293649)) (.fork (leaf 31339638497305) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 26)) (leaf 40669405231)) (.fork (leaf 4391295) (leaf 53746059))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 69823216607263)) (leaf 871577492225609516479488393296)) (.fork (leaf 4227429) (leaf 1183547452611514839356069363806))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 127004935774343)) (leaf 4456887)) (.fork (leaf 4276503) (leaf 452771472107))) (.fork (.fork (.fork (leaf 56679153) (leaf 4407755)) (leaf 473443525411)) (.fork (leaf 18143888236565) (leaf 4342085)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1257824460501553204927940493436)) (leaf 140202833862815)) (.fork (leaf 51132995575877) (leaf 56498907))) (.fork (.fork (.fork (leaf 58384741) (leaf 58384705)) (leaf 58384669)) (.fork (leaf 48933703852101) (leaf 911196409186092210184164016176))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(endC h 31 true (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 130307497500869)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 56548065) (leaf 112705378295877)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 140204578889967)) (leaf 62128917192777)) (.fork (leaf 4358441) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4440477)) (leaf 443509318355)) (.fork (leaf 464852542219) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 53926305) (leaf 4440525)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4473315) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4473305)) (leaf 464718308107)) (.fork (leaf 4210971) (leaf 4342113))) (.fork (.fork (.fork (leaf 55450203) (leaf 134705544192197)) (leaf 4325755)) (.fork (leaf 458543538941) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4211019)) (leaf 46843117578)) (.fork (leaf 443643552467) (leaf 55990941))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4309321)) (leaf 122606218076311)) (.fork (leaf 123710025162959) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 114, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4211043)) (leaf 35736342732817)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 926053502972490749277473914966)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 475054334761) (leaf 4292891)) (leaf 4473241)) (.fork (leaf 4374813) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 50064736314)) (leaf 4588031)) (.fork (leaf 57662313) (leaf 4391243))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4260223)) (leaf 34637770743823)) (.fork (leaf 130) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 43891023967)) (leaf 827006209981051255601953816590)) (.fork (leaf 623) (leaf 4227441))) (.fork (.fork (.fork (leaf 58384681) (leaf 1247920940039705221737177874552)) (leaf 1109271653573455062324326301760)) (.fork (leaf 62127843385361) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 140202833862863)) (leaf 99509896388659)) (.fork (leaf 4374789) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 49796268086) (leaf 437468783299)) (leaf 55433817)) (.fork (leaf 139105067245805) (leaf 70926084087873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4374811)) (leaf 58186665)) (.fork (.fork (leaf 123709085573265) (leaf 4506065)) (leaf 172))) (.fork (.fork (.fork (leaf 470893077275) (leaf 649)) (leaf 55958169)) (.fork (leaf 631) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 56154801)) (leaf 4587989)) (.fork (leaf 58384725) (leaf 470356140827))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 464584073995)) (leaf 87421577486363)) (.fork (leaf 57039645) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1109252612881106658073752371264)) (leaf 4227413)) (.fork (leaf 4489679) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4407727) (leaf 53332287234073)) (leaf 911196409186092209084383756336)) (.fork (leaf 861672762837928402911926845516) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4440571)) (leaf 4358525)) (.fork (leaf 96214716899371) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 44964896879) (leaf 123709085573321)) (leaf 673482905652448238364382052360)) (.fork (leaf 86322065793051) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4342045)) (leaf 24740152582149)) (.fork (.fork (leaf 140202833862871) (leaf 657)) (leaf 4555191))) (.fork (.fork (.fork (leaf 54139323) (leaf 53328528744465)) (leaf 851768033450251791294591041608)) (.fork (leaf 57613155) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 119311441764563)) (leaf 4522397)) (.fork (leaf 647) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4268551)) (leaf 473980461859)) (.fork (leaf 935920755438411884356153589818) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 70927023743041)) (leaf 4505993)) (.fork (leaf 4473317) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4563499) (leaf 64328745918563)) (leaf 131407143362735)) (.fork (leaf 105015642808479) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 53286355050)) (leaf 1138976170883411369896697167948)) (.fork (leaf 139103322218653) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 135805726941411)) (leaf 4268551)) (.fork (leaf 665) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4440541)) (leaf 54303183)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4276581)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 136904835915945)) (leaf 66526426882133)) (.fork (leaf 1158785629363652716749034520660) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1163730740281207899548793618518)) (leaf 58006419)) (.fork (leaf 127008828317795) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4440523) (leaf 99509896421429)) (leaf 136903762026697)) (.fork (leaf 4276533) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 51132727140421)) (leaf 48934106603603)) (.fork (leaf 106115691372719) (leaf 475322802985))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 121510330736797)) (leaf 452368769771)) (.fork (leaf 53959077) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 4538849)) (leaf 114912724066449)) (.fork (leaf 124805644050563) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 140200551833759)) (leaf 119311441764553)) (.fork (leaf 4243763) (leaf 846815668756404478836625522758))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4309289)) (leaf 141304358772929)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4227381)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 445120127705)) (leaf 1188499817268446144018875940960)) (.fork (leaf 29138736029701) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4374837)) (leaf 119307280490633)) (.fork (leaf 1168683104938148213610415063128) (leaf 4358465))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 643)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4243835) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 99517816152117)) (leaf 1168690358493065901385463300184)) (.fork (leaf 822053845287203943693542834188) (leaf 4456919))) (.fork (.fork (.fork (leaf 4325757) (leaf 4587987)) (leaf 1049843277800734667185996464168)) (.fork (leaf 53332287348809) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4374835)) (leaf 4292939)) (.fork (leaf 68727060930605) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4276569)) (leaf 435857973953)) (.fork (leaf 100615985488007) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 1188499817268455151218130681952)) (leaf 127008023044231)) (.fork (.fork (leaf 130303739125805) (leaf 4473257)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 577)) (leaf 4456927)) (.fork (leaf 4227405) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1143928535577249675704961974350)) (leaf 4407783)) (.fork (leaf 4522451) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4374849)) (leaf 4522465)) (.fork (leaf 4432411) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1148880900271092483464258715728)) (leaf 124808194449539)) (.fork (leaf 4334095) (leaf 55777923))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 812149115899509319876720754696)) (leaf 70926889394241)) (.fork (leaf 4210975) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4555237)) (leaf 454248047345)) (.fork (leaf 66527500738601) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 4587973) (leaf 53332287348761)) (leaf 62128917192781)) (.fork (leaf 4424161) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x315612b875298a7104403d4c5181e22272627c57103c1313650e86f498970de44314c49927e187a623c29b0f3131162a28b7c988706a45be4c4192762df261fc61b16f930f614a8b7c98771e4c5be4c398d9a174a61bc6cd049130d6366874298672df4214863698632df4048863696532ca45be4c2f8b0a2df2616c1f316f930ae1e58b7c985300b45be4c2794162df2612c6e916f9308e1b48b7c984321545be4c1f8a722df260ec19f16f9306e1658b7c98332df43e08b7e982f2df40768b7e982b2df40ef8b7e98272df41d58b7e98232df40098b7e981f2df43798b7e981b2df41ba8b7e98172df442f8b7e98132df43ba8636980f2df421a8636980b1b3403b4c0392d22df2600c64516f92ffe1648b7c97fb1b345094bfb8d9a01125fcc71d16fd2fde1f48b7e97eb011c5bf4bf393b22dfa5f8c6b316fd2fbe19e8b7e97db2dfc01882b895432a845bf4beb96fe1bb415c4be993422dfa5f3c68316fd2f961838b7e97c7201c5bf4be1898a2dfa5efc12f16fd2f7646a8b7e97b716845bf4bd9841a2dfa5ebc3e516fd2f565be86f716fd2f4e5be837b16fd2f464328b7e979f2dfc2a48b7c979b2dfc0d68b7c97972dfc3108b7c97932dfc14e8b7c978f2dfc3cd8b7c978b2df422e8b7e97872dfc0618b7c97832dfc4d78b7c977f2dfc3478b7c977b2dfc1888b7c97772dfc26b8b7c97732dfc4f08b7c976f2dfc14882b8976b2dfc3c682b8951f2a3c5bf4bb396fe0aa45be4bb188d22dfa5d7c0cd16fd2eb64dc8b7e97570c7c5bf4ba9902a2dfa5d3c6cd03d52e964cf868101b52e8e33f85370b061da413588b702c2214c470844500e52e863ff82c4973b0e4428b4b7596ea163c1804b818fae2dfc5508b8096f72e445c7854310b6269405d85a513ae2dea5cfc8cf0d32154c5cb85a908b22e7c5ba8b3b172a0ccc23383010706163c2488297026e2e725cfc2f107a60c025cec50b04012e5e4548b3b172d2e6e59e8b9991522e5e4898200972b2dc44fe8ac9158e09f40c986db16ed2e4e4d28a6b8b4a275a532cb8f1722216c2a180bb14ca29ac1568b050c5d2e463438b8f84222e365228a4315c22b8c27389bd0ca20cec3ac4b8b85e20f4c22c4b8996ea119c1c18b85026e0a5c2c78300970722a42f489130f9a2e0a5c3c62f14c20ab25c2c175092219642858b8387b62ce41004b8184b601725bec96d16f92dfe3258b7d8ed610aa5bdcb7b14c229a41568b0713792dee3178b05161a0ab453189bc96f3110c562877e96ef110c5aa877e96eb26345b9c92516e327f41ae4b6f909a15825b6c1950ac12dae493856096d30a0c2b04b67887215825b2c5950ac12d8e1eb856096c300ec2b04b5f939215825aec6a30ac12d6e120856096b3158415d81c896af158444581c896ab15841cd81c896a716d431b4b51844618da5a7c72f0c6d2d364e787ae969720a43d74b4989f61eba5a3c9670f5d2d1632187ae96871eec3d74b4189021eba59fc7090f5d2cf63d7863108e92cee3d782af08e92ce63d7881b08e92cde2b081e301c12cd62b083b101c12cce2b0801701c12cc62b08a2101c12cbe3d787b7072d2cb63d7847f072d2cae3d78895072d2ca64c08636964f0f5431b4b258c6e00e415c4b238c6e08fc15c4b218c6e1cec15c4b1f8c6e019c15c4b1d872e02743d74b1b872e0bbc3d74b198bce038258bc01b01c12c5623280e09627038418d8886962303842718886961f03844758886961b03842db8886961703841128886961303841fb8886960f038402a8886960b03844f48886960703843de839696030384241839695ff038444d839695fb1bbc31b4afb86da18da57cc8590c6d2bde1cb854101c12bd61cb81a501c12bce1cb861501c12bc6511839695df1be41cb4aed86fa0e5a575c869072d2ba61cb813f00012b9e1cb805100012b961cb89e300012b8e1cb86bf00012b861cb834500012b7e08f81c895bb1a9c0e44adb8662072256cc06f03912b5e4b081c895ab0b040e44ad38f6a0722568c47d03912b3e0e48a390ac12b360e487110ac12b2e1c781c8959307241588560958f07244e18560958b072441085609587108c15c4ac181160ae255fc97d05712af633182b895770b7c15c4ab98fb20ae255bc1b908e92ad64a78474956718b423a4ab1855611d2557c7a308e92ab623a85bb0f5d2aae11684749553072409c8886954f072446e8886954b07242d588869547072410c88869543284415c4a9f857201ac31b4a9d8c760ae254dc2b9057a18da54cc2b908f218da54bc2b901ca18da54ac2b9111a18da549c2b90e1e18da548c2b901ae18da547c45305712a364a28886951718944434a898f3a221a543c461110d2a160638886950726cc4434a818d26221a53fc729110d29f64f2888694f71b044434a79868e221a53bc8870ece038253ac88701120382539c88712f60382538c661110d29be443810701c129b6443858101c129ae44383c501c129a6443802701c1299e4438a0501c12996443836301c1298e443885101c12986443853501c1297e44384e50001297644381490001296e44388ed0001296615c83350c6d295e0b482b894ab241415c4a538bb20ae2528c2550571293e3a782b8949b103c15c4a4b87720002524c01f0001291e0008591072d29160008403072d290e0008065072d2906000895b072d) (ReplayFast.packedGroup 6 0x36f65568c51176a27d40a9898f11561c145d38bcf10f12dde1b78b11161626943c586f1170d2e562578aa3154e2b1c5648b9516ee19bc15b80ab17e60732675cceb0bf536ee62e8af10b6534f61808d3d172d36e655d83c301ed2de65948c5710ed32265ca8c89060129ae5948c5712992e4e5898b1116160dbc5c982ad148a1e2c53589bc98ff2d645ab8b7184fa2dc463f8b789b6f312409587c51071338e0758ce29b6b335c44b4db389a60ea26d8cc3114e601043e1841f03ce337428f8c0318b205fc61a4daf971e150c2538ae5037536b62388c1512ad36a662b8beb1b5136ae3fb863f024136a64518be10b79336666c84309b4f240c3dc4da584fa19ba6d1cb290c56052c43b4da191e6357a6cfc28b12621b9c09484a1058a17d45cf83f89b3b30cc2448b53118d366e18a8a33167d36660988d609b2f06244c44d9598ae2ca443b4cff8722220a6b2ca09079235942504ba186663424113818305c200ac30688d317421e045cf8cfe97172d542218b8b0601364e5218d229b230fec6c7c75f0649332e1df83409a0b341c38084671a0a12446a68cca9ae3061c6b84d8d894e31f43174d5f98ae2ca428884891abd2cbe46785a9165e1162685c46d1a160e226c5ccaf107d36263df86e70bae361e3c081289b0b0efc0594b2f96b22cbc562877f060231fc6c1c3d304fa0bc269cc8a90ec6233c1808d390e4536065fb8a3a9aff12bc21b860310922de26becc5f044135ee39182609af31da40844d7784a6167457382c497072e0c2a94d7585e600245654d739152154a6b8cb2918ae21da6b7cb3d092235341004d6d98ce28ea6b5caab15961a6c2e281d09ad3152c0e94d6789fe1ee26b2c5f50f020fe40948b9f0589341668282c49a0717d468182c49ac731dc3b94d618bea1f6c1254d139a26233a6afc51f195e18aa6aec8970f7e156a6adc0ab08862dc43374d598ea2306a6abc599072202f26aacb9b0aa5354e257877f1aa3212421b4d4f8a5209f417883d3060134fe2488d3f0bd134ee64285e909220e0c34c84670aa60ccc4548d3b0ec533762678b250265335e2b78cd699ab06fc66a4d079a0e0072646c27519192e1666e8b849a1334241534b7596ea19626a6ccdd0a15352e34a839104612dde2948b769a6734cc4614d49935628641804cb5996a1d342ce8ae70589351e162859d0e9935161c885989a87134c0014cfb8dce136467d4d4188620efc1ff4d3f8602233c69ec3d31a2534ee5ab84430602233c3018723095e34e650c89aa9a0b0fe46824d3790a6111269ac5190fb534ce3bf8d3190921dda697c0c91a5b053c1cc4b0398ca2c0a65accb5191934ae24385f9041534a61c886949a4f26dc1994d25895e2dde21b860310922dda691cc5f0e5934861c8897897fb2bcc5fe4c85990a0c0268fc2e70de134760b080730a320a2c25086e6965f2cbc1804d1b8a32128268cc6e719f5345e15089b49a2b1c8c3b14d1388b216a2659ccb312a9344661988c69a1f22bc1ff8d0d877e0b72685c15100c2247a5bfcc5316fd2df64db89ea96ff104c3aa8b7f02762df2684ca291a0f0b545bac17519bb33745ba829699ef02bc4298cf7116d34162fa8d0382521284680c6e70f0133b667685fa99ff1b9c1fc8cfd8bea128267dc28b00e533e61e98b73015533de2fa8919094205843738cf305160b0c0394cf58a961b12679c9cd18321a92678c7a7103933be4d28543094e247c676c061112e05443df855b08d933ae236815100c133a61df8176965f2d5c2218b8b919e2dc45c585a8996b32d413a4b0396062cbc59a81ce99cf03f44a54ce5973a08c2671c95519c31db406a85c113e5337e3e6855299bb04dc4674cdb82ee33661df838499af18cc66ac9c104661b4c2178c8c99a705840398919088a334645b8852999f31ac3e1896f0c4533362a581ca99972cec1004cc984de331e44b81d70f7e21f2662cacd0809330e577855e99832934624835715070614541826c997f1db444b89f301d617044aa80d49947315c5948a35075226c415085930016328a65eca43112e03ac4aa80d50b8227cc3b684a716f6177c65dc65119732b842734cb78b4a1e2c1564cb593e6170406a8955196703ac44b4cb1976a2f4c6128c1d0712075c49c85c2995f0e840a788ee9953315c6544cad872228fa655c7f1134d32a60c38876994f079c45389b10e6a147a652c3bf0861328e43b852d164d32864a183a0993f152c2b64c9d96a6085264dc7f103f932660fe87f10ab9325e39a88ef1362250c45383a103ce304c3154c958752134c0054c93947e32461c88a2c97272984531862f137a1bc45c94c8f934a16925c8cb8f0a86129c57281ba991b323445e81a71721323657281ba9917110c1808b7119130bc41e94c8798fe1dfa642c27d05e20f4c22c85a9119d320e25786030885320610380af10a622dc3b489eb136e154c2f48b9709220e0c23383f90bea1284373878102520b1263fc9fd0db52dc65b8819296e72dcc04f4c7d90b62e425c7c0bb171d2e3646c8b8c98f702544c24c798cd20b9263bc7df094531d62c481f698e70f3c0174c71941e1baa637c36b10ad31b629e81a098d724dc3084c69851e1e12633c44b016d31964cf868098c70c144024c61898604b262fc3e3008531764e986ae98b70cdc4164c598a0205aa62bc9070bb5)) (q (ReplayFast.packedGroup 6 0x175c48187b915c626f44eb85a519de334465c81bb0bbe291457189bd13ae16946778cbd0e9a0b142ce80af10a622dc3b489eb136e154c69c8a65094e1db44f985c101aa32c465c81bb0bbe291457189bd13ae16946778cbd0e9a0b142ce80af10a622dc3b48a65094e1db44f985c101aa29845da8c290d7234fc65c86b918522ca42ef88971ade1ae461484eb0e6a15a43f881d3096a365428d8b71159a30ec6ce4d6f8f7e156c236815100c217ec173836f15c62bbc4de89d70b4a1e2c15687c31bde147c1d0800b11e6053c26987890006076c5fd8c0718a2157c4978a07167d34fe1788d3f0706119c1fc87310bea13e425086e7051601cc4798505071237d466489f51b2a31cc1d0800b145a053c26983910192076c4418dbb1b5a19042568b3e996302ac5b9866f1a7e225c1c187bf08ce21f41fc8731196217d427c84a10dce0a2c03988f31b4238b420f8b7099a31d141e48a090516128403985f50a0a0fe41c48467070627d425e8b849bf337e4668881310e635bc5cd8701165e349a63fcc7f112e2e4c17882e71a7e17ec3808d88992332444414e2d965238b265eccbd15ca06ea6d7c04114c2055c6d781571aee29b45858333112e01046188a611b3e315c0208af918622c2c62483290f86386c70e8c170b4e2d4c6d887f1146a1c0c39a89530a3e125420f88771826079c3e5814f10462d6a6d8c04106521f0c70d8af9182e169c5a988271656315c6188b0b114e1aac47b8b5b083e325c6d84e1d86521f0c70d8c5715f230c45848b0b189204cc38d8b2d18be2d4c70e87f1114e06bc47b81e70f3e304c04b89530752134c0058da316b5367e3a28d9f1c1e37ec68483c9088a0a2c50484a10bea0fe42dc8b9f08ce13e416283830b3a34fc3a68b73196a03ac0558cd515da09645778c290d720e246f78df5145a075c1c8826f05da1e0c2cf4d9f8bba01ca6bbc7b919ae38446bb889714da2c2c1998bb50bba01cc1458d9f0dce240c25080eb0bea25541fc80d50b8227cc4678c8d04b20e245c484bd13e936be1568daf0eda27cc2e080d512aa38d470785dd00e6389c5988b33166e38cc712828b13e20f242df874509a62bec22a803f0266169c5958c59104e30d2713cdfb14c20ab471385dd00e6111442988b70ed227ac3dc8b2914ea29b419989b70aa638c42eb8e37184a34f47078d091c4a0a2c37383c909421d142fa8d5f07f216e423384f9070634fc1788b71083e083c6c58da29a7b2b84571859d058a233c69e8b1516e60a9405587f10d721c0c6f74e379c1e29841568daf1c6e247c030815108da156c7178cb49c6f0e246fa87b916521db44f985c101aa31246648ae715d60b142ce8e25051638bc1e4887d0e8a075c57d8c1d12a6325443b4e358e9a03ac44b4e338b3a2b9c1624e319c22367c1034e2f972e175c3df88969c5b357c6f78b710742083c0a788ef107d38ae5168e2987221e0a713ccd71b5e1db44f985c101aa25546bb8e27172e240c07588969c4f17740394b979c220a2c37384a10bea0fe434c85531262367c09482c5165e2e5a712ce0f09920ca403987451c470f241454e21917236a270fc7c319b9328e27c88b70e621da260bcb2b15f230c45848b0b1892317c1d98e1d0fe2229c0d781e70f3e304c60b80971946254a70ecc5f165a315c57c8c3116122c2c6248a350e06254c24a809710ee1e7c60986fb03ce15a41694e1b98ae2be46188c49134e0a4c3f88569146a1c0c169895303ce125460988769c332ed452a800f174d385e07a81010241385611e8bab0d3a15d44cc8a890e721a7452688389c2731840884cb98ca2290c65c4d978f4e20742008d969c2300ac707c2e11c1b060c705c2271a13342406583831c0334fc1788c7f092238042f44cd799ae225a704c38308cd338e44b8ce3172137f66fe86b7119d37f64ba8dfc9c0f1b1c702c08f1c07160c5d0c5371b6b19fc6fdcdfb081a36d26e2c1671bff37fc6e28de7174138066f383329bff2cbc6e24dfd876e18a40a386c7011e160c29b867f16f6225c66b83e1081937ee1f08ae705892dee57382c494cb29945bd4df995d20b126fbc60704fe207c6facc51151e24e45ec85c29be731e415a4df197e60b642924def98ae18aa6f6cc610b1537ae323838c9bd32eac54d8bb5174e15ec17988171555379e5648ac7173137966298908971f2e3c1564dd5955a2ed45e38dd498fb2fac085822e970f32d4486838897232b940dd8b111616129c5c88c7d170d378e1f9848c9b872fac42783f30f8e08bc6c7cd8f08312cf657482c5167a04a45638ac90f02370c5cc8b9a9b87370c3734de181d63352640c8cf190216a422c83d30601377e539821e9bbb2aec37088cd0aed362634c806107f205442fa846d094236242ad4ddb95522a8c55e85590a1137664eb85de9baf063455e825e9bab21e45e281d5174e14ac16b4cbb931e1cf454e4b7b96f6177c65d4dd38b8a13b26e8c4ed0b8a20626e7c82b084d373640989ea9b971da445b4dc9951e08d267cccf9060133462ce89eb015e1da46684dc789722f1433b4dc58bd212441c180cb044e060c170802b0c1a234c3ff8781058a1b9c5cb8dc38942154c2fa869907f12e666428b8b190d2cf65748b3d1ade0b141c181290f021b9c25085f507f21a64233855306662cbc5cc4dc18ebe0fea6dfc59d04a5) (ReplayFast.packedGroup 6 0x8e27a8c5c513bd3d3e2e286c29e9b17141444f4b8b8a091a5adc14f10462d6a59fc14f0ad62cfa6acc14f1ab12c9e0a784b1164d3d260a78a3c9e8f053c3074f4589a619f40934f4389a6076c59f4f4189a604645934f3f89a617ca79ec4d3146d3cee269886c9e73134c01f4f3789a60d0a79ac4d3089d3cce26984549e630e4418181269e5f0e441d38b3e98370e4403c8c1a9e5b0e441ac4f2b8722219a794c3910f653c9e068889f17a13c96068815b153929c6068883714e1377e06883171bbd3c8e06882d7174d3c8606889be9e3f03443504f1d81a208a2565c98311222b2a78dc983019e2aaa78cc98311f22a72662c98309ee331278bc98304b93c564c181549e27260c34f4f1193060c9a723c5690e42391a58ac5690aa22c52787c569126938ce1df80231c653c361df85c916b53c2e1df84bf024d3c261df83411c8d3c1e1df87a116293c161df81a29e070efc4a34b138cea0be45894f018cea205c5554d0f8cea0dfc6874eff8cea099c5384efd8cea00da77dc67513213be633a83709def19d44734ef58cea19ea779c675080d3bc633a87a89ddf19d42814eed8b9e0e7c5654eeb8b9e0c8c5554ee98b9e00545e84ee78b9e17c45384ee58b9e09146624ee38b9e238c6ef4ee18b9e22ac5d34edf8b9e286a76ec5cf0f613b6e2e782b29db3173c35a4ed78b9e051276ac5cf12c93b4e3d28451099532e63d289a5171937664de869d1bb232e2768c7f111ee2d6a767c7f100222cfa766c7f112d6306a765c7f10b262c9a764c7f1054a2c52763c7f1105d3b163f8847a9d871fc40d74ec18fe21aaa75fc28716253af64cb8b129d7710ec5894eb9904a331275bc8fb19893ad60af8cc49d671cfc6624eb18e2e3312757c0e715953ab60e88aca9d57159c5654ea988d62aaa753ca1f17a13a961958bd09d47090c54e4ea189e22a7274fc1411bbd3a7626d8dde9d37203c6ef4e998b62377a74bc5c71bbd3a5648b8a709d2705f45384e918a2a29c2747c7cf174d3a362bd8ba69d17018c5d34e89892e38ca743c15916b53a161968b5a9d0713cc5ad4e81815a049a73fc899167d39f64628b269cf70fb47234e7993ba391a73bc0491c8d39d60da8b149ce7252458a4e7183d2252a737c853015d3756087836e991b27cc6464c85990e32126decdd51b7936866388da09abf31c46af4dab989a36aa6f8cc791be12a0e6248a829cdb31c44f84d8198ce3602735cc69096539a663487ee9ccf319c0024e6598d60312731cc6b08bd3986638805e9cbf31c41a94c6198c20ba272ecc610951396e63087e69cb3318445f4e57989a266272acc6b053d394e639849c9ca331244a94e4f953e23a2726cc630381392e635850e9c9331ac0bc4e4794ea20d2722cc491071390e629859e9c8331343fb4e3f98f2149271ecc6709e938ee61881e69c7331e43d54e2f98ce05726c5cc67065d34f663886d09c6f31c441f4e25989a109a713cc710a3d38d663889f0971331a44574cd598d20f025cfcc69020536c662e85b2982f31e44fc4e1d963a02fa70dcc5302d9367e63c86349aef31e406e4d8998e228325c9cc4d0241349e62682fa973731c40fa4d9d98e2161a5b8cc71079935be63381cc9a7f31e41aa4cb198ba0232716cc5d084934e662e897e96e731741344c8198c2115a6b2cc4904d938c6556887894cb312448d4d0f94ea21aa5cbcc490bed2dde624818496272b3c3fa4c7f98c621fa668cc610c3133be63087909a0b302403a4e33959e28026d7cbeb1b5d332e5988c6d121535c653a84fd184e10b40c38d71106a332c1c24def965237ba602cb3318de1e1a63ecc5718f9377e5508dde972b319c5ca4dc998a237226d1cc571b452e0662b8b8099e7319c6794dad98f236b257fcaff18092e9e5da8ba6998b2fb46624dc7989a371a6fccc6711122f3c2b14ca9965232a25c2cc271ae132d66338aa3154e0e2c5d88562997b2ca46138dee9c2b058448c88b69c03134c2fe4daf98ae017413885bc9c33314c4014b7b98a61302671cce30e9a16745bd4e1794da08f40318bab1c2e38646d5884b05b21f4c6d78e0114da055c70a8dfb02ae32f4683846707f217d425086e7176a1c042ee8073051632d412c838913ea12f45c24cbd936e27ac3b488b710a611142ee80729c2b385465e874d1bf206ec7198cb90bbe341c23383f90bea12843738bb5148a02bc145885300e622dc3b489eb136e341438085d715c614144de89d70b4a33bc1c489f5097a2e12719c59d16f5380670083330e02338c34c874d07f238cc6fc85f503761284373828b00e6334465c85df15ce31fc1624cd18bba38526d7ccb91c1e34244e38e21175608f46d58c6b148a01046d78e150bbe32f43a68ae5037633445898b3116662cd444b8e33137a275c2d28b7705ce17ec030815108da156c57387bf058a175c5788aed02522e5c3c080730dce0f2425087450bea23cc2dc89f11a1e13e2668ccb91c1e2eac11e8dab18d6271c7108daf1c2a010465e8ae503761d342ef8a6d02ae2ed4522833315ce0b142ce80af19a2383c6848dff197a1d34162859d015e29940dd84a702ae2ed471881291aca01cc3c087450dce12842fa889707f216e423384f919020e0c1788b73015634e44798c290d7238b269cc7b909fe1efc2ad846d02a2018448f8505071227d425e8b8499a3))) (q (q (ReplayFast.packedGroup 6 0x347c5c7505987a23e6282bcd671ab941565888f0c9c3b2ee41c882991c39414e5728f731b1a32e45828971171d2b2e12c890d1da63762828cd371b961a645be83f919c633f468c4cd39a3e2e3a68ecf731b1a2c145c74e0b9c1607643838d1c9bf737ec007855919a52e8e5d18dfaa09f351c66b8ae5209e32cc670504f9ee629348278ffd149a2ed45f58417175a414439989ed1e263b8c7cf810b02363c6456c8acaa0a32eb420b8a4d176a2fac72289290fe63e7c0a68325174e2a7455b8f00a09f2e3c5828d8d091622e40958f9f064a370472250019eea4002826cbdf1f35412e6a48d14a0933704823cf9b0ef23912822cdc11c8940465fb901096e312145b850439c2a34da820c64916e140fe5968cdca07b2f845c9503b9c8a1de481ccbdf1f3540de57e8fd0a06b3dd465b50338aba37ca818ccfd1cde3d9c816901d1c2940be4e3815717be3e640518f9aa05b33f47378f67001e3852815cf6f196d40967ba9024a05330b466150279b1a3dcc5308b8ea04b2e3465c8a611a3d381e6e68e071b9639bc6715023919a3f2a810c61d1989407e5fc8fcaa03b295480dcbb11d15406671983ff1c6d405e04b8e50a02b0f0c7584d7f8a5235fa809cd4d1ec140467338d8108de297a807ccb319c140364e385291e42320c6d2802517de3ae2805c7f91711402668a8c3198623522803cdeb185a30bc678900595ca3dd45368a672001400e62280710ae638ba7f6caa915463fb47b3500199722e345828d1e9fff2aa45518abd0a113ff65368ffd14ce2c145c78ae51ee53ff65728d8c9ff72b9c6a34ff995ce2b947674b3d967a322a7fbca67171e29b45738ae51a02347c2eb8cec9feb29b465c8d1f15ce33ac6808f709fe72b245638ff19b4a356c59ecb55190d37566b38d5d19d629b45338c8f1baa33846598da7167a3fae7f58d1e9bb32b8c6ec4fef9ede2e327f4cb3d1ee3175c6ae4dd5991e29b45338dd51fd23dc27f6c173153624427f5cf751fd32c1465b4c3195922b1c2948d2494df29b45378dd9191e2b9468f4ca794e630c46534c9798ae2ca464b4da98bc231246d48d911071373e6268c211b9d3f9e5f58c5707a216f2718cbb70ebe00347184fe5976e17145178e309fc72ee42e287250d753446566814f132634427f0cbb901a2237c35d4fdf976e260c1d18e309fbb2ee44c185ad0d7538ee539856905a638ea7edcbb90cea013435d4fd9976e173c3828e309faf2ee42e783ef0d753f5656687f1096a3442727c7f109c2393a7e9c7f10f2a38727e8ca730fe2229c71d4fcf976e07547184fcd976e0e1c7184fcb976e071c7184fc99772086c35d4fc7959a0bd46884fc5959a02846884fc3959a19cc6884fc194e615e471d4fbf94e61f2c71d4fbd94e603ec71d4fbb94e6123c71d4df197d237c26edc77114aa376a7dccc77031d3ede5478c510e6d3ed65478c5113e93ece6378b3301713ec662c80e89a472aa46914d7d955235f27d7caa318da21827d6caa318da06aa7d5caa318da24f27d4caa318da0dda7d3cc77142d3e9662d82029f47316c1ee4a5b9896296c4494fa197d6315c02e4f9f97d6315c1fe4f9d951e31444fa4f9b951e31442e14f9997d6315c1174f9797d6315c2de4c6598ca2cd42b24f9598ae2ca42ab4f9398ae2ca44a64f9198aa08aa7c7cc57165206da7c6cc6f1666184a7c5cc6f16661132661cc51180e330a62fcc51180e157a596cb2d18be2cdc3cf4f89965a317c59b82a294bf319452f89c495ff2ecc1c8825115fd3e1e5d9856902ca2bfa7c2cbb30fe21d2c57f4b2b9766240457f4bfd94b207e45fe4ba594be2e9261acc59165630d261ccc59165630e261bcc59165630da6c9caa91b253e0e5ea85c5026a085a7c0cbd509a2085a682caad029e23fc6824f7f955a134c2ea8d049efb2ab41c8824f1a093dee55687f10e9234127bccaad081634127bbcaad02c634126e2c89703ae3714323870c9bc3225c6f081d69bd7225c6e28dea99e30e2467884010a4132361c48c8d01aa170268fc1bb1a3e18ba6c6cd8d0375365e6cb81ba9eeb06ec173836e9ee706ec25385429bfb0ab43d2861709952e3615687a50f162e32698c301088602ac3bf8d311bfa045c2a34dfd901237f26c1cd83060136fe1808373061d2dd61ed80410f9a21ca704c3db06662dd47044d8787b601045ba870099bf337c1ed4ce799ce0f6a702c33309f238144db80569a0f0ccc0208d0708cd2e8619984911c112df65be83329c0f381c18e83329a6b05841258e0b1a69380e701826b02c1346e0b08e0b1a3538367068665049535e61258d791741383e16287451c1e0f246c34e11858a01cc70889310251335e16287b91b7e335a680c2c51a0204a27b8c62f021e1bc27b7c0350c5d3db622180ab0c061fb2699cd3308853546055877f1aa21fb26d2cda50155342668485b909f13dae39884f89c471d140398e0f1c453da63a280731bf628242224f678e8a28240574db59b6a0d9c3a24d3780e634dc6fd4d7b919e35ec1004d159a2a233a7b2c8cf0096020a7b1c913040135366a682009ec3010424887009bff010445488729acf37fc6b34aab8ebe26ec5554a9d8ebe172c54e4ba78ebe124c5d34f5f8ebe10227aec75f08313d6e3af89e69eb31d7c40f4f578b8a1a6c5554bd18b8a0ebc5e84f558b8a03fc5d34f538b8a) (ReplayFast.packedGroup 6 0x45fc4f6835715052e960c0870316f209bc6f08df512722f6447881531e223bbc7788efb0e66386c5418bbd22fe3b847018ba5078e18247358e0502f627447124bb9949a403c57e8a43148a454c5dc8fd10e062de41378de11bea23c47888eff0e6643028ccc16f20a1465e5768e24a32b293c7228d650fe6210c5d68bb515423b7c771917f1976464e56c8fa8a32329846a3917a964f2bf420a8b53164e3efa8c7cc5919b946363569174a2fb2ec48bf4bb9949a25bc7018bb1071645fc5d389ed21823a4a7e9cbb91fa5329e57e87c311e6329a807d00f22c145be66b8d4722de2934572903b091645ea8b7c90d230d462e65f9160a2d7323c8c4d00f1ee545ee65f8d8ca30f32cc64650d7976246161c58e8aa2cf351c8b391851966338486b8d47230e45ec6a391512312338c8a98a4315de45ac0c38b8522a62df45278c27070a1c0c7628c9b145a2e747148d71175a462c27e815722de3a2c6fa8e2518b20e2c6f08aef1c0645d4721817b181e2db458190550c9e38f28c5cd4f09fa35a48c58b6906ae45f439989ed1e223b846fa8c590716378470191751802303c712905502f6193c8c1517d975a293c7038b771aca1de43ad844122f9462e5d684fd149e454c5be918b0e6627b47888ee11bea0e2c6f08e0322ea390c6078b6d20aa2d4c8c0518b975a293c703835716ee35943bc875b088245f28c4cd47196624346465187a2a605bc8285185960a45848a78ce0a3072c0c71e51818c9e3f128bfc38b1dc145f67db81531dc2344c3838b74a29b20048a6517b99ae105c527903b1a8e32cc4868c8ca07740ec49480a31c8a41346e98058a2f306646a9517797ae3f9a8bac35b1c3145ae6718b7d149a35c40988d7910020bac5bb86c91dee3be46be916aa2e711047ce5171949a3a8281dca4d17be3e5c1928f591b8240ea8b7cbb318023a2c1c58e02a2cb2ec48b2516d9c6e0c3469e516b96fa31bc09885a31af23814400916985d6093466851679a8e455c6598ce10eae435e65c8ae51ee52dd66ff85e91ec62ce45ba516587162e9c746863922ca35b2874c66b15f60ca47288c9f09d643a486b8e26a2cb2fe4780516395ca40028b0cb8f15ca3dca8afcf9722bb1c647cc515b9f3a456633c8f00a2af351c8aa8c8f196633845728f72a2ab29146ec5153997e3ff28a8c69907f233f46da8f671b96338c5be8ffd19c2351c659514f9a8e32ca8a6c2eb16ed452e3bc8b76a03b003c80e4ca798e220345ff8ca6a29335848a3c80116ed45162988b76a2872b047e55141993633ca89fca8f02ae3a840fd8f9aa27b14a46dc88a5190614cc5aa8d52a2773d4c71f51399582407a89bc43d125a447489acf1701ed44ce7ac8606a26337e41268a5ea25f261c687512d8cf236f2895cbed1d4144a65f284411f3943e660e90f8a24f2fa41ca823d133a107471f8bcf172544965f28f9a9f67389c7d98e5ea24702a47ce512197ce1df47ce511f974e3a7288ec533078635d288dc53307e603da88ccf93222f107c88ac5111afd444e78b8732a22327dc72d50bf984a42fa887d0eb197944365f38da4a2172a8c554825ea2132f0c5e08ea0a20f2f0c085811b19762b646ba4e9996622ccc72f4cef90021cac6774ddf94ae3e847cf8bc7178a042c6ef8e991aea44165618eb8a0431ccc4f68f131dc62f147d04e9b8c3a295c5e38bc520423a6a881cbe11f2d3ece24c8fb2a2030b3439580b119dd349629481ef109e3492835cac320d543fe2948fa11b5e07bc69250fd85b240f259ecd8306c215fc59e50fb97fe0c4c65350f984de2de284acd830cba17b484a50f78daa3942858ccfd216239ba87ac5af1b6143ce61d8fd4a1e33c241c250ef98063852876c68d1d6143ae6508fbea1cb43946c150dd97de4372874c66b098e394471b90e7993e13aa872c2db04c64252871c03d21c3310c7e250c3a186331a859ca572165437e81c80a31f2d43763708eb0a1b722140ab848d050a3eda64bcc971c4d436660180f3194d433e8678d82a1af122474250d5891233725cbce6f18c621046b08801172d434e6b48e3b182637ba868cab9024a1232867c41f0a224252866cbe91725432e7cb90c992523912863ca5104f23592862cc251bdd430e6fa8d0aa18304ac72250bf9ad237ba85ec0c115763ac285dcc6319b942e629983c3211942de5f08fa0a16b1c0c7ca50b3975e1e5c74b50b19ac212ac68c50af97524242715ce2b1c8542b65d590ab94aa41f2854cc6d0ae63a5c5d78e14a14f32ac39a4d579aae33ca852c84f03de4232851c533078622c47f850a18e5603da84ec61d2139427e22d8bf71d6142765d48a571d2d426e6c19095a12a322a84ccd1f14c240d284bcd5b1b4a42565628c86a12728546fe8ed314c23dba848ca57135a3a5a847c8b91f3d42366438c82a11714a42bf83611a494226007901ca10f2eac83e50859eea357467550838cba418a840c12b14c941fe2208576a0fb15647454b3b9ce22cec6bd507b9cae41e67a68818a0ef09ec62f507596a201c47bf50738ae6210473050719672337a837cb8b0bd141b66f385e8a06730ec32789151faa40ca835c68d0afe3ac2834cc2d18bd419e39c8ea10fe62dda5cccd131a9e221454f8b990ee204946f150659a8e32ca831c51b1f2941864918c5ea0bf2ce46a6505d824a407a82dca6714da)) (q (ReplayFast.packedGroup 6 0x3dac6b087f91a823e9a8e8cbe514da4744582903522aa29342169049149a2f945d58a411b960fe472b8b931896258c7b590451e221ccc72288011ac20c2487851d197ca2b2453683f919fa3fdc5838a6f149a41245268be517562ed45208dcb1b9a0fe472b8b9318d6258c7b5904511e2054c7888eef1de63bf476a8ee10e66296c7228d65127224a440087f318c635847d387c31b2a0f9c6578e34a39f29346b283c71dc147362d190f09bcb2bf46e58dcd12ee1f4c6ff8e1517771f0c6ca8c0321d535063e183e71cda350472c4fdd97ca2eac5da8a45148208f40ab8e5717263e746fa896314b623f43a08f1b1fba46ec5598ee915323a2a878d0f11b29412649686071e2241227d3cdff010a04047d88ab71f4e32ec5dd8de49b432bf45648ac70f86368464b841f1a65472e5d58e6f1b960fe467e8b0b16222ccc59a8b91171e33846ae8ceb1a16347c81a8be522aa43dc52685750e6627b402c91a11e223b847a68cc7199246b46d58e57183a3464635896318963e2c7b58d21201547268a98b7d197e2e428e3cf4d20793e2e5168b78a1ef293409585751c8946fe52690c0a2cf459c8df8ae521ed4716520897117c22ea4530903d1cae258c3e9897714b62b5c3a051b597c241ec72b80a3125a3c447cd51c38e7208f4745919b9aca0f1c5c950df984a469287bcd47196633847b98c8f21ee455412c8d47196633847b98c8f21ee45545298ba914ce32345f290df1a8e32cc6468be519c23dcc64790f722aa294c8cd8ce314ce2df47038ba914c245448e1807f236a37d40ab81531e223b844968c590bba41448bf87071c06471462582051f1639028e2cd4f030e2bec21691c515f610b40058db31ca20ca46898b74a38b32a47c98c13182a471419485731ca21c2c51a8f091936043471751c59a9e344c5ba51b5830e32cc6468be522a22bec2168a4116fa37841ef835b183a43e40058703145a0e146d98f3f1c523c147848e5122ea390c2ee83290daa303c5b690511f1a3b44634843305da2d4c7678e531ef641d462c8e031dc21f4c3bd874114b639028e1ccb3191a2f945298ba914ce470c0c3915115f610b45be83df06b6307487c800b0e0628b41c28db31e7e38a47828f091ca245d472185dd06521b546078b6d20a23e34768843305da2d4c7678e531ef641d462c8e031dc21f4c8da51c39bc237d447881531dc2177482887071e01437e66b89711ba21774828913122fe2b5c4bb903d125a3c4478990dea383046c65d4b73975225c45299177064a13a45d387071dd544c60a984e921bd2b5e5298bb514c62a8476f8ee31f522b5c7eb8ee89f170ef470251b58ef62e4a87bcd47196641e4646865314a6299c87b8ba914a627b47708a6700b246d43838f56a1ef35941ab91b49af3353c6894a89940e330c6668f7699ab1ccc7ad8f1322ed392e5da88811ea23b7c76a8f151f522b5c56a8bd10c9a392c3838f569c973ec47258ab3182d41e63298a53176a2ea45508be520f237d40a98f111daa3b8c7708733125a39148ca8b930fe6220466a8cbaa0f32f943298a5314822ea45308f5b1c8a1de47cd88f11e223bcc49691b899ab2adc7d84f5b9752298436480591de63d348dc51bf9a8e2b948df51a58616317a8dfd1bf160a2e3c7b9914f19c146fe8b3900f22d646fc8a8900f22a6338c8d28f5b0fc645448a98ce30bba41445d5900f22a62df466a8be115fa228c71088b920f20534192907b0fa63be47ac8a891516380c81c8f9d180625bc142849b0dc63f446408a3521ee35e266acd8d196633827adc259230d469666b82590bba2bc4576918720a246945f28afd0fc62eac8a98b7d1eb62f945d58afd16fa24e46fa8df70aaa1f844788dab1dde31ac3e983bd16fe380c7028c77234628d4381865f0a7e394466a83290daa3e2a7adcde104de307487c800b0e0628b46508db3234638a47288e0322ea318c36a87d3071630346bc8dab1f7e10f4303877b18da3bc47ad8edd22622dca8d2cd8d196633828dfd155237e469466b8a4d175645446718575218227b402c8ee11e9a2eac8d38de1183a0d6c1378afd22a62df487c8703145a0e148d18e291c060e2c828850515da461c8ba8e4317ca30346d58e571fa2258c20a8e0501363c328dfcd8d196633828dec2591a1546ee7ce8ab11dd546e65c98e5712c6296a8dbcf11125a2e4a8dac50520a146ce5268bb502a627b47cd8f9d0ef22acc5bb8f57144a3a8a8d4c71b235208528d8cbe51f3a2abc78051af964e2d6a822cdf51f36296c3bc90450ba146ae46491aa96d3326c60e8e2f181e310c70c8ed11b0a3c3c04d83850eca33545b48f94a35b2f947ce88b31b5546766318523233946ae717888f1c7946a62918b2ca34f2f6c2aa8e56a34b29346d48d8d196633826d4c12b117236a27c5cf8b0a362da47c951a395fa300c4b78fd0a3432f946fa85551e2224b472b519f9146155483d507997c2388483c8daaa33b32046bc507b97c241ec7cb5167a2de459c5728d4722d61d5c8aa4dd197be37d46e88fe6a3372b948c84ba5990600946d24bb9965a169a8cccb510c8234128b7cd4715ca46268c48cb8a2cf459c8b78ae5232145be8b38ae51a8e45bc8a88ce322a64664807890d230e29345ff915316fa309c5dc8cb319c236345438a8515022e945268afd17fe3f444b78e031762) (q (ReplayFast.packedGroup 6 0x372c6e690091bfe1f0c8f8851b04de14b469891e91c2a300c7df8b2716b5473682d818716f2002c1c28d69085a3ccc79d8aed1eca3c248e687391d163164383838b1c2a40fc6f38dcb16ea37328e6cac9158e2eac6e58dcd07f240246ff91cd1b7e131c8f48d331c2a2d4c288848921c1474652683f919fa34042eb8d5d19d639bc8e88a4d184a301c67e8de50c02437c6668cad145a2bf453b8c0716522e6c28d852d23a63a125cdcc2516f1379668c8de50e720d5c6b24de5949a3ff46708ac9158e2a8c5528a7719fa34042eb8bab1cde372c6e690091bca146c137852d19922f6c69891e917362e4c70a8dff0c0e300c6e08ba7172e31648f14de5949a2eac6f291e91c2a36548d18702a3a3416c8f68d1923a21ce41ab8d64a3a310b40c38a4d15922b1c5518aa5184a2eac6e58dcd1ce20fe480491cd23d22e6c70a8dff1b2a15cc1c28d6915da3d947848dbf098e34cc5a9851121c1472e34c83f919fa34042eb8bab22ce39bc6e58dcd22a2472c5be8a6d158e2b247fe8d5d19c233ac6858be523a2304c6148c1d198e37d449c815711e2054c78890091dde3bf4399892d1fd645545268ee118b2473c4878dff23c2478c82d8187085a479c8bf87071c2a339c2b991df18d60ef48018f6b23aa0f628efce4114563dac13285a323aa0ffc73651cf94da3fac8aa8bab1cde372c1fc8e571726312c5158f6b239e477c0c38c6b1daa2b245d58bb51cde372c6e68cfd1a32477c582903522aa29346b2842d1dc23914631892910021fcc6b08309161a3e9a8e8c3f919fa34042eb8d5d19d63ff46858be519c2472c5d58e6f1b9637348e891b3030e146c24a87d119923fdc6fa8b0715fa055c47881531e2229bc8048ef9125a29344878dff0f86476c6e58dcd121e40246ff8aa9154a39c41fc88f31a8223cc6358da11b7e3d926a0ce4114563dac28987f91a8233bc6b051db9a32476c8bf87031c2a37bc601851116b63efa8d9c3f919fa34042eb8d5d19d647445f28bab1cde2de438191b323b62c1481a9155149a243c77d873902ae3a2c7cd8f9d0ef207c45bb4efb885a2de41c28be51ffa33845518aa7154a2eac6e58dcd07f240246ff91d51ed60ef48b28e150ae63bec5bc8a2d1c5235a41c28703189628ac66391752092303c5a991dc9df7390421e892d0c0e3bec7888ba71cd6066c7ce51b387f233f468085d71aba33ac8e88b790016345c5f28de715462a9c5d58e6f1b96373468c91b3160a40d48aa8a4d121e47648eb843d125a181c7888ba71f3a2acc78051b396f2002c68b870317ca0fe467e8d010bae35746758de715462a9c5d58dcb1b9a3fdc58391a314de3854526890f2366411421e8607174e076478051f59b4e2fac5f091f516162c445c78d5d19d640d468f9155149a36a28facb7d14da35746758feb22aa178452691f31726395c4b18ef31c8a24a43f99103029a0c945d38a9d156e3c02779c6c90e663bcc7898fe714b5432e39c89c7219547ce49686071e263704865503f961e04c48f08573207d47c65d58b791bca1c0c8f491a31c2947be612818716f2002c3008d4321bd47366e683bd12ee3dac6ff8205239947b63008187184a437c6568a2d16f134c657e8b07165210743e98e15180625bc5938fbd1f7e34c470e8c3f1ab12e6e4218d65173647ae78e8092a3d30e2c65a8f2300d1474e5a98e7ca3cb30945d58dcb0d320fe45be8b0b16222cc459a8b91171e33846ae8ceb206a347c8aa90f7149a15d44f680591dc218047a68c59234e331c6648f8b195a38a46a290df15da41448ba917f181e303471e8e14a3cf39bc6e583f919fa34648f383f919fa34647378dcb18d647947b591d303da1c0c7c9841f0a2234c28f3ce4114563dac28991e5840a168c58651e395fa1f0c7e88fbb1f7a3efc2868f331e761f0c57e8b091c3e1c6c5918b5116a62cb47978b5b04e627ec2a7851b0bd54786631884122913fae7f58c8e961b2c348ea8e4707fe257c3b28e35201615cc63251df98d63b545648bab176a372c6e68cfd1fee2c1c5378a4d1aca3b847228c63125220043f98d611f4e2bf43e183e71fa21cd47364cef813233ba8eec5111f89476e5518cfd1fee2c1c8d18a6f1c2a29343e99164a3b329340ab8e8b23663e745598fb11e361d1a8ebc42d16f228b471483850e063ff46708e6f1b9637348048dff23aa3dac8e98e41189628ac663904922ea2d4c2888489181e3f528eac2050b463c228e9cc6b19363b147378dcb07f23dac581884b1c2a15cc67b5049885a0f7c78484c71da146ce5268157056e3a2c7cd8f9d18b207640fd8c731dd62dd48d988f3179636ec6358d6ea08b2bf45bc8a2d1c521c0c7fe8ce11b9a39c48048dff0f8623cc7e88c0d1eca36fc6d08c6b0a2639047b58c4b145645d466351d197ca3ff46708bab1cde0fe467e91d1208a061c6648ff71bea37dc58381531e222e4c5378733239d41166e58a6d1fba40245f28bab07f24114582903522aa293421690491b9a395c5c98c4b12c625dc7b591cd1bfd41165368fdd20122f945d58cfd1fee2c1c5378a4d1bca41245c951d19cde372c6e68a6d1fba40245f28ffd19c22b245d58bb507f233f468c91d118aa061c24a87d119923fdc6fa8939160e23c40a98f1114de3bbc77e8ed50e6624b45268d651cae2e4c7228ee118c628ac63588010fe6) (ReplayFast.packedGroup 6 0x35743f18b9116b22d5c5998b31171209646858bb91bea34540ab8d7f1a912ee68f98dfe95af369c5f08b73238a2b5c3bd4ac5a2a247d434c83f919fa34042eb8bab22ce39bc6e591c9158a2ee41fc8cfd1a02175c5d58e6f16162c445c88b8f1aba33ac68f88a301ea369c66a82591a162f948e88dab125a3c448944bb996fa3ff46ae8bb90fc60fe467e8d010bae35746758ffd14da31245d58e6f1b96315c12c8d0b17ca177468c91590d6202947348df71bea39040ab81531e22312c5158edd0cce3dac65a8e1515922a8c5528afb1cde372c6e68e711eca36fc79f8c291aa2468c82d81871eda29ac5518aa518c622c46ce4a6b9ca21c2c0ee8f0919420c2453590b1239935466df8afb146a1c0c7288c631b3a31ec4588f930a36354279fcaa3154a2bec79f91a320b6061c654800b070a36cc7848e510d0a318c7868d9d16a6310c63d864f1fa93cfe51a87031ca237bc63191cc9cd30fe467e8d010bae35747fe8afb04b2342c3f18ce1154e2a946e58cc719920d6c60e90f900161c0c51683851b6638a47288aed0daa45d47218d61181e31dc7348c631e7e33f468085d71aba3ff4685809b05da10cc7868e531e862d4c5568f7f20ea316432a8e151bd23f5465a8c7b12ba3c5c83f4e699ed6093473482811e2244a25dccda717d62f840b88bb907f233f468085d71aba3ff47378dcb1b9a31ac78183bd083a1f4c7b58e151d4e2f845f587e315f62eac5da8a451f020f446fa81571ba6402440c8dff1f320ca42b98c7b1f9239427c0c7e31aba33ac7fe8ce1158e2bec6638f8102ae40246ff83291ca21c2c51a91a320b60d3c8ea4ea784b2342a781c3f919fa177468c4bb98bba34645dc8be10fc635746758ffd19c22bec5d58dcb1b9a0fe40ab81531e22374c8048edd125a20646ff8cb51c820ca470a8c4b1ca215cc51a8c9f234613ac82d8f03198e0f445158f991ed631ec2d18e5e97732ee45638bb5148a37d48908f9d1f0219e465a8aab0c712ee612c8d0a958b47d434c83f919fa34042eb91671cde372c8e48ac51b4e2ee47538be117d62eac5da8a4516162c445c88b8f1aba33ac68f8e2111720c942748819233e3d647f18ee9237646f2753cb7d1ffa35747538d5d1ffa29b41de91f117c22fac5d58bb5148a29046e89131236a3f5c52d8ee9172e23f28f8c2591a153a9e69082591a152ee634c83f919fa459c8fa85dd1a3141267cc8f211f9d3c0e3f18afb0652394451a8cab0e163c0c570834f20923c245a9813117713f268738e269f033e7433c8aab1e023e047e48ea69edb14a45648ac71aa22d547b651cd98f636728acc21322b213328e8c3f919fa34042eb8d5d1722096468587e316b22d5c5998b311b96373463583bd0fa647cc7b58e151bfe2e246fa81571afe412a8f9cafb065239b48738e50a26744cc6d551e5a26a2df45368d5d19d63faa89acb0b19da40d28dec2591a152e5e78891ba958b45448fa869907f233f468085d722ce39bc5628ffd1aba177468c8b970fc633ac7fe8a6d1b9637341fc83bd0fa625dc7b58e15237a3ff45368afb234628d412c8e511a160ca47ee90091bfd46f682d81871e5e37fc8048fdd23792e5e69082591a152b168a891f50d320fe467e8d010bae459c7378dcb16fa2c2c5888b91171e35746758d1f158a0fe467e8d010bae35745c88bab1cde372c6358cd5077a1f4c7b58e151712468412c8d0a958b17748288ac517562f946d5843d125a3c447ce86791e012b1612c8d0a9a432eac5f28b93087a24b48accf1122b23e72797cafb065247543858e509e8f180486f4b899722338459a8b33198e33241ad8c1d17123d1c3818d949e8f2cd45988c9b1d9e01c46794b8991a210fc2198b891c863d1c21051ad97561ccc4f680591e223b847a691ac99ab0fe467e85dd1a3147d634c83f919fa34042eb8bab1482459c7378dcb239245448fa8a6714c2294c6ae8b7d19d62c445988b33166a2cdc68f8c8f22aa194c66a869907f233f468085d723ea35748b38e6f1b96299c5be8b9114c233ac5888d1f191e455483c8d0b0c02194c6708b5916ae2cdc59a8b331662294c5d58a4122a230947978c250c022eac86f8715072632b46558d0d1f1633245ed90bb0c0e2e4c72b8c6b1896258c8058f6a9e5f41447978c250ca6294c5d58e6f1b960fe463583bd083a1f4c4bb8f6b1c2a348405e8f8b217633241d68e9d17b63ea45628ad515b2470c7378dcb1b9a39c47b28dbf046235fc6a48d151aa237fc35c8e6d20e6318c5cb8d610e5644d43994f2fa3962e4c6e38bdb1896331c6648f8b195a38a46a28f2d198645d47218c0f181a2d2c7978b43140e38f47dc8e1518d245fc8f24cd59b4e2f8466a91f31c8a2e4c72b8929100231ac6258963220635847b5832513362e2485d8f33010d47963a08a5aa397181c3bd8dc1232934866908af115da2e2285dcdc1174e359462c90baa3eb1a641fc8cfd1a02175c5d58bb51482459c7378dcb239247d434c83f919fa34042eb8bab22ce39bc6e58dcd1ce245448e58c07184a47945368d5d19d63fac8aa8a4d23a2243c8e68a77184a301c5948cfd23de3fdc57e860121be1c546568a2d16f2368c2968ecb16a63a1a8e6cd19239a29dc5948bab15fa47c4745838b1c2a300c4b791a31f7e1c0c5bc8da30a5a46ba8f8cafd15922b1c53b8b291756))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc5be8dcb1cde2c146a38cb319c245846bc90a71af2271c6f38b2f16fa372c7378d47196633848fa8a75197242b48288e6d191a47bc66b8be120a636bc64251d1a3a235e43ab8cd49aa347d48f98cb9214f2eb48fa8a5720fa05bc828503b8e72295c81d4e6d960a351c6598ce122c2295c5508be5157a44fa8f9c739175a295c3298e8b20773a5c4378d6499ab47446f38b2f16fa372c73791f522de42b42ee9050a3a335e48e88de7165e2df46e58e6f1a8e45ac66a9154a2b3294413c8a8299ab379c5978b7d1b9639bc6a38cb319c236348fa8a510e722a0c13c816f20a147466bc87391bce2cbc5be8dcb1cde45bc6a3916b1966455467090f71b1945466138da2951b39145468f969e7f2eac52a86531d161f2474b509d99ae414c84e8b8aa2cf309466151f595ca47d26b5cd7f110a42e42938d6aa28b15dc4528a9b228935ae2bb88a515762ae41f98d6a9fcf2f6449c8dc8a3eb47d43ab8fe722ce39bc6e58b0b16221a641fc8cfd1a02175c5c48d5d19d647d48e491551e7e47d44868fe71722459c7378dcb0d320fe467e8d010bae2e246ae91551a1629347f391671cde372c34c83f919fa34042eb8d5d19d62cbc5c88ce114ee2cdc5998b11161647d46e6915123a2335439c81571bea331c87c816f15e22bac00590511c0245346b091591bda318c8f0854f15063d0c68f8aad171e1d6c5ba4cd5a3a239bc6e58a77149a35746758a4514861a641fc816f20a22b5c66a914d1ac245646fa815322fa385481d8a4d166e2ccc5988bad0eb63b848f98c59043a33748538e6ca07733047734f3f9b4e3cfc8aa8a4d1aba2e4481d890d1a153c6e78b90d11e353cfe245841719a539a63e2875b1dcd45661398b9119c22cdc5998cc721f22bc40058e011cb533565888b0b1b961a641fc8c6323c22a0c66a91f29f470764770514998c6148c8a451d18d320fe467e91d1149a29dc56b8e451aca3e8c3bc8153208e3edc5e2867903e22ee28e8c16f1a312ee67808e8c95af1ccc4f68ff9178a3b843838f1a9ff31ccc78889ed176a3e6c7ce81fb1e362abc5598f1917923b82732c7c519ab1d6c66951f595ca1a641fc8cfd23ea3f9c6808b0b16223352815c0f500fe40aa8b4cb531d9545ce5f4915b9726258c72b4cd58bae33b481251e9984e331c66490f922ff28b45ce8e291c4a30348c64fa3949a291452190c1232a3b9a8f9cb5916ae35fc6e68dff1a923452823c15313da411a7f3d1671cde372c34c83f919fa34042eb8b8923ea47248a88b7d07f233f468085d71aba33ac8028fe707f233f468085d71aba33ac8028ffd1cde372c6e68e71149a47cc7d18a4d07f233f468085d71aba33ac8028c6b22fe369c8f4850707f23574675900518d633545268ffd19c2372c6e6890d15da342c8ad8e15180245cc8048dff0ae645a47128c151842331c1e88df51e22374c399881923c23e6463d8e270e6a326c8018e2f19ce316455c912ca3d30fe467e8d010bae2934635917f1b4e35747fe903b121a342a7d1cfa323d2385409e8e65108624346858f651ff23db439c815716ee1de42208fb69ccb33f468085d71aba33ac8028a4d23d2385410e8de71b9637346ff90091cca2f14745870716e9399667e8d010bae357467590051ffa39945268cfd1a02175c6ae8ceb200a372c6e6915b1c2a08746ff9173201139964868d0a9f4729341fc8cfd1a02175c8bf8da7149a35746758ffd19c229046e58dcd07f224345768d0b17be40ec8ad91730a0e38548048c011bfe45a42b98e25182a308466383d11bea23c47888dd31dea1ccc029881923c23e6463d8e270e6a3b1464d90031b1638bc6738b0318b219e46348d391c5a0bac7d151f387f233f468085d71aba33ac802816f1a313f9e3ab9154a2bb0f448ae8fe69bef300470a4f6d9eda36fa7fcd1210efa23c478880531a721c1c78051e9976247a28b2cb031b1545a60c08cf51936468c275905b15522a946e58dcd07f237fc2b9900319ce19e47ce88f11e22374c77c8733103247847138e3518f604c42d18f991ac23dac4949168a2e7055c8b9517f9aba33ac7fe8aa3154e24345768d0b22fe309c6008e2503020d2c8d18ca1170a416a8bfce1507162ec48ad8ba7178e18e4733515b871645f45d88e8d02a6456a66acffd1aba2f7c4868d0aa26b44d4562cd010bad47d634c83f919fa34042eb8bab189a459c7378dcb239237348a891f5158a299c5298d5d16fa2cc45998b3516ae2d645c88ce10fc633548bf8a7d12e201fc6d382591a162f942ee905122ca38547fc8df51bee055c7208d7f145635247b58d151bfe09948f94ff98fc62bec6638cc906b6307487c800b0e0628b46d98c9b1c523cac728832915da38647218c0f181a362c71e80711ff210cc3f58e64a2ff1a648a891671cde372c8e491f5158a299c5be8cd507f233f468085d71aba2e442ee905122fe2f9412c8d0aa2ff2e4459b8b3114a62bec5d58dcb1b9a2e4c11e892d0c0e1dec7888ba722fe31643838e1515ae339c5a88c45042a02f47be8c7304b23e746854b89991e47945338a611aba2df46758b111a3d2b5e5ab8b591afe352468a4cd587f233f468085d71aba1f8c5c88b5916ae2ccc5988e6f1b9637346358cd5077a1f4c4bb8f6b1c2a2b5c4b88da7171209648f98d0b1bfe37d40ab8d7f20952b5e2eb8bab15ae) (ReplayFast.packedGroup 6 0x2c2c5c78d5d19d6347a870ccc719c146be8b491c90d320fe467e8cd51f0246bc34c83f919fa34042eb8d5d19aa47d48b491c91a8e3e045858ceb204a42b42ee8d18a35f2df47fe8ff50d320fe467e8d4723ea34042eb8d5d1fad428655e90a09f0347246a38e6f0d320fe467e8d010bae2e2439c91551f0246bc8e48d471cde1a641fc8cfd1a0237348fa8a551bce2c2c5be8a6d1ffa3fd45d590ad2112346470a8e8b074a175c4e3873921c233846ae8b750a0a342a870cda70bc2432488151af971e3574675902521ee347a5bacbab1d1631640ab873917ca37d48928fdd1f3a331c3bc890f18e643e45bb8b750016318c1f891d0a2d3372c737916922de1d5c8d74d31874a2dd28bdc8b922f546be6e58e6f1aa245546a3916922de454c8fa8cd50e7205bc82891591b1a32cc6704ce784f235928b4cdcb1cde354466a916922aa351c8a991f519aa42b42ee9050a2d3372c7378d470e7243dc6c68cb319c12ee62ac8a55225a2ee27a5cdd31e9a3d2c5208be522d1335666a875719cd2e5e61c8f7a9af735ec6fa4ce799ce39bc6e5869907f233f468085d723ea33545cb8ce70d320fe467e8d010bae33548fa8ffd1fea35747eb4b9796fa2c2c5c88d5d19d640947ebc2590bba342c68c91b58ab22eac52a907f1d1944c67f68f230e3d37465618f18a3e31a348824c859756295464251bd897a36f2690c9771a413c0e60c8fd099cf33543ab8ce6a33f3f940405189957a17fc07b4fb996963ee2687c0b1059a343a673cce722dd3f260c88c1f2349339e6a3915323ea33542ee905119ce2eac52a85591dc2054c8944ce784b2461a66accd519ce39bc6e5869907f233f468085d7171245547c08bad23ea295c7e482790ab23b847aa89ed13b6137c8a68d651b2629f455e85089f931a641fc8cfd02de3462673d19119a938f65d68a5714ce27b471e861d1dc53e066e5869907f233f468085d7171245546ae8ceb175a47d452b8a7314ce40943298f8123ea29846e5869907f233f468085d7171245546ae8ceb14e640946c68ff70a0a342a7c0d051218f15648638de99eaa01627adcc2521be32b47c5511f975a295c88f8d6513da3b843e48ee29fef2eb45da8a571542194c5f28ff717ca29043998f5b1e2237d27fbce450ef21fcc7cd909da13a35ee7708152a23f2eb452b81e5144e447a66accd51cde372c34c83f919fa34042eb8b8922aa35ec34c83f919fa3fdc5368e6f1a02175c6ae8ceb1a3e37a465c8c311ffa40248fa8f8119ce24346854f8194da1a641fc8cfd1a02175c6ae8ceb1a3e3fdc6f48cb902de34626bdccd51cde372c34c83f919fa34042eb91f516fa2c2c5c78d5d19d6347c6bd8e6f1b961a641fc8cfd1a02175c5c4915523ea29547c08e6f1b961a641fc8cfd1a02175c5be8d5d172247d47e486c920fe46227e4c90d1a153e060c68a829af739bc6e58b7d16162e3c2eb8d5d19d6347c8128e6f1b96175c5c491551756295487b86c913da3b841d28f0099cf372c6e68e71225a339c59c8d7a9d4f0e947804de9975639bc34c83f919fa34042eb8d5d20123ff45548aa314ee47d452a8de91d4e1a641fc91f51b9633f468091c91f023f248cf8dcb1b9a243c6ff8bab14aa3c0c7708f551d1a054c4ed91b11a561d828cfc5e11b4d3f2652a818d1ac93e062828d0a9d4f346413c85591eaa276c6958fec9e07372c6e68c59001e0e9470a8ce718060fc40798c451c5e12dc08e8e3b16b62c942888d10a2d337d48dc4de99756295436489ed1dc20e947804d059a0a18f408e8e6ca31333f40b78d1899ab33548c48d4719c645546f391f51bd234ac8fa4de99bd2335c8b4890d230d41fe8968f009c7b1b243998f131b5e35d2896c55914aa2b048964e5394aa003c5d88ee0a2d336446c68cb319c1451e08991469bd337a48078bff22a62df452a916902de41442ac8e5322b236346598ce0a2d3403c6138bff22a62df452a91691bc21ab41ad826f21f205bc0058703145a35a48288f391d8a326c5ce8e291e5a09e4712918d1c86359460789ed1d0a45f4701813d02f601f47dc8b03167238f26f4c90d230d394e6138e07148a290c39989ed1e2245f47708df51c062f146f08f9d0d5a43e433c8a2d173a3894734821d16e938f661b8e3ca2d329145218df511e23c4477f8733237d3a1e38a91691d0d473624591be94d722e42458f969b232f7c45c848b1f2e36448df4cd59a8e45aa8c4cd47231235448aa8cd51a5647d266accd519c2351c6594cd599c6351c8a98bab23ea29546f38d8d22c243dc2ba8da913da016466b8ee11e9a15648d390511bc238142829186990b15645d34e87995a3a1a736ce2f1c7a17bc5814b8b9a8e32ca84ecd651c8a0e043bc8ea31ba63e6a702cc1d04de0d6c5be8a55175643dc4f68ee1001e380c601855920a20e9462c80591e9a3b643998f171e221b2477c8ef71dea04ac2ba8e0714822f947cd8dab22b6395c1428c6b1c0a3e946258a8b0ff2427452a89211902364c55e80f70892097a84ecb7501e636545b487029aa3351c8b550a79eaa3a8a8e8cd171b75379e6f38b2f16fa372c73791d1160a351c6598ce11ee6458464790a71af235448aa87571bce2cbc5be8dcb1cde35e48fa8cb9215a41446bc8a571542351c6598ce114ea42746bc8be5227e2b0c5c5509d991a47bc84e50a79bce)) (q (ReplayFast.packedGroup 6 0x39e282ccafb065239425ebcbd720b1375e5288dd6a25f192489751af94aa2eb420b91ae96fb122472f4caf995e397a546c48b151946be81d8e8a99b7336c2f54ff79fee46bc34c83f919fa2d645be8a671a02175c8f28f8122aa35746758a471fee46bc34c83f919fa2d645be8a671a02175c8f28f8122aa47246ae8d471ffa3f5c8fa4a478eae40127c0cf81235e2d647fb8b7d0d320fe467e8d010bae357467591c91a8e39bc8fa8a551ffa2aa45368aa5148e3d94216805b218e1a641fc91f51bce46bc7fb8dcd23922d645be8cfd1a02351c2eb8d5d19d63e047b28e6f14aa3ff45548aa51ce2342c6688e6f14aa2aa45368aa519fa2eac8ef91b523622e8c68c8d61171227dc66c4cd1a00a35c40b78685134634647b58d61049a3342863cda7218e29b467e904d200a05bc58650c79a1624348028bab218e17847798d191aca39148a38b8918c624a46b0907b134621c472c8c4b1c0239da7b2cd2b23e939c68d78b591fee2df434c83f919fa34042eb8d5d19d647246a391f51b9a39c47b28505184a34646d1827900161c0c6a18cc318e63354843890d2009421e2ac8a551756421c7708f6d0692107469c515d97ae45727c0cff70d320fe467e91af16b22df47c08dff0eae3fd26ffd1af16b23fdc5be91c90d320fe467e8d010bae35747fe91f51fae351a7c0d1f5235e3fdc34c83f919fa2d645be8d012392351c2eb8a6723ca45547c08ff516b22df42eb869907f235747fe8dff1a5633f40b78d1904f215647d38fec9bff24346854f818d320fe467e91af16b23fdc5be8c4d14ce34042eb91e522aa3e0480491af16b23fdc5be8ffd0d320fe467e8d010bae35748fa8dcd2392351c6ff8d0b0d320fe467e91af16b23fdc5be8bab2392351c8fa8a551a5614148984dff975639bc52a8aa914da2a9467e91df236a37fc7538d19228e2e246b089f719b241346d34cd9883e235c43882730a363e4c66c8e589fef372c7378d511fee45543ab8dcb1cde351c65f8dcb1cde35447fb91551a8e47d48f3825919093fde6e58e6f1a8e454c8fa8ff720fe335c5378417196638f4673816f20a129be6e58e6f14de2c148b0914f19c141fe5378dcb1cde3fdc6a38e0320fd3fde6e58e6f14de2c147fb9161229e3382642ccb3191941fe5829161229e338265fccbf197129be6e58e6f1a8e3544537915520fe09648c3507f9b9639bc6a88a6f22aa39bc8fa87570bba45bc69b8bab20fd38ae87c8c1d1c553a3622d9010a0ff156452a907f1d19431e5d585e1218d29be6e58a6f1a6e39bc8c88d4722a647d464291f51b9629bc69b8e6f1a8e2e2c83f86c8971745646c68cb319c132168c38c85121a45ba642ca4514862eac64290c70aea3a4a537cdcb1cde29bc5c5816f22dd2e2e6a38b8b0a0a461a5c5cbab235e46446a3900f22a647d452a8b591bce2e2c6708d8d0aea36a48d08cd71c0a3782537cd2b23e92e2662d812319a2358284ec2591a1546be8d7869907f233f468085d7213a39bc6e58b8914de45545888b7d1aba33ac5338a751e021a641fc8cfd23ea42748d78d010bae39bc6e58b8916222df46ae8ffd14de3f5c8aa4f018eae458a753ca550d9227b47538ee094df46bc84e8de714dd47b66208f7a9a63141c6b24ba394aa2e8c6188d311d1529be34c83f919fa34042eb8b111cde372c5be8d5d19d6299c7fe91c914ea47d453791f51a561a641fc8cfd1a02175c5888e6f1b962df46ae8ceb1ffa299c52a8a7523da34ac67e8f011aba33ac5338a7523b6061c695842d1ffa33845648ac71cde372c6e68e7114ea2c3c6df8bab1a5639bc6e58dcd14aa29d47459031074a2dd26dfd0091eca36fc69991df1bfe14447c9800b1e7638047c491b11ac2048c0989110a3b705bc8b14f019a3209e42ac912d1fda3c0419f51ed9a1624348b18bab23da44c2537cda714de34ac5338a7519fa41348b1816f161929be6858a6f14aa29045d585e11de606346b24a6f921a458a668c1131002451c66891b39df21b22779cbe100b23d348ad8ef31cad2c3668c82790ab23fb47d3d07f067d41365f58bab0bc24134885cf4b00b144c668c82790ab244c28d8ca550226451c364873313da3c4476c91b12215477e5d58a55121e24847a580591ac9427684e8d47196633847b991df1a8e47d48f387571971477e12c8c8ca3cf47246e591e6974734546ff51e78bba46d469b4cbf997e3dca8e9cbab1d1542768d791571a8e454c8fa909d19663fdc7018cd7082e38f4673816f20a142768d78d47160a45846598ce0a09b295472287f30ef22ed45ef909d209938f671e8bdf121a3232701c4fd175a47246e591f514aa309c5c28a2d173a380c4f6816f23a634dc53e91e69c0729547298ee11c0615646008ba31c493fde6a38cb319c23dcc5d68aa122a647d452a8bb5160a473c65c8ff7191a431c82891ef19ae2f8471e8e4512521fcc881832509d22a745d380f91dc5431e52a90c6a3cf09e452a85591e461c7c34b8f5500b2451c6c9850915823aa28e7cf7322c2194c65c4ce794aa339a8e9c16f1aca09e469b4b9b95823a826f2c9cb1b9145a62be8d6ca35f46bc3ab916899ab281c4978ecea23f46fc88f8cd2a2d31a641fc8cfd1a02175c8b48b8922aa47246a391f514aa335423987391a5637940b791ae9bcb346413c855922b23fb47458b7d175a) (ReplayFast.packedGroup 6 0x3d1c6568a2d16f2368c2968e869eb73d6c5ed91c9154246443298d5d1cde342c6e58fc9184a118c6948ccd21bd3f267e4865315422f6c5268bab176a31747618739047a3a5c7228d65172602d43f988811d422b6455b91ac9d87194c5508bdb149a2eac5da8d731af23b0c6bc852918b2372c5508bdb17562ed45208c5d0d921ccc4f680591daa3b8c7a68e5722b62e4c7258c6b01c603041048fb11a762adc7b58f63197612ec0ce87f305ee3bd46d84ec3a292391440087f31ac22e0c62c8ab71ec63a8c0ce88cb1e9a36c46358b929f933a2c7708e8f0a5235e44f6877b0bd2452472288010fe6358478c8ab91576337c69d864100523f228e4cd010bae2e3c68f8d5d19d546b67d4900b9f623d7c1d64fc9a2b62e4c7b58c6b0b3636c286fcf8b0776437a7adcd8d19c235747ad8d0aa2173dec2ae5187a2aa15d45308e1b19fa3fdc5d58a4d21ee340439c89ed00b235e47708f4d234e461c8aa8bab0aea43dc02c8f4d234e33f468085d71aba29847fb910b1cde3f245268bab21ee27b477087391af217a402c8f4d0a5215d45858ba11616372c5d58a611ae6402c7b18b831b56371c0ec904b17a62fa443a8e151b4a3dac8d1860b095a30fc2d7855d1c713f268b08ce11eb6342a8c3cda719ae461c8078de11cde3f2438a91a31c2a07645c14f5b998e332413d8f5a9efb3df405e510b9a8e14148c34e1b99fa386c67e910b19fa46b48e48e6f1d86338463291a92269442e65c916f1cde340465f85d71b4e42147699155221632e47b98ce119fa34042eb8ff714c22a2c5c68a810f8a29347d2815711e2054c7888d791dde1ccc2f491491f463d827d2cafd161635cc6fa8cc9198e307487c835b00161c0c5168d691942468c71484eb1c2a3e945f38d5f17623cec79b8f33149a1ce4745914918b2076457e8b09148e1f0c70f871b165a2c8c5a882730bd6337c2a78d4c9abf14a46bc85e91ec223cc3e18fbf181a2dec6af84d91b4a412a6afcd5f1da2107c5b6916c9f4b0d6c7ce8aed1f49386e70d8cfd177a323c6bd8c8f19fa3fdc6a88f731a0239bc68c8ce10bae421454c910a9af744d46708f729c3732e48b78d191a02175c8428ed322aa386c5268ad71981386e68f8d5d19d5400e33c8b8295332eac5f28a61196e2bf454c815711e2054c7888d791dde24b42f48dab18d61f4c4bb8e151ec2300c4b78fbd1fa23514381900321f2337c66386790e0e155449c8e1b1af62efc54d8fd895332bf45d58be5151e3e746fa8a990cf233246638dab183a1f4c4bb8e151776291a877d0eb1b292ef65219155148a41e45de8be5175629347628d8d224a3e7467087791ff22ddc74a8cb31eaa351c0f88d18977b2f945268ff921ed3e8e3e18ff717063e8c38190f9198e24e45de8b0b18b2076487791e2977b2f6470d8bbd1d1d3e8e57e91a31fa238545d98fa2951704ac5268e450e721ccc4f68d791e223fe45e08bc51dc22e0c8d0ca8f15662adc7db81fb197544d66598d011b4d2b16562910aa353323c5f28cfd1fee2eac68085d72352055c78885291af2442c4968a611b56357489a8ceb201640d28d4ccfd1a02175c6478be51bea3e747cd8c4f22163fdc5478be517562a6467e8d010bae29846d58d5d1992331c67590f9206a1c0c8d18e1502022bb47d2500b95fa2c2463585e91ae634546a4900b1c2a300c161896f23463efc7dd8fbd0e063ccc79d8d45235238bc5a98c151b462d6a805cafd18d6040416c8f611b4a23cc3e186b9192d3e9687c8a2d1c522bf43818c1d1c3230347e887c31f49442e68f8d5d19d52da660e843316d2111c7214a99948a08f421e86070ef635e45c18ab115663f6c5d38a991dd13e9625e8a469deb317477a8ef91f4a318c2918c811ac13196521915520f2472467e91ad1d8633845228e6f1fee34042eb8ec518ca455483c8be51bea3e747cd8c4f0ef2442c6398bab149a317487b8575198e27b402c90f91daa3b847a6800b18b22acc5c98d171f6231ac0808a4711e636ea885d10b121e31cc5d58a4d148629146ae8cc9198e3a4c77f8ceb183a43e46e08ba7087a347c0058a2d1942452462c8ab3171e345c7148a4715fa1f0c6dd8fbf18d630347208c4b1c3131966d38cb29c371f8470d4ec591e23c4439990f71dfd442e5d58a4d22163912761cbe518ba3fdc5c88f731b1a323c530915522c215d45848b0715fa29348df8bab208e1ccc02c8ed51dc23c447a68c591f3a395c5c9915b18e62acc6258c6b1f62319c0808a4711e636ec18c88111d8632ac7628d0d18ca1f0c4798cdd0e362d445968e091ed60f9c80551c99fee351c66b91c918ba2f948fa916b1b1a455452691bf1756411c399805923423b547708f111e9a378462c8f9d172643e46398ab318d6002c7d88d17020236ec4798a46a35b372c737916f1a8e46b46e58e6f1a8e335c8e48c5d17ca45ac6c691550aea04ac5208a4d237e2eac82386c90e6601648d08ee11dea3be47888f4d1bc231647ce8f9b1b56395c8ad90f918e60a146358a8b1f4a002c8ce91d0a35b34dc8d691f5196633828d6d1ad196633828d6d16b1b1a455452691ad237d47d68b58d8d0aea45528e4ccb319c1291e6c38f611f032ce46a64ff795ca3fda52bca57175a41f284fcac3213d479675081fb1b9145e65618ad11fb12e962948ba51b4a2d548bc4e79898e))) (q (q (ReplayFast.packedGroup 6 0x437e0928b829af32cbc7fb8b831aba175c6808d791a363e2c68185dd1c21340e5fc8ab910f6326e0928fca9af337345978ff71aba175c70e8d491f1617a45ac8b571af237346a48b5916ae326c5978ff71aba175c70e85af1c222e0c0928d029937326c84b4d799ec21c9c1f890971c222e0c725c7072045326e6ae85d71f16326c81187070bba384264dcb2f17063fda5cbcec1172d34368568d189c3b2cbc7fb8b830bba2ae470e8f8b02ae2e446718d0d157238747c58d1b193617745c884bd024a38442eb8d5d04b2342a64dc1d9203d34366808d190bae04946ae8e0b1f962f1c7ce82591a15417655c8f8b1a02383c7088d1b12a241725cfcab9110a055c25e87c7050a3eda852cb5916ae4292634cdcd1a923e2c4428b5916ae2edc55c9023119a31a47c5888517da1b843e382f714923a82634cc83190e2da63028b0787e61f1a70ecdcd165e3fdc6a48f8b110a17a45ac8b57166e2cd45988e1d160e2da484b8ab92046233462c83a519e623247998cdd18c60ca42bb88b11ec12da661f8b2f1fee35cc70e8f630bba2cd45998b3116d2304c6168c23185e362c63483d9095a10fc6868b9e96d32da464d8b35187e2cc46c58c0117662c1c5978ff71ae638747b185dd18ce3e2c11e8ae90bd22e446708ce316222c2c7258b0715f60ca46bc85bf1b66466a725cf611c96437c8128f5b18e612f40928e1119ee175c6ae8d0b1986350c3898e39095a1fac6848cc713fe2f6c8414b698e6a2cbc7fb8b071ae63d8c2ee85e916662cc45b48c73125e1d5c6e38d5d0bae38446818f61065238d25b4c55d0e2a2cbc7fb8c3f1ae638747b185dd198638e425687eb0eae31a27b5ccc31a153d6e59a8c3f1662362c6008bb319e6316470e8ab9160e2cbc7fb8d731ec617746338f8b047a2e446708ce31f962f1c7ad8dcd1a9229dc5ac8b571ad53d6e7088cf70bae35746e38847125e317c6a187131c7212b43f58d09198e27fc841ca2b1a4d437e6e68d4914ee2d645ab8ceb1aba175c70881251ad5392e5978ae916222c2c7258dcd165e35245748a7716b22d5c5888b0b00fe03d45c78d1f19d635742eb8e11024a35aa725d02519d635742eb8e11024a340a8cdcaeb1ca142a66f98b4b1aed35e65998b31065238d26e3cf8b02ae2cbc5748b9116222c2c6758d0b204a2f947ce4d039b9a352453b8b5916ae35aa634cab91f1631a42eb8e110e0e04946818bcf1f95340e55c8f8b02ae2e440928fcb178e3e746858d031bd63e2c11e8b2f15d22e445888b0b1a1633c46e38dc49a0735746848d030bad31a67c58157172233846ae8cc71a162f6452dc4bd1f39371e8128a2b077a3902583c5dd1c3a1d5c12c8f8b165e2ba46718b1116162c1c78c8e111c46175c52a83a51aba3a2c6758bab20493c6638381570cf23e745e38bc516bb3f2c60dca9b1d1538765978b831fed2c1e6f58b2f15d22c445858cf1160e409271dc07f19a53d567ca83bb18bd2c1e7c58b911a1635742eb8e11215a383a629c171216d43ae6478b2f15d22c4458590989f1737345ac8b571afe3522811cab917e2408a850c8c12141461e61486b91bdd3fee3898d769c0f323c89a8ce11ee5372e5d08d130bd134566128cdb1f2937667b98c8f148a09646ec4a6994d23dcc64782591bb1469e5d591a6a01f46446a3900e967730947e887031b4537366e68b3b1fee34546b94d97942a3fa63f28ceb1fd237ac6cb4dcd9b9a372c7378e0722a73fec8a94d559a262ba65748d551fed47268e491871c3633f46c68ce1226a33f48aa8f8b1b1a290c52290eb18a629cc57e8b0716162ca467e8d010bae33845268bab1d2a32cc6ae8f551a8e342c7378d19180e30941c58e15180625bc8d18e3b1f7a1c0c70e8da31bde306c5ae8e84a1d7290c5228d8d19c229cc57e8cfd1a02175c5268bab1d2a32cc6638f551a8e39bc68c838b1c2a300c4b790ea9f173a7467e8d010bae36346708a4d17563fdc6b98cb31aba331c6648d4719d6342c60e827b1f1639bc68c8d1f195a38a47948d45171e41dc5768e191c86303c6068b4b1e32194c8e58a4d148235cc62c87070716385469491951aca1d0442183c71b8e296c7b18a4718d235e485491829e333a2c6bc8f629d3b2f6c68085d71b1a33845268bab176a32cc6ae8d4719d6346468f8b8f1542194c8e58b9312ee1f4c72b8ee11d1e2e9c4f683ad1d3a39147d487f315b23c6272bcbab17b6194c8e58b9312ee456c72b8aa1149a466c39989ed00b2392c7714d298e7235e45c1519b949a2eac8cd4fc99dfe1b22875d0eb21f147268c391551c3633f47fb8bab149a43dc39c89ed1af23b848e49155175615d487b80591e9a29344f68ee119fa1ce46bc852914c23fdc7e48bab234e3b842f48cfd1fee2c2c5d08d2921be30946038afd16162ca45da8d7317822fa45c18ab71ec632ec5488d151a9236944979029195a3a1c5169082a1bf437c1378601161631645d58ff71ae6395c6d5915b189631ac7ad8d371b963dac5c181d91ec6385421f8c0312de2da286fcde11a8e34643838b829a532eac7708cfd1fee32146a38d190e0e2e0a7e4d00f1a8e34643838b82a393335c68c870717053d6e7fb87071705461e8c38e1b19fa3634670913519fa34042eb8d8d22aa29345d58bb51fee3d6c67e8d010bae363457e8b0b165235746858c07184a) (ReplayFast.packedGroup 6 0x35ac7b08e99212e3dbc63d90bf0e4e346c6818b829edf373459785e91fee2e447078d571c222d645ab8d491d32425c7098f6f21be340476187e91c1a09cc6e68ff7165e437c7618c6317222d645ab8d491d32425c6168d731f16037c5748b37166638b462d8e5b03161dbc7b18ccd19aa4182709cc590e0e337c5a88a889edf37345ac8b57165e3fdc6a48d791daa355c7088e99212e17a453b90df1ad63d848aa90eb19d631ac85f8c7b0d72415c7b78dcd17222d645ab8b2f1fee35246ab8e111d32425c61690df1a0235cc7c58885166e2ccc7618c630fd20f1c7068e8b04e62a6c3e38c751c263d8c0c5892f199a41827b7cfe91f16271c5888b0b178a2eb47cc8cb711723dba85fcdcd16b22d5c7fb8d491aae384474c9097172230b45978ff721be35cc7c58b831ec62ae43838fcb125e41845ea8ffb9a863fea74ccb2f1f16392c5c14a89985a30f45444d578a0a2e4276acfe9165e2e447fb85e916222c2c76a8f610dae29346ab890f0eb61f147b7890d1719355e7c587391ac93b565c88f8b0e723b547ad85051c213d6e52683571ac93b5676a8ceb17223d6c6ab8ed519d63a6485f8e109eb73d6c2df84eb1a8635a44868d3d1b9a2e4476a8ceb1a922cd463d90a5218a415a69ecd3d1fd22c445858fee9a7b415c7a38e991c213d6e7ad8c631c1e3e2c06f8b3316622cd463d8d3d18d623948158dcd165e3fdc6a485e916b22d5c85c83651ec2425c26c872720ba2e0a815d02b1c212cd66318b2f1c1e34047fb8f8b110a3b0c85090df1c1a27dc7084f5b9b9a35245ac8b5716662cc471a8e5f12823d6c84b4fef8bc2122c20b8feea17f14145c84e999b9a2e445978ff71a92437c1ab8ec318f6429474c9057217e13aa6abca4d1a023e2c39c88f3108238448a68e0c9dab2e4476a8b0b165e2ba45888cd3204a24345c84ed59daa0d5c2828e109dab29347c587391ac9334e5978ae916222c2c2ba865319a52e466f58d791fee2e4476a8d0b19e2357487585d722aa34046ab8b351bd6355c6318d791daa33c48759155165e3fdc5268b911a1635742eb8d011f161ce457485e916222c2c6608d651a3e2e3c52b875b1c1e3d848a688411c192cd67088c63149a3e2c39c8b2f15d217a45888b0b16ee35945418d1f171e1d6c7b089f718d320047064d579bd62cbc76a8cf121d635e48aa8a4d1722342c6ae85d71f161ce45748b111616355c6f58dcd16b22d5c7fb8d4918d2425c5c88ed51a1635742eb8d0119e243ac6bc915515b62cd26abce111aae33047458d1f175a2e3a70ed01d1a352cd65978d73166a2cc45c18f630c16387462c81d91b76346c8a0831898d32cbc7fb8c691705437655d90dc9aaf3b545c88d0b1aba175c6808adb166e2cd45988c590ab20e2c7078d1b1aae337270eca4d1f162cbc5748b111616474c0b790249dab2cbc7fb8f8b1daa33dc5c14e3b84de3e5267bcab3156e420a76acb2f1fee2e0c7c581571daa2cbc67b8ff69dab3b545e38f9c9dab3e2c55c8fcaa217442c6bb501b8fd6182c6d64adb9b9a35245ac8b5715b6425c80d8ed51fd22f147fb8b1116162f9471d8ceb1aba175c70e90930d22400c7084e1d965e34046bc8ff71f1645545268e8b1c3a346c2d78e110e0e2e0a71dcd791fee3e2c5978ae919c62c4458590eb1c7640948aa813d149a3a2c7058b829dab37346f5901b178a2d645ab8d4915b6425c5c88d0b19e235742eb90eb1af245545268b2f1a023fdc7c585e91d163b547fb8b2f0bd20e2c7328e1109b23d8276acd1b0e4e39947b050039f162cbc78c8b829c3b2cbc0ec8b82a037406c70e8f8b02ae3e7270ecdeb1722342c6788d5d1c3a175a815c5591a71406e6f58d79203637345ac8b57165e3fdc6a48adb212e17a48158f6109b235e48018e110bae357467590eb1daa455280dccf121d63b548aa502b9b9a37ac7f48b5916ae2cbc7fb8d4915b6425c6bc8f8b047a2c44585902b1daa37346f58b5916ae2cbc7fb8d4915b6425c7c58ceb19e235742eb8d0117062acc33c8e110b5e346c526901aa05745548758ceb19e235742eb8d0119fa400c70885af0d221af468d90931a122ec4815915a9dab3fdc5c88ed5149a3e2c5978b8315662abc7458bc9227d3b566858d5d1c3a175a56dcdeb18d635e47fb8b2f15d217a45888b0b15b635742eb8ed517ce2fa4678902521d6455486b8e651ec13b566f58c6b15b635742eb8ed51b9a2cbc6358ff71a9234fc5c14ed599e238766bc90eb22aa31ac7fb8f8b047a2cbc57485e916222c2c7328f6121ae40945d58e1d1725435e5268d011f16203410e8e1121ae346a70ecf8b0e722cbc5748b111616194c87b8cd29ccb2cbc8758d7922aa2ba45888b0b0dae39946e3ca4d1f161ce46b24adb9b9a2cbc7fb8d491722342c5c18d3f97ce3e2c1ca8b5916ae2fc417f8e3f1a7e2b6c6438c8315a6420a71dcc6b1f1608f45978ae90bd22c4458584d90d223d848128bab17ca2e4c6d58e3aa35b2eac7455083976a055c7ce8fb7178e2f040fd8fcb14923a826bccdcd1af22cbc7fb8d491f1617a45c88b5916ae420c12c8d0b235a371c84b8e1d1ec242e45cf51ad965e2e0c7fb4dc782ae2f9c7ce4e1d84b2420c6bc8e1d0626371a761cf8b110a2cbc2bb8ab91705420e6bc8b2f1fee2e4467b82591a1533de25e8b829eb72cbc7fb8c691705)) (q (ReplayFast.packedGroup 6 0x2b9c55e848d031a45545728e06950f35346448d9699db33b484c511f8df6062c57b8e5c95bf2b3c6bf8d489753055c6a48d251fee2b9c0ab85291a9e35245d48dd31032334c6d2810b159e35fc6188b9907f233f468085d71aba2b7c59b8d55010231f47cf8bd317c2447c5738ff71752042c6e988191f3e31f45f08bd302ae353c6a48acf1afe14a46698da5187630c45cc83f919fa34042eb8d5d15be2cdc6aa80811e3e298453a82d1150e122c7b0826307e63afc63b8f6b18e61f1c55c8ea8a23f2a5412d84171ec2098c88f8c7307e61f1c55e8ab919be281c6468d0b1c9a32cc7b990531a8e323c1898f6721d2455288fcae71fee055c6a78d4917522b3c6bf8b37152a096c7b08263082e29ec5318c3b1aaa30c45cc83f919fa34042eb8d5d19d63dd456f8ad9223e414c5658d0aa23f2b9c0ab8d4f18622e641fc8cfd02a60c4c6bb800719ea13f43ab816f1c4a455c68c8c011cde43fe8be8e1495b329cc7269099204a20c48aa4f6b99d63dd46cf8713000e350c67a8f6b0626465c65b8d1f106245528cbcbff232d3dae65c8f6b1ee52ea60ab8c3111e235d45d48ad915aa35246e9881902a62fac87f8ae71ba620640ab8d4f186223c46ba8ba915aa355456f911f17320fe467e8d010bae35746758f75211e122c5ab8ae71a02175c6aa903a96af3b4c65c91551ee6096468550ff952a29f453f8f9f21fe2f0c8e0503ba0761d5c8aa4b599aba20c4685503b9aba323c7b9890d1a152ea60ab8c3111e235d46a48dd310323d645d48a951172311c6928abb1d6932967b98c8f22a92a5e52691549753055c61888f11aea2ea40ab8d49152e34946524ba982ae35246e988191e3e349455d8ba921fd396e7699154a1c343847b94ca59ba620640ab8c3111e235d46238f1f15763ae2623cbc715a23e6254bc15714f230c44788d751e3e2fac367835107a23f6c54b8bf51d512a5e78f81531dd22a5c75c4a9582ae30c452188f1148a3bfa5d4cbc71d713a4e6178c2d1972342c7b9511f9fee055c6a78c3111e235d459b911f1d262fd45998cde9d27055c61888f11aea3a4c5d48be11ba620640a988f117d645dc85b8fdb15aa3ba454a8e9e9d27055c5218c311ba620647ac8e211d25447e0ab8a4318623d6445189711d2729147494adf82ae35246e9881915be2f7c87f4adf82ae352456f8157223e29f478f8ea91a9214a47ac8b5519062afc5fa8d251d692b7e6a981571e3e3aa45ef8d491ba6020440c8d25157212f47cc8adf0f8d447e0ab8a43186229145ef8d491ba620644788eff150a34947cc4b3184c630ec617831321512cce6a78b391ec541c659b90711ec5344e5aa8d531a913e266db915496032a8c5548508a11b2e44564cac715924232825c2ff17ce3e72736c8c9057e39b283ad075209633e47f98b98975f1e5c5d78d6ca1eb0b0c87a4dcd9fee2ce466f8dcd19122cda8b2cdad1aee12b4609916494bb37d46634e1793f60bf47a251bb978e46ea8e1ca4d2385325e5398c969e5f129479750fb98e243ea6e1cc571b853a365638e8c9c5709bc7154c67989a319c70b5011958e40427f1ca5d1fc53f6e52e8fda9fa72c047e94af795ee3e22596caf71659297e5538a5e9ec741d46898f62966f344c2f450bb949a42ea871c4eb21c52c9e6198b26a1b331c486c503396a640ca7a5cbab1e954636610918ca20319b4880514788823e727f4c5e11fd1294652891469d372b0c74d50bd878642f280acabb2029474e52691d2a04f2b948134ce38cda36e284cd099191d40de5ff8415206d3e066cb8f811b993e2e6cb85e91916344a68fce4d22c235746854e4d94c235746858d8c9f6739347d950759ae63fde5738ff69b8f28b467f8d7699a72f8c0cc8c7ca0ef307c83b50e39142438c7134a77a18a44566d1911496230b8c6ce50d3a1a63f12574cbe31f312e6e5db8b9a99e313546ce512b831a15da84dcc211c522e744158e25181a426c70c4dcb9f32028c6e4509b989e3eda5c8cb912136372a5d0cb911742372c837912b1a9d2e665c88dca9c132e4474350e9972243a282fcb91174217a454f8d131a9e417c70481bd17322fd40928fca9a0f2e4434c8d0720da3d826e6cb911c1130c66188dcc962b2e4458a4e73972239ca783cb911e0d37ae6f58cf096b72e445ad4e8397223a0a742cb911d093c365c88f0c9da32e447684e75972239d2764cb911d91365e5c88ba09bfb365c6fe4d499a923732597cb910a3941f652a907c9af32f7c7ce512397ce448a875c2ff19bd2e465738b90a27328c489c4fe9949a2f848654b9197223fa42eb8d5d19d643ac6bc9155165e2ba45888b0b14ee334c486902494ef29dc7f485d71aba33ac8758d7922aa318c6e34a7794ee2c2c5978ae91fd2175c6ae8ceb162241d48128d1f1af243ac8aa8a4d1f16474c62c8cd30e72338c59b8b331662447c6e38e4519ba311c4998689194a3d6c68c8af11cb6383268fcd791fd2175c6ae8ceb21d645546698a4d1f16474c5d58739165e2ba46718b11161643dc68f8b8f20763d6c7115075921a2e42849d09302260bac71150939c1a346413c8f6694ef14145c84ed58c823dea7f4cfe91af23b5453b915517223e2c5888b0b212614145c850939c2242b44869092988b311483a4a779b9a2cbc6808ff71a923e2c2f48a7716b22d5c6ab8e1121be) (q (ReplayFast.packedGroup 6 0x3dea853cea314ea352429490a7148236945d28be3148a290c6188b5715722f347cc814d1dfe370c53f8d74979b2fac08d819717fa1f1a520cb571d46471c5f58601214e2e0c6168cc3072632b46a48d2514822f3468983f3021630cc67491c1180e29d46ab83f919fa2ae46e187c7178e25cc5fe8fd915221c1c73e8e131ed12f366a78d491afe3d8c2c68af11e152ff65da8a45148630c432b89731dfe294c65d4a419a9e352452086dd18ea3a8c8e390a7185a2e0c661839319d247046568c071866344c73e810b1c2609645fe4a419afe06cc7b14e1395ce29646a48ea31a4a355c1fc8cfd15f6384c68c8a409c273fdc6a791c714ea291459b8a431862384c5e683571e363a445d68e8e979b2b9c6a791c71aaa355c1fc8cfd1a02175c6ae8ceb22aa40d45d68d491a4a2f345738a451a9e35546ab83f919fa34042eb8d5d19d63dd44b88aca979b3e7c5d38324a3832b9c6a48d250c022fac2168a75176a29146ab83f919fa290c6188529153e2c8c8e085eb18ea1f1c32b89730bc63bfc7908a531976046c7cf8417179a09648ab8c8316a63d9a8e0cae71aae0fe467e8d4900b635fc12c8b531ece29068279156a14f2b9c6ab83f919fa429c6708cb31a8e3e1c68c50a79aae0fe467e90a71f0e3462853cea3238e2b9c6a78d551ee6323c12c9155188e413a54ec7fb16ad471e5738a751a9e35548e38a9d220e34748538d5707f233f47c38d18a14f351c8538c84953b2b9c6a78d5707f233f468085d71aba355454e8c8f1ee635e46854a9d95ce471c53a8d4f1aae0fe467e8d010bae35746aa8a9d1a8e34646bc8d0b1ee634745298a4117c232e43ab9155082e470452789ed1c8a24a46238f9e948329d46a78d551a3a3dcc52090c90eae4552520ccb920a6290440c8f4d16e6471254ecba9190a2f7c7ce510795ce355c1fc8cfd1a02175c6ae8ce11a1632cc81e8d191a8d29066238fa0a193294c20b91c1149e3e5c4f690c8a2931c1c5ab4d7997522f7c7ce51c7a38e2b9c5d48a751a9e355c1fc8cfd1a02175c6ae8d551af2342c7b98d1d191e45246238c8f1482441c5298beb176a39143f989291f3e0c9454e8ab916ad29062ee9154a293105c829875722a9441e5299106a38f2b9c53a8d4f1aae0fe467e8d010bae35746a48d55160e342c6468f731a3a32cc6478a531a8e39bc7b391c709de45546928417220e45228e3ca75238e3fdc5d68a5318e629046a78b3717c225c487e8cdf15663b84274877b0e8245dc8dc51c782de32e2883c7331e26441a87ecc5d155a190487e8ed50632311c85b8dbb103231ac8e350fd9a9214a46d28ba5216e0c9440c8f5f174e3d3487e8fb0a14f2eb45298bdf17522fac5da8f9b16ae07ec5578ab3214d3a8e5738d4f1aae0fe467e8d010bae35548138ce1226a3a8c5738dcb15c22b8c6a78e731a86409c6708d5707f233f468085d71aba33ac6aa825920ee243481d8cc70a0a40945268da91d393a8e68f8b071d4540f633c8b569b972b9c5708ae31a9e355c1fc8cfd1aaa403c68085d71aba33ac5228d49148630c42948c731b9620647a68ea31a3e2e0c8ca890d1b4a34648128be3083a2eac81e8dab12e22cba6e5cae71752355c1fc8cfd1a9e35546238d010bae372c5738d4f1aae0fe467e8d010bae35546238d5d19d6243412c90252076178485b4dcb9a3e2f7c6e54ea397522f7c7ce4abf96ae2edc5fa8abf1fb202045f683c30f8e0bdc5248ea298b702144958bf11c7d38b65f28f9ca36f2f948db8f9c9d333fdc6128d4f1a262cdc59c906119be0fcc55c8d5707f233f46a48529170606746d28d1917d22fc4302841d1c7e3a643e34ec39a9219742f68d7e9dab2d4461e8ed49707353c4978f62a17f33347404f6f95722fc43e38c171d333d4c0404d6b9e763ccc10a871b0c4e2cb286fc8cd16ad3f3e7928fce960f12f45ab4fa99572370a824cabf17ea2f7c6a48d25097a41228cacd4f033a3d8a527cbad082e293c6a48edf22fa4654771910715aa422c7d450218b1a35fa883c9ed0d922fac6188fa11f3e441c81051c1864a37048ca84e8988f34946a44bcd97d629f453d8ee5179a47046234a7f864a3d742748d491a4a2fac55d87c705ee2d5c5db8bf5153a29fc77250e785a2423a6acc57715722d5a7c3c12516ad2c766a78d550eb61f1468e4b1b975235e2848cbad04b642427c0cea91f0141c68388ff69d533fdc644907096af3fdc6a78b33166e337a6abcd4f18622e62809c83b1f253dae5738c7b18e62d546198c3b0c1622d426e86e51ec6360c6438add0a66213c7b590131aae03646148b571bde3aa40058703145a22847a18b1b163a3b3419c8afe9aaf2b9c7b18a8707f233f46a7888502ae30ec55e8c33226a33846468cd71a0212347378da718c623046b08fe71bc2308c6ab82cf1142409c09883391c6e16fc27588ef1e863e1c58d8b1d1ab1355e6ab8b251c4e439c80b4d57a1e61cd47135013a0263fda7b5c60b1ec62a1c1fc8cfd1a9e22146398f6b0c163d8c5aa8d83190e353c4428abd18e6378c372860b1ec613746398c63031a17fc6ab8acd16aa353c4428c8918e6365c69d8c871a9a3e043058ac120ea18145834d5787f23d8c6a78d4d1fee2b9c8aa8cdf1ec244e4572916b1a8e39bc70a88a11d5140ee8aa8ae521312d5e1678ea99c4e13ac6b491869ed7) (ReplayFast.packedGroup 6 0x33f468085d71a9e2cdc6a4852921f232f48a88b79198e31ec7618d7f1aa614b46d290df07e626a45938bdd1ede302466f511595ce323c57e91c718ae353c6ab83f91a92355461887c321de32e48e487e30652394451a81dd1fa2328460991151bdd43be8e38d49184e2ffc8778fd10a361c0c6bf85111bdd3eb656a8faca227444c6ac4b13962610f253bd1c7184a29dc6a44da9a38e353c6aa8cb3190a338461290271b1a36a412c8a69170e350c005904f23ea43dc02c8f4d234e37841378d94a09f2b9c486916e970f2b9c6a78d55196633848e38c851b1a29a48138da90c0230946a48529170e317c827916f17062eac87b8da500b22fa420e8ea2a09f2b9c64291c71a9e32cc670902704b236a46aa916b18ae355c1fc8cfd18622e1c7a3916f23923da2751cf4d1b55471e5738d49238e335c7518d25209d3a8e57391c71a9e35546a891551d462eac3ab916e9d472b9c6a791c71a8e35546a8915519ae3a8c5828259190a2f7c8bd8ba917d62ed46238f991bea053427488191fb646ec5e84d319fa63b3281ed03d1af1471e5738ff71d46355c1fc8cfd1a02353c59b8e6f1ece36a46d391c715ce355c1fc8cfd1cde2c146a78d491aaa290c294908b1a6234847b98ac505a2423c0a683251dee3be47ae8d7d220235840918ebf159a2aec6bf91951f922b9c5d48d5707f233f468085d71aba0a1481c85051a153f263e390df1b4a3d8c2c68fc89d7f352484582d1211e0c947ae8f21029a22e46188d750c920fcc75f8c771efa31cc3e38ab916ad3df60918d4f1f923d8a8e3cf61238e3fdc6a78b371ec23df46c78ff71a9e2cdc7b08f7d18e629cc6a485291b4a2e945f18d911672337c55c8fa91a262f342948d491b4a2fc45d2832509d246848068e311dbe22047d74bcd9f3222e45e64d919a9e3d8a8e3cd1916663fdc5398a451a9e2cdc6a48a43186214a466f8707238e36945d28a9d17c62fc455c8d911fbe3e6445c8e90a38f3fdc6a78b3719be1f0c57e87071a923e1c6928ab9238e0fcc7d487c7178e467a8e3cae70e0e3e1c6a78d491a4a364455c8a73148a35546ab83f919fa34042eb8d5d19d63dd45218c310a52344c6a98c8305b62fd47ef8fe50e663a440408cc1238e38846ac8f7318c6381c12c90fb1cb5364655c8c31029a0c947ae8e310f8e2fd41f98d74a38f323c710908f1972122c3ab91549b1f182c7b14f7d8f862bf45828d4f1aaa3df47b98d8d191e363c1928dc102de32e487b85dd22a9363e710816f19713df657388f31efa353c6a48d251aae0fe467e8d010bae14a46708d8f15ce35246928d5707f233f468085d71aba22e45e68b070a0a342a6c7cd8f18ea0fcc3958d531ac23d8c139812311ae27ec72c82771c023cc42df898b16ce16347308cc71b4a31ac5eb90df2341363e5738d491a4a355c1fc8cfd1a02175c6ae85051a162f7c5838d8e9efb3fdc6a78b371a9214a454f8abb1572320c7be8cde9b1f3e646c787c6a32b2b9c5d48d5707f233f468085d71aba31cc8ca87c71a160a145ef8dc89efb19046208f7d0e353f265738ff71a9e355c1fc8cfd1a02175c6ae8b371a9214a459c89fb0a9e337c7408ab9199a1f1c58390df1a1640a46d24d219a62323c6908507149a29cc7e491c70dae42028e3c507149a29cc7e48d49211629145218c311dce13a47cf89290dae2992690c5dd22a944ee55d90df22763ada698cae714e63f246a78d492116355c1fc8cfd160a29146aa8a43186234646988d4921160b448478f87064a3d746a4908b208134c65628ee709d2314c7898a4d108634c2899ca4d0256210c5bb50418a4e35627d5cc311f5641046ba51a190323d4c5f18e3f17e22d5a703cae71aae0fe467e8d010bae357468591071af13c4e6478cb90eae45528b4cd5707f235242948c6d082a25bc6418e1517ee0e2c5d891689f9335248458a45148630c43998fc91e26439a6d4cb051b52355c1fc8cfd1c0e34646a78d5522d646848aa8b05196633846c68a4d15ae33026d4cc851aae0fe467e8f67234224345738d4f1aaa45ac8aa8a4d196633846c68d5707f230c465f8da9239146867fb8d5707f233f47038d191a9e35545828cb319c236347b38afd1cde2cdc8d091331aae0fe467e8e071a32353c6aa8b05196633846c68757197e03d46908259190944ce7b083290eae466c65f8a352346385412c87d3191a2f9489991289c0f381c6a78d5522d6471c5738d4f160a355c1fc8cfd1ece30c46aa8cb319c236346c88c4902de386a8e3c5dd22a9381e2828c84a343353c6aa8bab0eae32fa788ca4d0e6627b47fc8f111dc22f048d04ea395ce353c6aa8d5707f233f46808ea31c0e3a8c8e38505214d381e66b91351b4e381c8e08e7d14ea353c6aa8ce11a3a294c5998ff71a9e2cdc66f8707121a323481e8ab91b7939f60b78d18a3833fdc6a791c122aa29d46aa8ce11a3a2eb45298d5707f233f459b8cbf239e41e464685051a3239f47fb8aad1a523d6a73eccdf0e0e3b844f68f5aa383355c1fc8cfd1a9e35543ab8cbf23823fdc53a8d4f1aaa338468e8bad14a62cdc5998cdf0e0e3b840a98259191a40f471651c18bba34626f4d13d1e2e014a72bca751a9e355468e8bad14a6353c6aa8357239e395c6f48d6494ff353c6aa91cf1c893ea60858fa8a1c3438465c51ed96a619048f64a41969e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34643838b56a27b32fc5c68acb1a8e294c5d68d19108635944f68ee10e0e2d5a866cff715ce3d7c5168cff1c52002c6d98ca1219a353c59b8f2d1ec22e148e38da9030e10b453a8d5707f233f468085d71aba35246aa8c311a1632347b98d1d1966323c65c8d471cde2bb489e8ae715de2bb46a78cb31a8e39bc5d691c71aae0fe46a485291b8241045738d5707f233f468085d71a9e35242948be917b636946638e430fd63d8a820cb9318d602140808da51c2a3b0c61f90a91ec544f68aa8afb0bba466c73d8d1918c61b5463789771f0e3584395913d0cae3d7488e82e31b11370652986071b821b5c6b24f5fa38e36a40c38b789e2b2fa40428bab21be2e4c49686071e2e3c547af8ba7208237c471f8bf11f6143367fb8ae71a9e2cdc7968f61170a471c6d4818714ea355c1fc8cfd1a9235542948f671a8e32cc65f8c8519c234746ec8a5300fe43346a1800b1f2a31ec7618da50dae437c8898d64a19b355c1fc8cfd00fe2eac8e38d490a52330c7a38b831ed236944bb91cb21993cb65738b85238e36a40c3842d160a355c1fc8cfd1a9e35546ca800b0e0628b41c28f331a863cec79691d523de471c6d481871b2a3284477800b1e763ce46a18f331b6635a41c28703170a10b46ab83f919fa353c6a48e6f1ece41648ad860119863d1c57690f1098e35fc5a984890a223f146208c431ec630d45a48d6b164234528f7cd47196632fc64291ef19c218046618dd917062bb487884c71f7238ac6f08eef1a9e35545828dd9239e2eac6ab90bb1946395c69b4eef9cae3da28adcae71aae471c6d48187085a47546518a75160a353c1fc8cfd1a02175c6ae8d491aaa14a46858c8d1ee634746478cb914a62eb48aa91cf21763c2462583df198e2f6c8ad843d0c0e1dec7778dc11dc629fc8f08c6d0ef224a472f8b7f1d861e3c6d250bba38e352429484c7026235fc5968b530912144487990bb1b4a181c8b94b8595ce3fdc8e38da9030e10b453a8d4f1aae0fe467e8d010bae357459b8d491aaa24346b88b851a16323400583851ee634746598db3191e294c6a38f6721623d842638d531cde31bc1fc8cfd02de41648ea81311a3245546518d61049a4534175880102863202858cd4f1aaa3dcc6478a751a3a294c8588ff71aae0fe467e8f671cde471c5c2800b1b660e146b88c6f030e10b46a78b371a9244ec6a98add0a663d840b7905923aa04c468c915519463584126914d05d6200464050b19aae0fe467e8e6f238e2e145168b9d1ae231bc27e816f1a3242c453a8d4f1aaa34745298f73191e471c6b88c6f06be1d5c8f5884322a942c66518309216247ac635857d1bee38928f5cd4f1aaa3dcc647875722aa2c746b291eb1b1132068d98c80a2773fdc6a78b371a9214a45aa84c719060f0c7b04da995ce3fdc8e38d4f1aae0fe467e8d010bae357459b8d491aaa30c42948da91a8e39bc7b3913b1fee2b9c6ab83f919fa36a46a38f671cde471c5228d4f1aaa34042eb8d5d19d63dd459b8d490a5230943008c551a86317c12c890d1e8e31cc5c18d191b4a382457391c718ae353c6ab83f919fa34042eb8d5d19d63554618865b22662eac8e48be9191e42645628a731b5610f4496877b1e9a3c5476f87dd1f56280c4958d749f5703d45f48df11c7e2fbc7d5513395ce196c5228d4f1aaa355c1fc8cfd1a02175c6ae8ceb1eea32e45658ac5108644cc02c8f4f229234e2704cf611c123fdc5738d4f166e3d848e38c571aae0fe467e8d010bae35746758d5518622eac8e4841d17d2323c84c8ac514e629dc6d58703125a1dec8d18f151dba3b7c70a838b17e637c47d68d6c9c13409465c8acb14ee2b145268703234638548be89ed198131565738ff71aae0fe467e91c715c62b846a78d551a02175c6ae8ceb1eea2cdc6a48529001639cc5398259121a29dc7b08c551fee2b9c6a78b3700162b845718e7314ee3d846ab83f919fa36a46a38f67238e243457e825914e630946038c57165234042eb8d5d19d635246aa8c3123923fac7048f47195a28b45948c0715fa30945858b791b4614b47434e099a323e1c70489771756471c6a4852918f63b0c6d2904117d23a8c0404e09a0c63e546bf852d1c123a647b14c55a0023b4c8aa8a4d0f8a315463d8ec31b4a1b5c86f91132101315600590c5238d44ee68f8d0b191a2bf47b98d8d191e44547b0913b15ce355c1fc8cfd1ece2bf473791c718ae34042eb8d4f1a9235546188529189a2eac8e480f50fc631546ab83f919fa3d9c57e8e6f1a92002c3818db32346466c70a85dd18c61b540808d191ac23e1c1c5872b1bd234e262ad0f918aa331c6098bd3185215543f08da5010a349c21e877b1e9a3bc46878edd0fba358436a8e51146a468c7e88e1518da10545f98d6f1906297c5018b7098ab2b9c07a8bab238e355c1fc8cfd1a02175c6a485291bde2de46d18c7b1d8631546648d531b4a2f6c2aa864907e626a40428b131a4d44ee65c8c2717fe45443818a2d234640dc7e88b9d1c2a320c636919717ee44ec3488d1922d211dc4ae911d1576331289dcae71aae0fe467e8f6722a2471c6138a2d173a465c6358afd17fe1c0c7e88c6d0a52352481b8c831afe39bc8d18e151e5634042eb8da5140644ec5ee8cc706b61ab4715816f0136333a89dcbf7227545465738ff717fe471c6138d5707f2) (ReplayFast.packedGroup 6 0x3284477800b1e763ccc7378d990ae640fc72f4b339c2a07645998cdea1ab131c0988d7f165a435279ccff7238e353c59b911d1ec2445c0c38f9300163cec79c8f331ad21c0c6cc8d491ae205bc87151159fee2b9c6cc8c11238e353c59b911d1ec2445c6d48d491aaa351c6a88cb322aa338488a8b05030e2c9c8b08f9320f2002c3818d69197e3ccc79c8f3b21c635c288acff715ce353c6aa8d47196633847b98b37223a3d8488a900ea1c7131c0988d7f165a12245a98cdd21c63f545a38c349b333fdc5738c11238e353c59b911d1ec2445c6d48d5707f233f46aa8f671a8e3544659915519c229346cc8b071b5136666da900f232236346cc8da9148a290c6188ec51c59366665f8c27197a28b45ce9197101a3da456b8cc09b6b3fdc5738c111a9e35546ab83f919fa3d9c6a89155149a351c6598ce11b5236d459b911d1ec2471c5828b2722c23da483c8ad7197e45346cc8d70a2fb061c7c94f1f960e36a2593cae71a9e351c6598ce1182235546a891551b522c148b0907902de32fa608cda9160e3fdc5738d4f1aae0fe467e8c111ece351c6598ce11b6a2cdc88e8f61238e1f8c88b8da91a923554593900f22c2061c5298f93070a35a478f8b2522fa034c78f517d8eae17745768cbf1ed23c2471684c702a635fc8be90e31c293c7e5738ff71aae30446da8d4f166e44747b091c71aaa0fe467e8f67164e403c0c387e3222e3e4c1c291d51946002c6d98d471b52466c3ab85dd18c608dc65f8f691ac238b41de824d1e3e0fd46584b279fee2b9c6a78d5707f233f46088f671b6a2cdc88e8f611b522be4593919b0eae1774631823722de3da46b08e2d0e56374c04090d116ad2c9e7fb8af91a9e2cdc88e8f61238e445c6a48a3503ba32846f78f931826146c7e882cf1afd30467fb8d4f166e44747b091c70fc6445c5718ae11a922bec1948e510e1607746508def1f263044609851b030e14b46bf8b271e0d44766d48d4f1aaa44746e98dc1160e36a255fccb319c2347288ecda9160e36a46a78d551b82020461888f102a6447455f8d7507e61f1c55c8b569b8338b46e08f7319c22b9c6d48fe71aae0fe467e91c71a02175c6a485291992331c5768f2d221a3e726e0cdc118923c4a6e0cae71b52471c6a78d490a52370486084fd22b62f9c5ec8da521322b9c8e385291a9236a48ad8be71b4a2f646e090c109fa061c6138d5707f233f468085d7216233847968cc6a133351c6f0835b1c561fac7b1515b9fee37046a78d5522b642648a88d130a66323c7b98b37220e374c04083f30f8e2ae45998cdea20f36a46288f9d02de441a8a8cb071b51456e8608a75160a36a48aa8a4d1ff2456c8b08a9520b2338284cc5291a92320c6d48b071f3a054c6e98abea1832b9c6e08da91a9e355c1fc8cfd1a02175c6ae8ceb1a92355429490c1191e354484c8f731ece33848a88703206e35fc6418b071d2a3e746d48b0702a6374c55f50c19b8236a45228a431862455452690c119c23e247fb8a4d1b52353c59b8ff9178a3c427c4cf89208e2b9c8e38da91aae0fe467e8d010bae35242948be717b236946648cc70d5a3cb2823d15b1dce2a548238f9b069a452a860cff7149a36a46a78d55166e363458e90c11ff22f147884e9595ce36a48e38d5707f233f468085d71a9214a45f38bd91b4a331c1ad86ad022a38aa8adca4d0eb61b5c6b24f1196663c4466f4dc195ce36a48e38c571aae0fe467e8d4f1aaa30c46e08ae71a9e35546ab83f919fa34042eb8d5d19d63dd4582915b15ce29d45828da9148a353c6ab83f919fa34042eb8d5d19d635545218c311d2a2b9c5d591c7030e29d46d48d5707f233f46a4852914a641e403f91571e963d9c74f8c6d0182320c5a990b51fee36a45d58d4f166e02148db8b3321d542d66d28c291d8643cc85a4e95a06a3a548aa890f1e95456e5c68cb91da6294c7b9915519c21d6c82c8dd300b21b5c6b24dc19c363d9c6a38d5122de32cc8aa8be519c229347fc8f891b19416657391c7030e36a46ab83f919fa34042eb8d490a5237d466383df1e5a36948258b569e5b0d6c8e38c1d1a9e3b0c7ca8a2d1c52390c3f58f629b532b9c7fb91c71a9e355c1fc8cfd1a02175c6ae8b371a9235542948da9160a29d47968bd3184e30946148d0b1b4a3dcc68e8c8f19722eb482c9155239e370457390591aae0fe467e91c71e5a30946468cb31a8e3d9c7378c271b52061c88b8f9300161c0c1c28ca11e663cec477915a9b833d840428dc11725445e88b8d48a0b32b9c7fb8d5707f233f46a791c71e5a30946468cb31a8e3d9c6d48187085a2cdc6a4905915ce14a46a78d49238e3cb46148da51aae0fe467e8c251b5229d46aa8d010bae35746858d1d14a6309c7b98cb900fe428c78a50599ec241640ee8ca122313cb65738ff71b522c146a78d5707f233f468085d71aba33ac59b8d551e5a3d847af8b8500fe243c8b0903521392e165738ff71ebe353c59b8f2d1ec22e146d48b051aaa355c1fc8cfd1a02175c6ae8ceb1eea2e3465c8ed30eb63dcc84ed09d22a93d7e7fb8ae71ebe002c6a18d4f166e3cb47b08b851b522c148e38a451aaa355c1fc8cfd1a02175c6ae8ceb1eea352429490cd04b2330c7a38b831b4a44f45738a75148a355c1fc8cfd148630c45d5808517d22e4c21e86071dfe294c6e08ba722ae)) (q (ReplayFast.packedGroup 6 0x2da44b98b571e9f2b047a74e0798ba353c6ab83f919fa34046aa8cb9197e3dcc7038da69a0b310c4508fd499e3355c1fc8cfd1a02175c6a78d55184e30748704d939a2614a46a48dc31b4a471c55e83f30c0a1f1c4b98d9316ad3d3e5f88a51837a3f62885d1c71a9e35547378d371aa229142ac910b04b245526c9cbf1074a3f626d4d1c7157a344c1f985291a92370c6d286050f8e25cc5ab8bf1074a3f626e1cd4f1a26471c55e8dc31b520fcc6ab83f919fa340459b8d551b26294463d8ec304c61f1c66b91351b4e3d840408c8d197e17fc7a78cf10a0a3462528cda91a26471c55e8dc319be364c5288da91a9e344c8e38abd1b86337c6c98c3b166e363c6828c5922ae0fcc8e38abd1a9e2cdc6aa8a43186231ac26c8b111ec239bc2ff911b226e351c32b8cbf148a292c6d58eff1725455e6bb8713074a40b45a78f7e9a0b14146a78d131aae0fe467e8d010bae35746aa8d0b1ee632e41f98d0494a33c5c7474cf18ab225dc69c4f1798762e0c78b8d7718d633c468991c7157a355c1fc8cfd1a321dc42ac8de301023d3c69c4cf199ae330c6a1800b21893c5e3898d43170640a2747d1c7157a353c6ab83f919fa34042eb8d5d1aaa342c6468f731966295465c8d47175634643b885591bc63c5c7474cdf9aae0fe467e8c29185a44d46464eff80fe3bfa588d1c7157a355c1fc8d4f166e31ac26c85af0d7a3d8470a8ca30a6617fc88d84d501de3d745884d059a9e35546ab83f919fa34042eb8d5d1756342c7b98c8f238e295455e8f230bc612340c685dd22a9363e6a78d8e9b27353c6898da91b263fdc6828b831b1e4192682cda91b263fdc6178d4f1a26471c55e8dc31aae0fe467e8d551a0a30bc61d8d4f1a26471c55e8dc31aae0fe467e86911aee1c4c0038d431ad23d8c8308c8d197a44d2682cd05238e2af46a78d131aae0fe467e8b37196644d46a38e6f1a321dc46f18f5d05c6337c6358313009e04f47b08ca31c2a14cc0778cf09a0b33846468f73191e29146228cd71a321dc46f186570bc6442c4189154a0cb353c6ab83f919fa34042eb8d5d1a1632346598d471aaa3dcc6478a45238e2af468c87711bc6195c2f1910b0eae4552885cf1d238e29545218c3122b23d6c77f8a791e45311665e800b1a86330a66fcc2f187635dc0038d691979370e0858dc29fef3fdc5738c59185e30ec8e38d5707f233f46a78b37074a156466f8b4f188a442c5c186e5191a346483251c995ce4722807cae7201d291e5238ff6a26b2b9c89a4e1b95ce386a66acae719a935465738d509b0f361c7fb4e0f95ce383a7b0cf611fed34065738d009cff2b9c73f4d9b95ce366a767cae71d9d3d0e5738f42967f2b9c59f502d99be3fda708cae71c21351e5738d4699af2b9c66b4c45a38e355c1fc8691027a37ea6c9cae71fee30ec6d48d4f1a260fcc8e38abd1aae0fe467e8b3718f63b0c1318b6116be1f1c7b0865712e602042f18ed91e4231f466b91351cde33846468b831b263fdc8e38a55170630ec6ab83f91a9e2cdc7298e15027a311466f83a51fca2f3c7914d939b2631641d28559205a337c68c8c011a09364e8e38ef70bfe313455e91c714aa353c6aa8f731e3a17946c98a511e2531166008c4500e223247174da995ce344c1f991c7157a355c1fc8cfd1b52455c0408dd31f39455e246818d0ee21d5c8ab816f1a3136a68e38abd1a260fcc6d4848d0ee2063452a8f9d02a644745d58ee1074a2d5a88ecae71a9e35546ab83f919fa34042eb8d5d19d63dd465f8ed31a8e45542ee8d189b5302046e98f9ca38f3fdc5738d4f166e35246ab8529238e36a488e8f61222e3664608842d030e36d47c988f3061a1c0c5168385194238a479591d511de2c1c8c88ad71a262d4c87783f321e630546208c431b4a3d8c66f8e6317ce18147b789fb22da31dc4d4868b1632390c6f08ca31cde351a56bcda918222c1c53a8d490a52320c5f68abb15ae02045fe8dd303f63eda56bcff71a9e366459b911d1ec230442948d4919062aec6bf84c71b522c1c8e39117030e3e4c6b48c631ab212343708c751b4a3a242c68f62a1df2d4c7ea51919fee471c6a78b37223a3d846089117030e3e4c5168b9d0e0636646da830d1a92309c6b884fd098e22ec6bf8e2516a630647ea4c1195ce36646318c111a9e36a46aa8d5707f233f48c88ff715ce366460891c71a9e2cdc88e8f61222e36a462b8ae315c2355c1fc8d5518620c3470d8cbd0e063b2457e90eea3233d9c6a38d51232232cc8aa8ce1149a34745418ad71ff23da45f2816f22dd36667fb8ae71822471c6a78b37223a3d8488b8da918ae2b8c5708d5707f235546188d99222a3fdc6cc91c71a9e2cdc88e8f61222e36a421681871f260e1465088ef1e3e3ce45d58be51c5a3d643038c4b1fee36a479c91c71a9e2cdc88e8f61222e061c7c9800b1e3e38b40a98bab14ea2a545298ee118b23cec7998d9921aa3522625cf0922da312c6358e40a22b386c65e87031d922bf43e190ee9e732b9c7fb8d4f166e35546ab83f919fa34042eb8d5d19d63dd479c8b05171a294c5d6911519723dcc670905902a63b847378b331fee2b9c6088d4f1aaa355c1fc8cfd1a02175c6ae8ceb1eea3ce47698b05171a294c5d6911522aa32e47b98ce120b2054c7708c591ba601648e38b37223a3d8488b81871f26) (ReplayFast.packedGroup 6 0x2d9c71c4ba59a92471c6188ba51a4a422c6ef83251e423d7455e85ff223615dc7768b57156247c26efcd491a4a422c5d28a45148630c48738ddf1dcd34966a78b371ec235246928d58a1ff33d47378d5707f233f427e816f1c4a346460090fe95d334142ae4e679db63b746ab83f91a92471c2948c3f18763854641800f17623a3252fcedb1dba35b42978a5f1ccd35665d28d49238e290c6188529157a35642f18f5d1e422ba474d8d590bc63c848e38abd174a2fac6a78d5707f233f468085d71aba35545da8a5514ca32ec8478ba917be2c1c6f28f98a11f342c8478f731c42323c65c875722a9423e6ac85e31e4229148478a43174a30c47738bad176a2fac74d865717ae3f6c7748a43148a30c47738a7d175a471c52a8db5157a355c1fc8cfd1a02175c6ae8d490a522f1c5ef8ee51a16320c8298ff71e453ba663e8ee91dda2fd45ab4ae99b4a2ba466988b91dda2fbc75a861d148a3b9a847cba5148630c48474e9b9ab2178c7908ba5148630c4522908f1ab2178c5328f21174a3a6c5718ae1170630b46da8a751c4237441899021000e33d48cb8b149ba3353c6aa8d5707f233f468085d71aba33ac7ba8ed304b2455274dcd4f1aaa355c1fc8cfd1a02175c6ae8ceb1eea29145218c311dce25c4565508fa11e3a6c7734e91891243ba532cba5176a471c55e8beb14aa32ec5228a4318620634532841709163b9a532cf211e3a29942cb8f9e9ab335648e38abd1a9e355c1fc8cfd1a02175c6ae8d551d220fcc3e380f7160e06345388d0b191a3dcc6598c8f1a8e45542ee8d189d23471c74883a516ad3a465d28c311dda35648e390a11d2214a46a78d4921be36946da8b0718e630c47768d53238e29545218ed71a462af476c8d5707f233f468085d71aba35545ab8f63156216347728c6d08b637442948d4921be36942c68db5160e31cc8e38abd1aae0fe463a81b10bca352c2828d371ac23854423884111ae029c3938f31046239826a5cdb51aae0fe467e8c851a8e39bc68c8d611c2a136447982fd11ae41cc6a590f49ba303dc0c68dd1185a41846a187131b3e36b461f84d9208537466858c851ee6351c6478d190bba4552824cd5707f235248e3852917aa30fc61d8e151906116c7724a719aae0fe467e8d4f1aaa141468c8d5104b24552531cd4f1aae0fe467e8d010bae35746aa8d0b191a3dcc6598c8f1a8e45542ee8d189d23471c55e8ba516ae2fd47ec4ba59752355c1fc8cfd1a9e2cdc6a491c70a5225cc5d28abd1a4a356474891c712e6352469290a1157a298c52284e9148630c487385ff223629c42bb8eaf16ae295438f869715661a3469185089d233d846da8e9118e6363c5c187c71a320fcc6a38b571a2632141d28c8317be37244ca90489d2313a46a78d491a4a2f5c4b98d59174a35546ab83f919fa34042eb8d5d19d63dd459b8e9114ea388445c90e7211e122c8708f991ec22f7c6e88d5707f233f46a78d55062640840038cf5232e403c68c8d4f1aae0fe467e8d010bae35544ea8d1e9ba332e47698f7322aa09646854e9189d2353c6a48d25238e355c1fc8cfd1a02175c6ae8ceb14c629146aa8a43186229c47488bb514aa37444b98d4f1ab2355c1fc8cfd14c6355468e8ce11966351c0b78d189ba340045f08dd11f3136d66a482db04c635fa810cd4f20423d8a5d2ca63148a13a48e38a4318622ba445c8a711d222ed452a8dd0a1c3355c1fc8cfd1a02175c6a78d55185e308c8704dd197d6471c618810b023637447574ae99a9214a46d28ba515d1298e6a48d2514c540861898d49166240846d64a6394e6298c4b984e917d6353c6ab83f919fa34042eb8d5d19d62cdc6a48d55238e14a45eb8ddf1ec23a6c4b8841714fa29e46da8c7d1a26354c6418e4d1b6a29e453e8a6317d635248e385291c0e36945f791051fc23c9c5db8b569c9b409c81d90251c9a355c1fc8cfd1a02175c6288b589c9b39345478ad917ea2d5a56cd1051fc23c9a703ca7914fa105c5308d5707f233f468085d71c0e33846598cc71a8e2b646118b831cde045416d91c71586355c1fc8cfd1b32367c6d68bd5187e13646628e151a32070c4ae8c109c0f353c6aa8f7320a6323c3ab915495b3105c4b88a6118ae353c6aa8d5707f233f468085d71aba33ac7ba8ad919c2342c6598d471c0e355c1fc8cfd207a05bc68c4e079c0e3b4c68c85dd22a92b666a78d551ee6414c647875722a936d653c8a7d082e25c45398a611a9e35246aa91c70a522f1c5e98be317be36946da85291a9e35245f18da517be2f4c20b897114c2355c1fc8cfd1a02175c6ae8ceb1aaa471c6898c3b04c62af48508d5907e61f1c07b8c7318c62b6477f8ce11966351c7378d191ac22c440988d77223a38da6dacd7f19062b0c66281c312ba36d47b99053191e1d5c8aa4db585b6353c6ab83f919fa34042eb8d5d19d635546708d0b1966331c5c18d47022a36d46cc903b106240926dace6f1aae0fe467e91c71b3e36b461f84d91c2a304468c4d9993de001c78781911b3130461c58e8c9b330f7c721511d9e9223ba77fcd4f1aaa3dcc8298c8f0eae4552525ccf5000d32966858ca49d3735248e385291f423e7c74d810b1a26320a6efd1c7186226b412d8dde9ab335248e387711f0e34946ac512da38e44b45ab5137985a41828abcc2920c52a7654e91c7157a))) (q (q (ReplayFast.packedGroup 6 0x3bb48e38a55074a36f269bcba51aae0fe467e8dad1b1e422c69b8d191c5a3f9c70a8cd719e230fc8544f259b5a3ade2c68f629d732fb46ef8973238e2af42bb87c716ae2edc5fa8bb91d723adc7f286ff05ee3c925dccbb7157a15dc5dc83b510de3f3a776cd471dd9377e6a78b371a9214a46ef8f611aa6399c88b8f5118e62c1c7c390df1b4a30a47ec91171fed3f666bf8fd90a52352486f8da51852445c8e38abd1cde412467d80071ad2418a7eccd471dd93d466a78b371bbe3d847338d490a523d446d28fd9190630c47738e53238d3b9e6ab83f9208630ec61491171a9e3b9c8548f629ddb32146618d4300164312810cedd204130c66188d4f1fb23bb42948d4919063d446d28b371bbe3d84733911718ba3c5c8968e8e9fb33f645fa8b569fb3471c55e8b57074a3f627a8cd53238e2af46188f511a9e2cdc6ef8f611cce445c6a991c7157a355c1fc8d490a52374c6a78b371bbe3d847338d5707f233f468085d71aba35246aa8c310a52364c8e38bef157a2d5c1d28fd89b27320c7768d93153a2f1c5f48be717ba47a46369117238e2af46ab83f91a9e2cdc8628703221632ec7ea8d051882385481682c71fb147a66858c8d1ee632cc6638cb91a8e1ab468c880d23d1374e6e98c831b262f1c5e28ee5218a1c0c8858cbb1a0a38540078a5e9dcb353c6ab83f919fa34042eb8d5d1aaa30c45e38be917ce2f747728d0b191a3bb47b98cb3198e2a7465c8d470d5a346440691e89ea315dc5b48b571dda2fd47ec886f1ba72fbc7724cbb9a9e2cdc8e38b4f205a0e947ec510b8bc6195c282910a9e9f35a47404e679aa6377c8e38abd174a355c1fc8cfd1a9214a489a8bb514aa399c6d290df1e9e32ec5d28cd71aae0fe467e8f4f0a0a346265dcc8d17ce364c6418bed17de32ec772845b177202046e98f511ea638b460b8e3f0ce239225dccabd05ee1f1a7a7c5291a92399c6d290df238e3d3c5ab4e67974a335c7378d5707f233f46a79135166e377c7b08d491b6a399c5dc8ba519ae355c1fc8cfd188a2b7c0038cf51b86353c59b8ddf1ec236d48e38ba514aa355c1fc8cfd226a338466b8d011b4e35546c98f5d1a3213645288be521fe32fa5dccd7f1772353c5d28d5707f233f489a8ce119ae34046d38b371bbe3d846aa8713000e345c76d9065174a1c4c6a18d5707f233f489a912d19be32345c18cc2a0cb346426c8d8f14a241948e38a551aa62af47168bab1ba63b840408c590aee318c6dd5065997e30bc67a91c714aa43fa5dccbb91a9e2cdc6ef8f611b6a13646c78dad0b1a3d8a5dccd19225a337c6468b831b3e16347b14edb99ae355c1fc8cfd188b2c1c7c38c44a1ff43fc8cb902695bf370c6a78ba519ae39bc7338b371bbe3d846da8d5707f233f467d8f5d1a3213646c78d7699f736d46ab83f919fa31cc7c38cfb1aed370e5d28bd319be2c1c6e14d539a9e2cdc6ef8f61174a355c1fc8cfd1a9214a463d8d5315be18146d28edb18e62c1c7c38ff7226a335c64685051a313b6e2948d491aa618146d28adf18f6471c6c98bc51db6317478b8bb91d1d3b6e6a98adf1b2614a46a78d490c0a369463d8b371bbe3d845d28d5707f233f476d90211dba311466b4ff7974a337c61d8d5707f2471c76e8d771ca6410a747cadf1d1e3fdc8324f1798ba364c5e98ba51e2d3d7662e8d93178a2f4c5d28d5707f233f48e3913517723c5c6464c4594a23462810d08b15be364c5e98c3b174a40846bb84d91e2e3a3a76ec0071ad2461a76dcbd318f6355c1fc8cfd1a9e35545f291791a32351c66b8cbf1dce2cc47b15179987631ec6ab83f919fa34046a78d55238e3dac26c8d771dce369c0b78cbe9dcf001c6b48dee9aa731ec6a78b371bbe3d845d28d49238e30c42948d531dda2b543708da51dce2d5c8bc8d4f1ec616345ab8edb1dba355c1fc8cfd18e62c1c5598c451a3213647ae8dac988b337c6a78d5707f235546a38cd7190a31146618cbf1a862eac3899011208636b28bcc3a522f13d760038a511e4335a48ab4a519aae0fe467e91350a0a3232845cd5707f233f4845504389b21c9c8214ee798623bb48e38f8716ae06f48bc4ddf9862377c29983c31dd9377e8e38abd1a9214a46ef868d19063b9c7c38d93178e29445ab4ee7a38e17fc6ef8c310d1a3bb45218a45135a3b9c1f98abd2236195c79086491eba261c75d8c7705c63bf42948d491906135476c8ed7174a355c1fc8cfd1e3a03d46c4808513fe36946d48a43148a30c48e389ad1dce03d42ff868d1dda2af488d86571e422f0c5e086a919761fcc8974da99b522c1c66f8b571e262acc2aa8e691a1e38546518d230bca40cc761913519ae32342828d189cd339bc69b8d470a0a3212789cc7710b93c768e385ff148629146188ddf135a3b9c55e868d1dda446c2f18f1d1e423c4c5228a43186239a48404f139aae0fe467e8f1323e23462789d1c70bfe30c46a7868d1dda290c52289ad1dce2af488d8f210bc63c746aa8d47196633847b98b1d1e25356607a89771b1147c66a78d551aae0fe467e8d010bae35746758f750bba45540b78ed2963b2c748404f2194aa471a6efd1c714aa471c55e8ddf16ae14a46a48c831e42364c5e383a51fb13c868e385ff157a2d5c76c8ab31a56106a6efd1c7157a3b945fa8b56a117363c5c18d19191a351c6594d259aee) (ReplayFast.packedGroup 6 0x764705904322a62d5a746cc2d06261c9c6358cc51d1a351c12c8ef0980f30b46038d9f0b1a1fac7688c331a613e4638983211f223b4461d8d9e9f231fac5a6823b1f2217ac5918fc71da13a368e3872712821c4c7378d191ece3f0c55c81251a063f2c70a8bd507f2367c2c6908c9bb71c9c6359071166e0e946628ddb1d6e471c57283a50626250463591531a8e2e6465f83f9215a37bc8218cd717f22c1c5d78abe998b346c5d88cc49de32b948e3916b197e474c8aa4ddba38e363c7378d191a06376c70a8b5797320fe2662ceb719fa346c1fc8bf91b2e2a8c6b64e37872a471a845c885238d3c864ac91c69d6f0adc8e3509b8f5a471a6c7c473238d3bb606f91c69f9b271c8e34db582ae471a6aac23d238d35fe39c91c69d732b947b98c8f2336455265ecd6919793c0e20a8afd1bde434c7818702a1a72d4c57e841521a53ace61485ed1bdd2fde8d187029b372b948e38739237e474c8004a43984a290c5728d9b184a1c546a1800b231229c47684d9ba052281c4978d9a94870e4c814892f070a3d8c84a8dee94e3350c00585ed1bdd462632e9062a3272a8439c8d651c8a3a5c3f98ea10dae464a67dcae50aea194c68e5185976229348c24edb86b638aa895cabd22553e1e442873906ae45127decafd1f79437e6a18c7b0e26367a810cb052186473e5728bb5238e1ce48b08f731542294c6479155239e3a843f98e4494a32b945a78f429c5b34042eb90c2a2f3002c6f75009966e3d82669d1c7138e360c67c8cd3190d2c0668085d69a932d546454ac995923522846d08d1a9135ce6b98f8b08e62c026b9c6991ae614a48048d3aa12f425c6a450a3a14635226adcd5b1a913fc67f88d489fe73fcc6a450af80fe42ba7e1cc3b16a612247e14e3b983a38ea657cbe31f41404e80984c7195d3b768ab8c29145a33fc6924fcfa38e1ce45728f731b1a323c7e78cb89ed7341c6514fbb92de3eea542cfa1150a3e627e7d0f722a932666bb8c991c5d43be32790ee9bc7163416d8daca2ff1ab4137917f21f12c1e8e389c71c41370e8e381571f35430e67091c702ae35748614ba5a38e055c5f38f9a9a9f471c4e38be112e23a5c56a8fa098732eac060807f14a63a5a579cc23022a367a57acaf515e63b2a739cae115c639ca64bc7c315fa325a5caca871ec5355e7c08d57110a35245ca8ab91732360c67c8c87119a2da25cacbb11729310662084891fa93dde5a781ff1f8a3ddc2448c389b4b383c6d34f719a16383c7b84d138a4e14cc4524c838c162a1c7b14ddf9aba471c0ab8ce11a163f9c6635177a38e271c8bb4e1da38e369c89a8e1d1c1d324e61290631926418261cc8a11871471e6a491c70a522af46ef89731906344c6d28d4f1906344c1f98ddf12e6054c8e38abd174a355c1fc8cfd166e30ec6e18b071bc61f1c2ff877118f63d847e78d191ed613646bb8edd1c5a45e276ecba51dba29427e7cd4f166e471c6418d13157a377c4b98b071bc617fc7b083f30f8e31ec3b8818d02a62e9466b8fcf1c5a40826d2cda521be2da2583cc831b8630ec6a78d13174a2cdc6398b071f0e31ec2998f611db633ec6a38cd7190a330c6a1800b21893e1e7c38b071906370c61d8d4f1a260fcc6ef8973238e2af459b80f7231206347b08edb19f6351c5388c849db72e9476e8eda9907471c55e8d4f166e35242948c831486116c5fb8eb30dc2437c75c4eb39b4a3acc6a78d491afe377c0a98ba51aaa36d47e68eed1f9a36d46a48d7f1bbe25cc8e38abd174a355c1fc8cfd1cde346426c8d8f2136318c4fb8d610e56123475b80071e423b6a84dcd5707f233f47e68d191b1e13647378db51a9235fc6ef8973238e2af45d2909b1aae0fe467e8fcd1a32363c26c8db51a9e35246bf908b1a9235fc46b84d91b6a3d244778e36a11736b42c68f62a1373584460872b091a3adc0038edb1ad2455a776cd4719ae30a46f78a2d173a3bb45838e2d1fce32fc6f08313123a426c8cb900e9ddb30a46da908b1dd93ace7b083c31d723acc6628b571de225745598bb11d193ade6da8d4f1d6e36b27e6c5291a92320c5218bf7238e116c55e8f8712a22d5c7e68e311de218e45d89010948714a46a78d49190635fc6ef8973238e2af459b8a431dee31ec1e18ad115aa1b847b08da51a6e31ec6ab83f91a9e31cc7c390431e4a2e945838cdf000e3b6c6b490629a6f34dc3b8848d0e562d5c0de8fe513b6137c6918a550a1134de6ef8973238e2af45d28d37091a063453191c71bbe25cc55e8d37091a23040c68c631aae0fe4821815319fa38b47f390e11f9e39bc68c8e151ac2363c61f88d71aee3d244778e3694c7422c66f8a6319e2355c1fc8cfd0a0a3462678ceed19ad3bde2948d4919063ae48e38ddf12e642842948d4f1a92320c6bf8abd174a2cdc5218ef7160e14a46a490df1b4a337c76d85291a92437c6d28db5160e31cc6ab83f91dda39bc70a8c3f19f6001c6b490629def3d842ff868d16ae2fd45598eb3198a3bdc1f58d2314aa14227e7cd4f1aaa351c6a88cbf0eae455269bcd5707f2410c6ef8153238e2af45d28d4f18ea1cac5ab8f630b1a34dc38980071e923cec7008d6911de3f3c5d28d5707f233f46c7908b1a3238b47f38d4719ae33c46f0891d1f1d3f3e7e78cfd1cde346470a8d6111ae27dc4658c6120e62bda7e7ccd71852)) (q (ReplayFast.packedGroup 6 0x35b276ac6e51da9351e6d38c84a35f46bc8e34e6f9cde335e66b8d47171e351c66b9153197e351c8a98d51121a321265fcae522ee32fc5839053196633826a8cdb512723e6a54bca97166d454e6a38cd722a635447e68db5014622e46598ce1157e3e84829890d207232126a8cfcd15ca335c6a38d51196633848f28fcd1a8e32cc6708cd71f2e3e645f5915314c22eb45299053121a32147f191c717d62b4c89f4fe3909e3f8a8f2cd1d1c421d5c65f4ab5a38e36d455a8ab123c93f8e6da91c7176a3aac7568fe31d4a3d5c6e48aab03f62ad47504f5795622aaa55fd1c702362ed45f58abf14a63a845d6810b15a63ab47f18ea5156a3d5a5c7cae517c22f7c65f890d1909457e7e6915e99af335c5728b8f1a8e354412c8c85224a29d46598ce11a3a36d46a391ad183a37d46f051ad95ca36d48e387e3145a38a41c28d4714a629cc5508757197e2f948d68cf7201e061c6fa8f9d227e370c6f08c4f050a028c1ef90711dd6390c7848d8318ee2db46378c870dfa3af25c7cdb515ca2e3c6ca8b291aa21f8c6a3900f15f209646428f7b00161c0c51683851ad23cdc79d8e011e7a38a43ab8af7197e13245778aed15e22f946fa8f9d1bc231cc60e826f1c8638646058c0f181a3f447a08b6d13162dac6f68ecf0bd631fc59180f3172d3d065728f3b15ee3c1479e8e011e1a2d94167807d1e8231fc5cb86dd1bda39fc2198c049ef736d412c8c8521f237d46f04b8f9b6a2b946a887e31a8e2e3c8078af904b2394464281dd194243e46fa8de0971f471c6da8ae50fc609640c38c85224a002c3818a2d1b663cdc7148757233632fc5908b2514b22bbc5768be51bea17ac8d68f9d1bc231646398c1d1c8638645a68c0f1efe3b3a892cdb5224936566da8d510fc6351c57d8d951b6a2b946a88afb1a8e2e3c6da8259190a44946da91c715ca0964642818714ea1b5419487e300161c0c51683851c523c143ab8aef15da37d465f8f091bc22f9460e8e431c323e745b68c0f18e63e34786843314a23b3c7bd8cb318b233848d68a531a392e3e8078259190a2e3c0058703145a35a47148757197e2bbc5768be51bea3e746f08c73183a09bc7218e19181e30347e8875d082a19547688f7f131639fa5c7cdb51a8e354412c8c8521f237d46f04d9584b2394464281dd1bea328487c8de0a24b43e46fa8de09aa3351c6a89125190935465728d7f1b6a471c6a891551b2a29346b28e450ef21fcc7cd8fb7144a4422892c90d22492afe57288b9157d36566a391251b2a36d46bf8ae5238e35448aa91251a8e2e3c66b8df51bc243e4005826f145a38a48c69013149a32cc6709009181e309c8bf8bb5151231cc5418db515ca44946a88d4722aa2e3c66b8c271bea37848bf8a4d19663384804835b0d5a38ac87c800b0e0609bc79b8a2d1c5246345759013151231cc0b78c0f1ad20e145d291c7149a2a246398a25148244fc7c09071148e2f245f683f9043a433c7458c8b19fa37ec86981f11ed12e96807918b1ae22db47868ba5144a29025d2d1c7149a44fc8388a47153e433c0198fc495072a0c5bb8d1d0ef21fcc5508bad174a3a847458a9f18b23dfc8168d8706263bda6cac90d1909404e8e38db5149a33dc7458bc514b529068e38ae522122f145488e8b0bd631645b58b4d1e1a29047674a899b6a3e745f39071148e0c4c67c50099afe2b946db875b1a392e3e5729155082e122c68e8cb319c144966a38cb319c23f3c57291c71afe3f346a38cbf1aa245546598ce119f63dcc7788c59175644946428601149a2c142168b8f15a23a5c8e78c6d153e2adc6b28e4518c624a48818cd7030e464c8048a891b0e461c35c8703202643cc768500999f23bdc8048d952059464e6aa91c723e62eac5268bb517d2470c5c982d92016464a6cacc251b2a002c38183851ad2350c62f8b4115da3c2426391dd1da144966da8d7f15ca35446a39155197e29348928cb319c233ec3bc8e4495a335fc529875b0dae3592677cae5185e30b46f59000a137426c67e8e0d07f2365c5528aa919dd3bde67c8b36a1db2b945338a6d1fd535ce8e38ac118f6423416d8d070bfe35cc5fa90eca02312f46854e31919a3e02619cd7f031a2a0a7ddcafd18063eea686d1c71a1a3d9a662ca57238d466661e86e523312a5e54b8d829eef2d145a38b4321e63ddc0368e54952f35246434dd5a116471c55c8bb71a02384467e8527193643441fc8bcb05ee365c7508dd5152d376e84582f7196633847fe8b9907f233f468c852721a1462e550918a99db2b946764e8da0e22cdc3898e8d1aaa2b948e39071166e31ac39383131bb633146a38cbf1756321467b8be5235a36ac5c98a7b157d3a366f18e8d185a410c7414b7b8fd62dea64dd1c715721c1c64d50439876098c6bb4e8d8e26378c74682631d053a3674687131bc6410c61983f919fa346457291c71a02175c3898e8318763f0c6bb8f67215a35747494c339b1e365c8468aa315523ff41318d0b1f8635742eb8e0f15822d5e52a83a50ec1410e8e387131bc63c647088d190bae33f41fc8d97211a3ff461d82631aee308c8614e8d9a8e321457287131bc63a346da8be514b53a367418b31197d33168e38e6f1c1633146808d190bae3c647468d03238d3a3670a83f91b2e35746858ffc9bb730b43939071166e002c6ed8e8d0e0e) (q (ReplayFast.packedGroup 6 0x34e27a7d08b01ed405684585769acb35fc6b2511fa1161f1a6c0d08b09192dde6bf8b7695cf2b94573883c998335fc6604cb59d6e34047088d1b196a2ec41c58f8b15aa3602656d0831f0135468e38d011bc613643938d509bbb422c7e691c717d62edc3e3819705ee3e647508bc714923f2a85fc58d217e41a2556d1c719ae422c7cb8f81172a423484189fb03662ab47c583c317ea326c85e8ddd18e6233483a858d195a471c88f8b951f2e42347c08aad1f160f0c6ee88cd20ea2fd480a880b18da42f40d989fb21060bf47a78505191a362c68d82c318e6233483a858d187e16bc7858f451cda07146098d249b173f345728d01226a175c8738d8b1a3932b67088d19195a3c2c0538e0d0e56338a656cae51f9a175c1c98385226e32146c58d1d21ce369c61491889bbb422c8e38f971f162fd45da8a9f0f8e3f2c17b8a4917412ab67e68f97211a2e540d989fb1f02420c54f8ffd155a37746f58d0b1b1632b48e3908b1ffa37746c58aad1a023e5c8468b95036627ec7c08b23153e392c64d81250a4e434483a8bc70aee065c395915f18f638346b3827319b532b670882fd195a31cc46690750b1a3d3c7a28d67051a1f5c8ae8c531b8a401480386cb194932b68458fcd05fa43b44fd8cad2116471c71b90ed158e3d3c6ad90a317e2408c2bb87c714921b5c17b915522120ce471f8085200932b66b387d718a615dc80286d70eae4552652c6ad1c853d3e0d9858d190630a47a7918899b7146c66d91569bbb471c8458aad1f2e42345ca8f81153e377465285051c22392c64d812521a241d45e38577032e24bc8af8c7b1926359a6eecaad1aba33ac8768ddd0a4e1b5c6568e109bbb357467590ed1bba35746758a4d121a406a6eec25922a9329629385051c212ab67fe85d71aba362c6758b4f0dae2934486901aa23f383c2eb911f155a362c7fe4aad9c1e175c88f8aad15ca35746478ca51ee52ab655686d722aa335c29385dd1c452ab666b908b1f2e3e2c1e18b911b2e3d9c54f8db90aee31d43958c731f0235347068aad1bba27ec7274d8b9aba329668590831f01447e66b911f0a4e1414711511f99ae422c3008f671c1e3e5c54f911f2116293470785d71aba33ac5da8f97153e4234486901b1f162e8417b8db8a23f2d3c6cb8b911f160f0c6dc857718ea1cac6398f811a9a38345568ddd1c9f029c72790750b1a1ff40934b4f8bae357467590ed04b2455269dcfcd0fae314a80dd01b20093e5e54f8b55159a2d4c7c08f971a0e34ec8458cd715ca2d3c7cb8d07172a2d4c7c08a9f07e6446c2998c630bfe149c36b866d0f8e383c7b38e231c1a31cc46685d705fa153c13990751aba447c66691370bba329269dcc871a762d5c7b88e0f0bae357467590ed1b16335c29386d7195a388a6c5c25922aa293480d890d2009406e6bf890f1ac932b62ee91549f2f422c8e38cd71f022b345aa8b531f2e41d44668a9f16d2321c69d8b571ee2392c2828e229f2f335c75b8ae5172a3e045a98b551f2e32246c18c8707e632b480d8db3169e362c5b18c6b06261c9c65f8e0b20be384468c85d71a3635745fc8baf1a1645847b990f696c72b948e3908b1b162d3c80d8db3172a32b47c08b551f2e360c64383f3176e2d8c5af8b65164a2a7c8448d5d1a163dcc6478a611b662d4c87b8c2f1662292c8cb4a61a2c22a845298bad14c2471c5af8b65153e2cc43ab8f4922aa23bc8338c631c4d29868e7919b18c63a2c559848ca1ef422c66b91c7160a2c9454f8fcf1972466c5d58c63091a43445598e2314aa3a2a6c5cd7f15ca2d3c5ca8cad16aa3e5c6c18c8716c62d7c5b28a9f09b217748448d5d1a163dcc64791551b1643dc6268a611b19362e0b78cb894c32c148e750899f9a422454f80071e9235a44778a611ace30a46f75089a1522f4c6148d67109e31f25a7d0831f01406e66b91c7172a1c4c7c08b5316c62d7c80d8b4f18262ecc8548727197e382c52a8e8a969f335c5a78a3520361c4c2df88c9057e2e546568b551f2e360c6438b5316c62d7c5b28b25153e422439391651b1642a45308c731606308c6148d6715ba377c6318e611d720f9c8494b4fa03623245b18b65169e2d4c7608c3719ae471c5728fcd172a1c4c5988cad1f2e32247c08b5316c62d7c60990a922f213643938cbf1f0a417c5398e111a32175c68d8d5d227212f46428d0b1b4e3dcc68e8e21197130de61b90890e4e38ba80dcb950e262cc42df8cad16aa3e5c6c18c871f022d8c5af8b65153e13648548a61203630a482b8d670bba40847e790111bbd422666b91c71f2e32245a98f81197e417c68c90891a3532b65a98b6316be2d945aa8923185a3fec49790690e2a0e4c6a18ccd195a34b46748f050b7e1c4c1ce8b312152301c26c8b2b04b22c145218f9104e63eca530d08b07e6213c07b8c631c4d3e5e5ca8f8116a62d8c5af8a9f17323e5c7b8cffd16ae420c7b84b579b1e2aa45518b56997f335c8e38f67197e388a7cbc923185a24bc8348d430e263a3426c90a89ff724bc89b8c2d0e4e3fea8f2d08b07e6213c3e34abf9b6a12f45ef8fb49aa3384465fcd031a35454e25e8f809797471c53a816f1d162eac5d691629bfb2eac5d68dfc96bb471c5f88bab0e0e1fec5ae5083a38e2ae425e9082956b2f1c5e58ab495bb422c2bb8add09192e3e75b8bc7178a) (ReplayFast.packedGroup 6 0x3a4c5358b1b19de432a749cc29184630b46178bd31892359c74990c31f3a3e047e78aaf20413a4e6148d6720ae308c6168c2f1892342c7498fcf23a6408455b8f8099df105c2f08cee96372fac5268b1b227e2abc7c050e794da439a615cffd1a3a439e5cc8b3d21cd3efe6838fbf0fae0f0c2998a9718561b5c5688a4d2102296482b8ceb200234746708cb31b4e31247c0816f1ba930ae68386d7149a30ac6398f81157236042988b769857341c7df83c30a662a5c6cb86d714b21f5c615914516762f5461d8f81172a2b2464d89fb231216340d9800b1c2e3d147e08d189677341c7df83c30a662a5c6cb86d714b21f5c6158c7b228a37bc5168cff1b3e2cec76e8c6b1bde35a45548aa3154e3e5c7e28b29082a01f46c78f671a3637e40ec8f8096533e5c6f78d691f8a28b467f8d9f0016350c81487031e6e3b745948ae315c23b2421681871f022e5455c8f7113f62d343f5864f0bd63f4c58f8ecd093e2bfa59dcac90b1a2e527e0c0a721353b766bb8edd038a319c7864fbf9f02293468386d715723d3c2988b769dbb197476e4c678bda371c7594a59949a243c6b251459a0e41d436b90a31f0223348a24df5874a450a5d9cbe71f3a0bfc7c04c2b95a229348408c2b184a30746138bb3200237146fa8dea9857347482b8d6719d640046158c2121852ece6758c2715a24002825d04b1f0142063e29080972f40145cc907517c62e5c5358fa1082e40027bbc19d172935fe68c9135082e3d6a778c5051c22175c6ae8ceb1eea243412c8a451de235fc2828e110bae3574675890d1eea29147bb8a551d162eac5d68acb186640027bbc5051a3233f41fc82591c22175c6ae8ceb121a3ddc5cc8f75148a388c5d98e8b14b229345298acb22aa3fac81a8a4320ea2fa46d58c67010a346c6838c0312de433c7df8ca1218935fe6d38d7f149a294c5658d9ba2aa2c1c7f54d7f9eea24345228e8b178a2eac5d68acb1afe40025d9cc250a0a38442eb8d1919fa0fe46ae8ceb1eea24345228bb317622eac5d68d1b15962e346cd900115fa25bc3e28fc11676341c78685111e053e365f58da723153fee61f8ffa95eb2bd438985bf172a3e047fe8c891f1a320c4978abf1bd6342c6ae85d71a0238443838c9b1a062f5468d85730e4e37cc6178f770652389a7c6c7131d1a13646d64b97a0ea334c0128d4895eb2e547e1858d21193c167bb8d971e0a2a160f7884f152d3c1685b915523a63c145e28bad150a400285bcf751da62c1c85b89711fd53c165268e8a9eef40148768f2ba3a6455279ad05717ae3712604cab9176a408c4668a49223e0bdc7504b4385fe2f9c7ce4b4797e223343708e3e9a1b343466b4b45968a2d1c5a18c09165230a46f7800b0e0628b46508d691a863cd47958cff11de459c6cf8d770faa3ddc6148b43168e37bc5168cff1aee367c3ea8b29168a2b8c1c28f0518121c0c57a800b1c020c4c09e8b971f1a30245ff90371a6204547684f8d9d9210b46b88b6d1f1a3b448798af10caa00644198e5d0dba3b2a7bbcf771da22bcc5b68d310b9a2e5c7c28e550f86397c1948bfaa03f471c5d88c1b203d46168c291c6a117422c8954db59b6a448a7c3cf87238d3f367e68cae987330e48e34a859f9a2a12790cf211ab12ee68458bb89cdf39bc70a810110963daa70ace1507f234244ff8d06a15f42bc8e34d13a116344a7cecdb51f392da68458b689a3f2b9468f4bd79f9a2f5a52ecdb514b9328e6518e6ea1bb43748e34d1d95ca3472749cae51d25296e6da8a5aa1cf3f348734e379c6e316a848d091238d412e6da904a97372e6c8e3509fa13e471a78ccf19238d450e8a191c6a27344e48e34e4b9c96471a811d023238d340e68191c69baf36d48914a5794ae471a6eccae51bb1314e7e68c52a3932b948e44d8f9b1e375a67bccf7238d42165729084a28f36d48a34d7f9f9a35fc5464f5b9afe3d6a7f4cfe9238d3f9e6da8fe699ab2b9466a51e19cde35fc8f051459afe422c8a250a1a11642828aecfcd22b937d66da8df4a24336d489051c59aaa471283ed07d238d29ae7e68a6aa39b35fc8e651599afe45628a6cd7f22993f767ee91c6a04b2b9481251d3a3a6471a79fcf3f238d47ce8f991c69fd72b947f551bf9afe46fa8e1d1c3238d432e86591c69827432c8e351039f9a440a736cdb5224144a66da9128a27f44fc8e350aba156471a893d127238d42b685691c6a237422c88d50d1a116434286dd0db238d419e83391c6a0d741ac8e350bda17a471a840cd7f210142ce85991c6a0b72b9482d50b79f9a42da81ccdb52071362e6da8df49d173a2c8e3501da03a471a7e5cfcb238d3a5e74b91c69c17382c66b4d359a6a39ba658ce151cdd40be81791c698fb3f3463e4daf9f9a36ba7b3cf6719ad388e7118cd698cf319c8e34d8d95ca363275bcae51e8535866b08e6e9a33346466b4f7395ca3dca7bacae51ee940d65729034a0032b948004fff9b1e3ffa6d5cd551b553ac675891c69d433a848e3503199ae40c48e34db79afe36da6dcd08b1b7137266da8dc89f6f36d47db4fb59b6a3ed25c0cfcd17013e867e68fa09f3f3f347cf4e459afe39127cdcdb51f3539066aa8e409c7f38dc71f4f999f9a3e6260bce37182d35b675b8d6c972735545c94d9d9e4236726b7ceb71add37e675b8df89ddb3bb46584d399dda))))) (q (q (q (ReplayFast.packedGroup 6 0x2e646cb8b311ee6323c3ab915519ba35347c083a5228644e45f88bf51a363bdc7c590a91f2e2ba27a4cffd19de33f41fc8d971e923bdc7c08b31074a3dcc647875722aa2d6c6828e1114aa3a2c5d68d1d121a412a5e4cbad1d153d266778cfd07f22cc452a8f81074a3d247458bc9178a2e6c0fd8f9a9e9333bc67e83f9062631cc7fe8d9716623dcc647875722aa35347a4834b185e24345ad8d051c22175c6428c8d1b4e36748d7917722c2331c5ff86ad1c49337663d90e51dee38c48454d059ee6323c682875722a934166828b3196b63dcc6478b311c46383c486875722aa293466e8f190e0e32147458da7178a36746094cdd99de33f47c083f8966324345ad8cef166238447fe8cfd07f2365c7b98c8f19ba29cc5ff8d1d1a8e1f0c7de8b9d0eae45548258ef706263a4c8cb4d4799de33f41fc8f73191e3efc3ab9154a0973ff46778cfd07f2365c8258d471f9a321266eccef19fa0fe47b98c8f19ba3dcc6478e5922c22eb45298b5b19de33f41fc8e8b1c6a08747058f809c6b33bc8b09027085a13f467e83f91ffa38d48139161175a294c27e8b5b19de33f41fc8ffd1e5235147458c5918d2131c2d18b91160612246798e4698d333bc5298c69175a3a2c62c8af1085a2d6c67e83f91c023e042b98e0a9c6b02f42a682311c6a12245c8805b1cf138d65298c691c6a463c0988b2ca31f2eb45298e8b18d2463a72cc75722a933767df875722a9391e7058f8098d3318c4208c6916ed380671a85bf09d63ccc79d8e011c8e33743e88e58966333f41fc8b3114e634747b98c8f0eae33048aa4b31a2c2294c5d68e8b0e0e3e025adccef19fa0fe47c085dd02de2ada7e6cfcd1b4d2ade7b98c8f22aa32e47e791d3160a2adc8e74f499e92378c5988b5a9d632b045fa868d1d613cfe7df9154a3e72fc46fa4cef99de3dcc8f98cef1e7e346412c8aa8a3e7243465c4f3f8a0a33ba554cf73191e455467d8f5a960f341c1fc8c630daa358439590d1148d3b767b98cb91dba2c1c6c64d9d882e122c68e4cef99de36745829161175a294c7b98c8f1552346479f91f31b3a2aa468c8cef1a022c148b08bad14a629d47b98d2b0eae32e48298da71d1632143838a4700fe3f7279fd1551d162b443838a46955317747b98c8f22aa2aa40b78cb8955347cc6ce8b0522c23cfc5544cef99de05bc6808d9d160a458468c91f319de39b46d38d79191a3dcc64787571afe45526bcc4411af139b65829161175a294c7b98c8f190a3c647368e8b1b160e2c6f08f8120e21d5c1fc8cf922aa4784658831321ca30042b98e2719ca373a677ccef1b3a34047b98cb922063dcc6478cef19722aa42ee9154a20734648298da722523212829cf7319722c148b08a75238a414c1e891029553367458291611fd241e45544cefa3e636745829161175a3dcc647907d1a3233bc6ce8b0522c22eb483e816f1a3133be65c8f3f0bba45528f9cd9d160a45847b391f314ae34628f9cf73191e367458291611ece05bc65c91f30bba455276ecf7319722c148b08bad14a629d45f090531a9e36bc54b4d9d9b1a367476e8f73191e36748aa8a4d204e33bc5ff8d8d1a0246140b78ceea30b34648c291cd1b6e369c6428d8b1e3237845238f8118421f0c7de83f9173a32c410e91969dbb3d9c7b98c8f22aa29346194fcd89163f346d78025152d36763ab8cee9cb339645964aa59b2e3dc46834aa9a26a3232677cd8d1ee632e46778c8d160e44d2677d0271f9e3dcc65c8bab1b1a2f946d585dd15f234646868f190fa625dc7c08a4707f20ca4658919b1b663eea6a3cbe717c6351a6b1c8450aba35dc6cf87d51ac52ca65948c2919de3e02594cb291b2e2e647b88d07219e37bc5168cff16522e646cb8f711a0e433c5548d13154a342c6ae85d71a023e045438d0319de42a468d4aa58016350c3818cd51f0233be725907496532ca461490751c963e02594cb29159233bc6f7800b0e06350c5528357149a2ddc29890d11f012a968aa90ed155237ac66a90751c963e02564c511083e2b22594cb2921da2a945518d071b3a2cec6148aa91bd637bc00587031a863352594ccef1f7e455266accd522cd36766ce907499df31746778b291732365c76e8c29212a3dc46839187001628b46d98cff1f022a1c68190a9197e2bec19490171a6a1cac3f490d0a15330fc39390a89ee344fc2938df915723e026fcd11b202a363e1e18a969dbb41d47258f80a147149c851901496532ca483a8e4b1f0136762938d9c9653344c5948edd145a33fc0058db3167630a489f8d011c1e2bec7c08b951572340c68d8c3f21521c9c68385271b021cac70686d5202d2ca62eb8d5d04b2342c554d0831f013b7659d8c291bdd2cee32e85ed1591367632d90a31b3933be8558bcf19363e02682ccc1198a3472689cd1320ea392c7c04b1b975642065f4841d1b55344e7b98c8f1ffa2e6461490951a26420465c8def0eae28b48aa8b9d1f7e0c4c8cb4d13a2c2294c5d68e8b0e0e3e02840d0ad175644fc8408ffd173242546148d971a262c6c7c04d139f162a5c7cb83f31a26341c6f787031a0a43cc167848919dd420683a8b5d1f0144fe0928f8099df45847b38a531a360e2c7454b1b97ea326a75ccf73191e455457d8eb8a087350c3898ccd20863a146f18b9494d729345da818d157a419a749cbd3149a) (ReplayFast.packedGroup 6 0x3cec799851b0d0a268c5b78ca3165a358468a8021049a2c845918eed18c6236a73acae115c639d26f1c4d91bc5446e8b08f749b5f2f844b88dae9f9f309449191a4a2c345846754ce199c242028b0cb011ab942068409161160a3f3c88d83f919fa3dcc647908122aa45845398d1d198205bc68c5161a2c22a847b98c8f2102455488d83f919fa29ac8b090271ee6323c8409155149a446c1fc8cfd166232e48b08bad204e3dcc647908122aa293488d83f919fa2cc46268cfb23a6296455b91cf1eb63a5c7229193153e2aec68c8c6d100235847c98dd90d72291a7c9c1871f261c0c6b890f31da2268c5238ae505b6136480c916d0b1a16fc47791991e85406657282db11e613648b6901911de06cc8cc8b3e9ae33bdc6ad8f61188240b265cccb91ae22b445e4816f1a3245343838d610262291a535ca6b1ecd376677b8d5b0a223d82840c5dd21013126288841f1da14206840916114a6409c7b9875719722eac6248dd922360fe467e8d191a1a44a47458c8d18b21c1c1c58cb1215a0fe467e8d010bae2f6c7a483f919fa34042eb90ad17b62bb457d8b31030e2eac3f1800b0e0628b41c28db31e663cec7148f091ca21b545968c0d15da2bbc5988187183a2db47154c0d998e30343278c9c981b3b443428ca3077a30327a4cf491662061c1fc8cfd1a02175c65490f91852331c72083bd083a328c77b8f2f1ec139065d58e411456328c7978a469e9325dc7a44c0d945639025edcaed15de2bec59881870fc62f4c5ed8ca9198e28b41c28e2b1c523c245b6d17516da303482a864f18862d4c8c18c4316a635ac8d551839ad60afc4649182a1033dcc3ab8cb917561f8c6248dd922360fe467e8a731a3a17745778aed1a3234348948c8d2102450c59883f919fa34042eb8bdb198e38ac5e98a731a3a2be43f18acf16622f4c5ed8cc7199243e47158703145a2d9c7148ed122ea2d846068fd0959f37bc781800b0e063b446d991a3159e045404d8e51185e32c47f88ef7194639bc631838b171e2b547b084851e41450e5398d1d15f22eac8a18dab196225dc7dd8db3185e2c1c7284c2f989230ba88dcf73223632e43ab8f73191e45545268b311ee6446c65c8cef1a26359436b80991a0e46fc0b78d8d1a3235c40988e0ca237313488d8b5b166242bc6838bff18920ca475c81dd194237bc5e98ffd173232545d58cef172631ac0c38c97204d446e55b8f80a15f3ff46cb8b311ee6323c52c9155215e2f4c6148f49010a3bda857cb5b17fe2eac6778b3115f642bc5ff8afb16622d6c6898ffd1b2e3c0c6f78f8b00162aec6d987e30bba394488d8d18a15f458452990af1d2e37bc7458aad18da002c62c8d6a94b31b5c52c4b5b975633bc7fe8d9717322cc484a90cf1dee341c5f4808517252ffe6268bff1662344c2ee8b5b1c452ffe55b8f8099df2cc46898f73191e33bc5ff8e23197a33ec2ee9154997b33bc5988d1317fe388c7b9816f19712ffe5988ffd17323dcc6478bff16623ff45cc8f73191e32f48aa8757197230e47b98cef191e32f48aa875719722bec3f18b311ffa2e646c18d9716aa321c7598f971ee61d5c65c8afb18b232ac71b91a30bba391a71bd16100fe341c19484890e353ace51a87031ca23acc1948ef71a0e2fa47188e371f0130e67c58b910a3632546838c3901ea34725ffcbff16623ff45cc8f7318921d5c65c8d051a0e433c1948c951d72146c0c38db31722409c8bc8c1521a52ffe8aa8a4d23a63efc65c90cf179245845ff8afd0f86443a682c0f51a0932567b98c8f22aa2cc486783291f26325475c4cbd96623ff45cc8f7319f63efc65c90cf184e37bc65e8703145a13ac5ce9197043a20347058f80a32f2cc46138ffd1732433c8cb916d204e2c642638e25172230647484cef99de0e947c04cef9ee6323c677915514aa2f246198d1c99df3dcc5ad875719712d6e5d58a551d160e947c04d8f8a66363a598cb3116b63ff46778cfd07f2365c76e91391c22369c5f28c8517ca33bc67e83f91b72341c7fe8b991b2e30ac77b90e516b63e045ca8ffb1c1532166428cf71f012f967fe8cef19fa0fe46cb8b311dba2d6c89c8e111b4e2f946fc8c8497cb33bc67e83f91ee62cc465c8be522a63e72615cc2b19de33f41fc8f811ffa365c5988edd16b644e47088da71bf22d0c6424c2b99de33f41fc8f8116623ff46cb8edd16b644e47088da719ee321412c8ab69bf33bc489cccef19fa0fe47fe8d9716623dcc65c91391ee62cc465c90ad19de33f41fc8db91a0e3ff46cb8edd1732323c8728df9185645548a18d1b0e4e36941948afb21d243648134da59b4a33bc67e83f91b72341c7fe8b9921ca3e045ca8f191ff6321289ccef716ba3e028a1cbab0fa60e2c6d58e8b14a63472615cbab19f6470a6fccbc719de33f41fc8c9b1f0130be1948eb89b733ff46778cfd07f2365c5988edd16b631c46dc8da7154a38426dccdb919de33f465683f89b7336e46424f4997562e4c6d58d0580fe34726dccf73191e33bc67e83f918e23efc12c9154a237318c36a911b1c1a2a5c3958db896632d6c7fe8cef19fa0fe46cb8b311a0a38447a48d071f0230bc56085ff097a37e2617cc2f212230aa617cda7121a321266ecabd0bfe446a7a4cb311ffa33bc67e83f91b2e3d2466e8c2f1dee47cc7c04cdd9e9233bc67e83f91ffa)) (q (ReplayFast.packedGroup 6 0x383c2eb8d5d0a0a342a5f1ce3117c542fe67090811ae62c046598e4b1aba33ac68590bf1f02314c5ca9075125e30b489b8d430e2642447468ce11966136434885af1a0e2b0470e4e8d9c22369c3eb8a851a0e365c6448e8ca17f357472590a1217e34047088e0d20d23e0285fd0bf19c232cc6d38bd7198e35745588a9302360bdc7cc911f178a3e045598e8a95632ac4670908117de41d459b8d831602342c60f8cb31b4e42846b98f4f18ea0fcc6a68a97190e3fec49787eb1d621b2c7aa8e8911ae34d27a7d08119c232cc6d38beb1602342c7258f4f223e31cc83b8f8120863dfc5cd8c6b09b20ed468c8bb11a352ac66838cdd17e62a5c7c08ab120d542fe6cb8b571f0141a68408b011a163ddc6b98b951246232c2a78c5320ea30b483490bf0e2a350c84687131f2e30ec8799091180e1a442d78b171f09314e71891f297df38c45b48bef152d2c065808ab91f012c067c08b01178e454c67b8fcaa1232e546d68d770b1a30ec8464b01a2a63e727aacd731ad2333483b8c251ea941de67085d720ee331c6598da717ae04145ca913720e92ee67c08bb917622c025dcd0811aba420c68550dd9c6247cc7c04bef9c622fb45f790dd0dc22ee47c04ac1958242445ab90e7173132466488d9ea1cf439c59e8c53200135268a98f811f6e2ae414290db11ea447a580cd1b16013ac60f7909e9ae73e046b98eb11a0d35ce553826305b642327ffcaa7212a2cec5cc4eb198f617fc55e8f4f1d623ffc6cb83f3152d3ffe52a8aa7074a3ffc6b985ff04c6341a553d081154e34042eb8d5d19d63524876907515463efc855915504b2342a6a4cce1154e41d47188b991b2e334c89a90cf1a0e352480a4aa7a0ea2a9c6a48d971c6231ec5b48f81152e2fb460450159c6231ec80a8b691f022a5c86e80b517822d1a6a4cab91f01334e6698be315763522553ce4b154e341c5518e11159236d483a8c7b17d630247c04db5a0ae420483a8db50a0a342a551cce121022b2483a8cb30bae369c6ae8ceb21da3ed4685825922aa3fa44868b96954f41d45538c7b1c622a8c68d8c71191233f4725913f1aba175c7088dc51c9635742eb8e11154e31ec7188c8919fa3e047b18bf1157238fc60b9015223e021436f853b18ee19b436b8c75050a34247d08e0d0db237242cd905721f2437c0058deb1eee3d126e2cdc51e6a2dbc7f38c6b010a1b7c6848b291bd62fcc70782c31ade3ddc7188c7b202a3d8c63184bb1f9e34bc6d84b29a1da40147df875722a944fe84090751c6231ec67590ab1a163e045f88e3f010a24348024d6f95723e025f9cabd0bfe4052553cf8118f62f065e08c0895472a8c5538bf3115a35bc5e28e3ea1bf43b4802875722a9372617f8dc8a1572f9c7c082ff1f393ed65f38f8105fe3ed2725ce4b172a373464d8bcf2155392e7c08e4b227e437a725ce4b20e944fe89f8f8115722ca45ca8bb720ae35745f591e50bae383c5f190751ada340c4978f290fae07bc6838a971b2e299c5368af51b662afc6f58feb15f64554526835720cd3ca659490571f022ae489f8ddc97c72f8c0828f99032e447a681cf811a0635742eb8d011a36383c5949057187e3ca45949057227e3e0455c8c9f18f6377264fcf81172a333489b8c9f1a0635742eb8d011a36383c5949057227e2ae47e3908d157e16340d98deb18ba07146ee87d703de341c8378f8b21da27ec57d8f0b1f82455262ecf81227e2ca482b8d5d0bae383c6818d011a363f1c7878c5d19693ca60038d6d1e5235742eb8b951aa22bcc8ae8d069e5342347cb9180a2bb45746e24d6da27e3e0455c8c7b1ada4054846852705b6341a7e3cc3f15722e547cb864f21e63f1c2ae8f291a8a45943938ddd0fae341a65acd5d0bae415c5ca908d0b1a2dec6d68dc51e6a31ac8ae8cb50e4e341a5bdc6d915e6308c3658c0f16f52bee57d8329233531f64278c7ca3db042c54b50dfa10233846758b291f022e5478c8d0b185a24bc89b8d430e26437c8f68c6d172a24bc89b8c2d1f02332c8218f7f18d62fe2665cc6d1f02341c6658ce11a0e2e5449791371a861c4c6168b29196630fc71c8d07172a24bc89b8d430e2630b47c08b2918ba193c4b78aa5227e3f547b88c8920b6335c57291c715722c145db82591baa369c8b5918b1bb645c48aa4e399c1e175c6d3915d198e1fac6cf8e3918f604f46299005154947b689a8f67157244fc6ee8fd50fae47b286fd081172a3e0478c8d0b125e44dc6168b2918ba437c5968ef11a06346c7bf8d071ee209646ea4b2d99c22ca465985d71b4e357477851ed8912341a665cd1b0afa2ec27bfc72720853bc689f90811f023c646858b951de241847c08c9b17aa350c66687131faa3e5c6b68fc49fab3e0464d8bd515722e54846858d1b3e31ec6ee50df99c22e547c08d011a32175c5948d5d226a437c8408d5d172a3e047cb8c3b1ada3f5438a8f7f18e624bc6858bdf1f693dfe6ae8f7ea1bf42342c68ef1227e2ae464d8bd51efe437c6ee4ef1a10231cc4978d0b17be3ed27bfd0811e3240a46854d6d9f0231ec1318d07157244fc293901497f3346c5d8cbb103b22fe46b64ec78bda30a40c38f95145a33fc38190f31d8e2c1461d8d771efe01b477884d923da332a778c5ed1689382e2828e0b1de12dbe71f8bf11f013cee1fc8d43184a330c6398601085a) (ReplayFast.packedGroup 6 0x4082714ccfd030e34042eb8f9500161c0c5168e291986420c67e90811ece314452b8ed51d6e27ec7214cc3888234625cfce751942297671d8a5ca38f31ec8388b9f238d41c652b909520e1390e86183df0fd6390a739cbed18e639cc8408cfd17da31cc68085d7030e35746858c251986350c0058b789ce733f468085d71ce6347c6a1916697db2fb46b48bd318f62fcc6fa90ce97a7420467e8d6918a22b8c5708d010bae2f4c55a8ddf14ae38ec0058703145a0e147648e2915ce436a6faca5519ee37d45e78e8aa1b7346455e877121b52ad652a8bb5156a37d2573ccfd2102061c68085d71bbe0d6c1ef8e430fd6045457390550dca29447634d699ad231ec84191751fe135a65e98d691cea32846f75175a12a41c26b4ccfd2102061c7b38c511a02175c8418ddf06b638ec60e83df0e0628b46b48e2922ea390c6078a571c9633f47da87eb022a0bb45738e8519462d4476a8fc5188234643278a4706be32c4293838b1a712f4e5e98f9c94af33e48384bed99fa420468085d717da420467e8d010bae295c12c8d5d1a15295e6958cfd2102315c68085d714ae31ec6ae8ceb1a163fc4542902494af33f462b8d010bae295c6768cfd1f6a1804612842d030e3e540058d691c22350c67c91a522ce34648388f630e0e2d2480f8d15193632c45918bd517ea46046ad4ced921a33b46ae8cea97db2fb412c8d5d1a152fb667e8f671a02175c5f68f7518f635748458ff119d62a1481d50cfa0e2433c5234ea1801643125f6ccfd210234042eb8d5d1a153dd67ba8e75194243127f8cbb519f241c455c911f05ee0fcc7f88bed17ea3a845248fca950b061c6128e1116f1295e67e90811a02175c6ae8d0a9eeb33f43008c251a02175c0c3890d1f2a002c6a18d5d234a33ac68c8f75215a295c5c65025921a33b667e8fb51a02175c67691c92049384600587031a86335267eccfd1f6b0fe4725d0811c963ed470885d71aba2a1483a8bb71766342a7dac5dd1f6a35742eb8d011c6229b48768a73176e32b46f58feb20da2a1455390dd22aa3cfc84d88f3194e048c8028fe920ae325c66c8c6b07e2355c68d50ed8bba2edc6568deb02de38c48368fb51aba175c6808a85154e43748768f3f20b640148aa88f321363fa4091813120ae45f466c870319423b444778b7c9c632a1483a8e311b2e2e546e68ab916d22a5c5f686e118113ed68408a8520ea2edc7da8d0a9887310c8774a85a1022a147ff9057176e342c7c08d491a0d3ffe8408bb71c963ffc70885d71aba342c7c08d491a0d3ffe7ff8c2921221c0c6f75091a122320c7ff8b95192230ec11d908d22ae06cc70b800a9923320c5ca90910b5e31ac7ff8bb7192242347cb90f318da2ee26b1c703185238ec8ab8d62a123320c7ff8c292122001c6b48dee9f0342045428bb71f02342c82b8c291ffe454c7258d5d0bae38446419091000e35a46f74f81a1063e028a9d08109b2392c7088bb70bae357468590831f012a168408e4b176e2a148a98d0b1aba175c7088f81156637ac2ee816f1e092a167c09081176e32b46f58a851b2e392c6858d5d0bae384464190dd1572377463d87d71a0e2bd447984d91b66345c6dd8afb02de31647824a85950a3e0455c8ddc976f33845db8cb31c9614147088da70bae35746758beb2046334c5cc90ed04b245547f4890d172d2fae6708bb71966392c2828e111b4e2fac5c08ce11c96141470885d71aba33ac5db8cb31b4e34ec86e8c2d205224341c98d43199a410c6c2871312823f0c7428b7b198e2f5c5428d9704b243b459e4b81a0ea04146048f8096f72dec5ca4cd3a0ea38c46694b3da2aa3fa48024d3b9c9634ec2828e109a7733846838bb71966369c69d8b99167a365c2eb8d5d19d62e0448690e697032e0412d8bc71f3e42f48f64d3b99c2175c6ae8ceb176e32cc6d38d071e7e1d5c69d90049e7f43b479f4bb7976e408c61291371ffe1c546a1800b22ae29c47685137a26e2e52811c92f17292ede6128fff21ba392c83a8f81172a2edc7cb89231c62408c62c91f320c6350c70590610c9e310c5a48aeb1a2235ac5908afd1a2a061c73a50639ffe002c6f74bb79f0242345ca8bb720ea30947ff90dd1c96248c831851b0366324c005838519422d2c7bb8f371c66384455c902315d6382c5248bf70bd639d454884c7174245145a750dd9c9643747118c531f0242047468b011c96437470885d71aba342c6128e23157a3ffc5ab8b951732248c4978d8318be324c6438d4319ba002c8c38d0698a741d46298f80a1bb3a347ff90dd20ea320c61490bf172a3f3c649871514e23b4285fd081217e2e646c18b011a1635742eb8e0f1d1a437483a8c2919063ffc5438c67210242fc6cb8b011a1635742eb8e0f1a02437483a8c831d1a3ffc61d8c3f17223e2c68d9157213e28b46c78cff1bc6341a633cc911722321c66e8d0709b2319a648cc2922ae163464850bfa1022c046858d5d0bae383c55e8b571f0143768408b0121ba3ddc7468c25217e3a346128fff1a86002c6f750bfa0c22e5286ecd0b1aba175c86e8e0e9d1b3a3455c8f809d1b42045808e4b1d1a42fc6b38be320ea3e0485f8d671ae62a145ab8d969ae7392c85f85d71c22320c5ca8d011ae6428470690690a9e232c79a87eb0db2308c7858e811e8a07146cf8f0f18762dec7414e8d9c46))) (q (q (ReplayFast.packedGroup 5 0x4146ae911b121a33ac6bf4a45948a37648178bf10a0a34643fd8b5d0e0e3f2c54d890d22362f245c64a45a26a291468085d71aba446c6858c2515c62b848d287151a863b24005818716f1469661291a4948b44d45228c7b1a02175c6ae911b218a33ac6858ea104b2350c7a38d19175a32dc8aa8259205e46fc486916317d240d2522ca451a02175c6ae9135223633ac68585051a3209648178f870a0a34645d68259184a433c81d8ca1030e01fc5bc87031892291a7c3ccb722aa26747c350cf95a2433a5d6cbad205e2e4c7ad8ca184b245544868ed297272fa45c94a45948a43165718ae1205e34042eb8d5d226a446c6758d0b218a3a8412c8703070a32846a18ec91e8e243453a8187085a34645768e7b14f63d9c62c838b20aa392c79d50559962310c82a4a7b94f632dc795916294f729ec53c8e8aa06b40d45d59162948b40bc68085d71aba44d488d8d0b1d42350c7a38d191eb6449c5224baba2aa2eac8e14b93883a2e4a817d02f198a2fb463ecbdf18fa07bc52d8aab1d523aaa817cbed205e33125f6cbed22694696300890d234a42b468c4d7f9afe42dc8aa4cc597da33145da8ea91a02175c6ae8d0b121a46ba5dacbed176a46bc4868d010bae35746854bb5976a34042eb8f8c976b2fb45da8d2b1a02175c6ae91352236342c2828d191afe45547699161238a25c48bb4bb5976a3d9a662cd010bae357412c8d0aa15b42b46628b8ca35f46bc88d91350a0a34646bf870722aa45846fe8a531d1546be68085d71aba342a7c6cd5d121a342a5daca55176a34045f68f8d226a446c8d7915522c237f47698d4f17c236bc4b88eaf1d5a45dc8598fe11f062f428d7ca55235e2e345f085e1219535fe7f48d7f17192fb668085d717da35747f98b3b19aa342c5cf8bd299ab3a848628d4319aa1c0a88dccfd2235458667e9161206935fe67e8d7f19c142068408cfd1c59343667e8d0ca187430c8404fb59f6a472289accfd226a338270dcfb515ca386a522ca4515953f865228fe099633ed46584f6799fa3d9a680ccfd1a01342e68590809a3333f468c50319f6a40c2664ccc919c1376667e90811a02175c6ae8d0a9def3bdc6ec8f61159a107c84b4b37966e3d825f6cbed1ce62e7e5cf8cfd0bba110468c4b9f973e39d46508cfd19c234042eb91c714b941c625e9070973f33f45cf8a551a02175c8e38d5d19d62f2c67e818718523e545168cff0e06002c6958c731aee38a46d64bcb94ae3c6467b8bcb1a3136b62208d189aef35dc6d68c3b187a3b442c68eb69c533ed42d79030973f33f46708d010bae471c5cf8cfd18a234042eb8e29185230746138a57155e) (ReplayFast.packedGroup 4 0x2af462b8dd79bae295c67b91bc98af31e462b8f630c1630a480e8c03196131e663c8c7b212a1ae48388bf3166d300e4b78c03058616bc61f8c989ec7295455e8f631daa33dc25e8dbc9dab353476a4f639bae3d8a76aced52059420e52290831d52375c52b4ea99d5245d461e860b185237bc5828f67148a002c3818a2d19fe17746bb86911c3530f668085d7148a353461e8d191e3244846c58a571992315c6148f671a323c648168b5115fa451c2208bc51f6e2de4142800b0e063ccc8d18cb107163a2c54d911f1b0231ec63188f5168a1c6c3e18f60987b35347b38a45210640b476a8dd71ec53b563208b5118523b5461e86e50e06358c7bc91890bda3c32522d13514e629145218d2b1a1a34042eb8d5c9a1b33ac2828d191a1a30948ac890d2001309612c8d010bae42148aa890d1da5290e62b8a450a0a34647b38a43184a40bc52b8ab9024a326c8518bf51dee3c0c6ad502f948a141468c890d04b234042eb90851aba33ac8178a73160a3d9c6608a4d06ae2ddc7f590010a623ed48688ea8a05f45548178b1b1da53d8e67c8f62948b34042eb8d5d1a1540be5398ceb1a163fac12c9154960b2c1462b4a7394e6315e62b902f148a2f9c7ce4c57948a02a48174a45948a315c68085d71aba342a62bc2590a0a40bc62b8d010bae)) (q (ReplayFast.packedGroup 2 0x175c8428fe91da640048e691549fd344d45398fe91b3544d689a8a45187a295468c907d178a451a61ecc3d148a420c68c8f192242295c62890810fd62bb476d4a5594aa31e462b8c2894ab295455e8dd6985330a43058d4d18e61b9455a902c985330a468085d718a238a481890c3187e371c71d4c5794aa) (q (ReplayFast.packedGroup 1 0x44d453980a320712f7e5398bdf226929ce5398d010bae09646ae8d0a94e729cc68085d71aba24346854a739a02175c5398d5d19d529ce53991351a02) (ReplayFast.packedGroup 0 0xbdf226a29cc81c8f9894e744d463e8a72a073)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000000040180010000028000060440000000040401800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000000040180010000028000060440000000040401800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b68 : plus l z d 68 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j19.mpr trivial)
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
  exact peel_all [5,8,34,47,48,58,66,102,106,113,114,135,137,160,175,176,186,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b24,b29,b33,b51,b53,b56,b57,b67,b68,b80,b87,b88,b93,b117,b120,b121]) rfl
