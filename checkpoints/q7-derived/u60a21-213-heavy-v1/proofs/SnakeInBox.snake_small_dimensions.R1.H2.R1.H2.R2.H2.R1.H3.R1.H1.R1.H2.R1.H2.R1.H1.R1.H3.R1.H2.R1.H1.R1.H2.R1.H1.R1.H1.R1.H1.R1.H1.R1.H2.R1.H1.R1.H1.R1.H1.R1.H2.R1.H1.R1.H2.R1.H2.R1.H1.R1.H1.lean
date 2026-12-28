import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4555241)) (leaf 53331750412361)) (.fork (leaf 4210971) (leaf 57826173))) (.fork (.fork (leaf 42817151055) (leaf 4506085)) (.fork (leaf 56908557) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 464584073995)) (leaf 56892171)) (.fork (leaf 4489725) (leaf 4260121))) (.fork (.fork (leaf 95111044505613) (leaf 698225385127853240133640929290)) (.fork (leaf 4309361) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 117110136348821)) (leaf 121510330736837)) (.fork (leaf 64328477483107) (leaf 4243757))) (.fork (.fork (leaf 141304224686273) (leaf 136905641074869)) (.fork (leaf 66527500755017) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 7129)) (leaf 4473301)) (.fork (leaf 68727597867061) (leaf 452637237995))) (.fork (.fork (leaf 132503030849709) (leaf 70927023825007)) (.fork (leaf 138005018599603) (leaf 1138976170440675999679115264076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4563499)) (leaf 4456961)) (.fork (leaf 4587981) (leaf 4522489))) (.fork (.fork (leaf 132505178579145) (leaf 812149115899509319876720771140)) (.fork (leaf 4342047) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 1228113899115955198962762645616)) (leaf 599)) (.fork (leaf 4374813) (leaf 1168690358751333830316596068440))) (.fork (.fork (leaf 57729796874309) (leaf 138005152948451)) (.fork (leaf 4301323) (leaf 4538765))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 53331750412305)) (leaf 105015105904687)) (.fork (leaf 911196409186092210184164016208) (leaf 141304224751857))) (.fork (.fork (leaf 43756789853) (leaf 117110136316053)) (.fork (leaf 792339658304644129070137081888) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 4489665)) (leaf 139104127393965)) (.fork (leaf 136901614297269) (leaf 460154348287))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 133)) (.fork (leaf 140204578857083) (leaf 121510330671253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 70927023808609)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4489679) (leaf 4243813))) (.fork (.fork (leaf 4292893) (leaf 4391281)) (.fork (leaf 140204713140347) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 58384705)) (leaf 250)) (.fork (leaf 31339638497305) (leaf 4538829))) (.fork (.fork (leaf 134702591025205) (leaf 4235779)) (.fork (leaf 124801482793059) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4473303)) (leaf 461765157637)) (.fork (leaf 95115071037453) (leaf 4555189))) (.fork (.fork (leaf 54352341) (leaf 48185458718)) (.fork (leaf 1228113899115955198964373258352) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 980510172086854270676569718796)) (leaf 106113677910169)) (.fork (leaf 132505178595533) (leaf 131404458745903))) (.fork (.fork (leaf 56548065) (leaf 1228113899115955196763739390064)) (.fork (leaf 464718308107) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 58384737)) (leaf 4276521)) (.fork (leaf 4530727) (leaf 62129856700463))) (.fork (.fork (leaf 4588005) (leaf 96218744414255)) (.fork (leaf 458812007165) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 87421711769627)) (leaf 871577492225609516479488393296)) (.fork (leaf 1158785629363652716749034520660) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 66527500754985) (leaf 47245819920)) (.fork (leaf 4456887) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4440525)) (leaf 653)) (.fork (leaf 4325729) (leaf 5014111))) (.fork (.fork (leaf 48453926946) (leaf 121510062301381)) (.fork (leaf 56631493189671) (leaf 58384753)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4301323)) (.fork (leaf 99517816021045) (leaf 4571565))) (.fork (.fork (leaf 453979579121) (leaf 70926889590897)) (.fork (leaf 911196408632676376074215096368) (leaf 767577834835439091427274276902))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 53331750395921)) (leaf 4440573)) (.fork (leaf 106115691372719) (leaf 91818415939715))) (.fork (.fork (leaf 106113677910161) (leaf 41877512257)) (.fork (leaf 935920755438411884356153589818) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 125909316690019)) (leaf 55056939)) (.fork (leaf 127007083520135) (leaf 4473271))) (.fork (.fork (leaf 49796268086) (leaf 681)) (.fork (leaf 4538839) (leaf 4374837))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4260209)) (leaf 629)) (.fork (leaf 58384725) (leaf 4440549))) (.fork (.fork (leaf 4456857) (leaf 52228882915351)) (.fork (leaf 635) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 458677773053)) (leaf 31339772813337)) (.fork (leaf 69826572574823) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 100615582834823)) (.fork (leaf 99509627953173) (leaf 4374835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 56875785)) (leaf 120407194820635)) (.fork (leaf 4473267) (leaf 470624609051))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 54335955)) (.fork (leaf 48934106505241) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 1129071441495734758279226654792)) (leaf 70926889394241)) (.fork (leaf 29138736029701) (leaf 4407707))) (.fork (.fork (leaf 96210421899303) (leaf 99513654485043)) (.fork (leaf 127008023044231) (leaf 4489633))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 693292363247137775041065943048)) (leaf 70927023743073)) (.fork (leaf 35737416622125) (leaf 119311039013061))) (.fork (.fork (leaf 139104664330421) (leaf 65424633258007)) (.fork (leaf 72019286728707) (leaf 133605898084451)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 841863304062557166928214392852)) (leaf 792339655980340863884071403552)) (.fork (leaf 131405532717255) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 62128917192721)) (.fork (leaf 98416693764227) (leaf 4555237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 649)) (leaf 439079592649)) (.fork (leaf 4276505) (leaf 451160662759))) (.fork (.fork (leaf 4227393) (leaf 141304224751809)) (.fork (leaf 55530505150469) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 633)) (leaf 61029942616163)) (.fork (leaf 57613155) (leaf 4440499))) (.fork (.fork (leaf 57056031) (leaf 43085619283)) (.fork (leaf 4407759) (leaf 57730333745221))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4366867)) (leaf 931005867666333555936184696888)) (.fork (leaf 99516339658901) (leaf 53188935))) (.fork (.fork (leaf 476933612333) (leaf 172)) (.fork (leaf 132507057627309) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 585)) (leaf 4227357)) (.fork (leaf 58399683) (leaf 136905775325399))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 62129856897103)) (.fork (leaf 132505178546321) (leaf 4325753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 48934106112023)) (leaf 130304007577645)) (.fork (leaf 4440475) (leaf 4342033))) (.fork (.fork (leaf 110511187370119) (leaf 4555191)) (.fork (leaf 473846227747) (leaf 57728186064937)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 732911281978543932467369508872)) (leaf 140204444672231)) (.fork (leaf 95117218521101) (leaf 124808731320451))) (.fork (.fork (leaf 53565813) (leaf 132505178579089)) (.fork (leaf 29140078370853) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 53332555702301)) (leaf 134705544077493)) (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 58384741) (leaf 66526963769417)) (.fork (leaf 615) (leaf 119311441764563)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4268551)) (.fork (leaf 4210975) (leaf 118210990497927))) (.fork (.fork (leaf 121510062301325) (leaf 35738221977645)) (.fork (leaf 56171187) (leaf 136903762043093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [24, 28, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 673482905652448238364382052364)) (leaf 58006419)) (.fork (leaf 812149115309177476872504115208) (leaf 39192829977))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 55433817)) (.fork (leaf 46734143692805) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 47380054034)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4211071) (leaf 132506789404873))) (.fork (.fork (leaf 4292987) (leaf 460288582399)) (.fork (leaf 66526426767385) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 5021876)) (leaf 87421443301511)) (.fork (leaf 137997233119323) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 119311441764505) (leaf 68725718491165)) (.fork (leaf 100615985488007) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 70926889590881)) (leaf 455590388467)) (.fork (leaf 141303956250817) (leaf 69825498701903))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4440517)) (.fork (leaf 4407731) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4407755)) (leaf 136904835801289)) (.fork (leaf 106113677861009) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 58384681) (leaf 56351433)) (.fork (leaf 121506572230797) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 99517815234611)) (leaf 53332287332425)) (.fork (leaf 120406926319643) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 44964896879) (leaf 68725987057741)) (.fork (leaf 4325759) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4268551)) (leaf 140204578889919)) (.fork (leaf 4374789) (leaf 4587991))) (.fork (.fork (leaf 53926305) (leaf 69825498701855)) (.fork (leaf 732911281978543928618877485064) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4456849)) (leaf 463241732871)) (.fork (leaf 112711552868493) (leaf 679))) (.fork (.fork (leaf 4243837) (leaf 114912858316945)) (.fork (leaf 57731273482279) (leaf 4342039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 457335431929)) (leaf 639)) (.fork (leaf 58203051) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4243787) (leaf 1064700371882249584611865968782)) (.fork (leaf 4243835) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 62129454243913)) (leaf 95115071070253)) (.fork (leaf 4588017) (leaf 139104933028021))) (.fork (.fork (leaf 138003407790235) (leaf 57731139051561)) (.fork (leaf 96217938911367) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 812149115899509319876720754696)) (leaf 445254361817)) (.fork (leaf 117111747322053) (leaf 41743278143))) (.fork (.fork (leaf 62127843418129) (leaf 4276563)) (.fork (leaf 1129071441495703231432567619656) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1030033818471898054197563752480)) (leaf 67626341195803)) (.fork (leaf 62127843385361) (leaf 141304358969585))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 136903762043081)) (.fork (leaf 114909770817677) (leaf 127008827564131))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 138005018534011)) (leaf 4391289)) (.fork (leaf 1134023806189555049689116655690) (leaf 139104127590573))) (.fork (.fork (leaf 42334217805837) (leaf 4325657)) (.fork (leaf 665) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4260113)) (leaf 4505997)) (.fork (leaf 4391271) (leaf 226))) (.fork (.fork (leaf 42682916941) (leaf 133606032564323)) (.fork (leaf 4505993) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 138005287166179)) (leaf 53942691)) (.fork (leaf 69823216672815) (leaf 4456911))) (.fork (.fork (leaf 450892194535) (leaf 88521357615255)) (.fork (leaf 55401045) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4407803)) (.fork (leaf 101716972740661) (leaf 96210421899279))) (.fork (.fork (leaf 4571573) (leaf 55990941)) (.fork (leaf 4309253) (leaf 822053844696854088489839919116))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 140204578889967)) (leaf 693292364427837485998026178568)) (.fork (leaf 113811198697607) (leaf 121506840682651))) (.fork (.fork (leaf 67626072629275) (leaf 435857973953)) (.fork (leaf 58384761) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 137997098901595)) (leaf 4456953)) (.fork (leaf 53823291506) (leaf 440556167885))) (.fork (.fork (leaf 4506083) (leaf 475322802985)) (.fork (leaf 812149115899509316028228730888) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 53332287234073)) (leaf 822024830477183337389646970892)) (.fork (leaf 4276565) (leaf 55417431))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 132507191861423)) (.fork (leaf 68727329169461) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 871577492225609516479219892256)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4538777) (leaf 467671458581))) (.fork (.fork (leaf 130307497500845) (leaf 66528306044981)) (.fork (leaf 4587977) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 55040553)) (leaf 46843117578)) (.fork (leaf 575) (leaf 4276531))) (.fork (.fork (leaf 51809779796) (leaf 62128917192781)) (.fork (leaf 70926889525345) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4309321)) (leaf 56138415)) (.fork (leaf 4358441) (leaf 133606166782051))) (.fork (.fork (leaf 69827243728991) (leaf 4473289)) (.fork (leaf 54494462076) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 66524279119897)) (leaf 136905372803301)) (.fork (leaf 68727060930605) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 4538779) (leaf 4473223)) (.fork (leaf 4210967) (leaf 51133264076869)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 58384767)) (leaf 732911280207620468745741565960)) (.fork (leaf 1030033819615609698666218127392) (leaf 4571553))) (.fork (.fork (leaf 47834058006599) (leaf 131403384971311)) (.fork (leaf 40669405231) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 139104664461493)) (leaf 4530727)) (.fork (leaf 647) (leaf 139105066262651))) (.fork (.fork (leaf 54696447) (leaf 119311441764553)) (.fork (leaf 4276533) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 66528305913909)) (leaf 452368769771)) (.fork (leaf 53332555767837) (leaf 38521659407))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 53746059)) (.fork (leaf 135805189939383) (leaf 45099130993))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 69823216607263)) (leaf 4407799)) (.fork (leaf 53332689936415) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 70927023808577) (leaf 125907840344261)) (.fork (leaf 56531679) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 109410601984131)) (leaf 69826438291503)) (.fork (leaf 70927023611969) (leaf 62129722662957))) (.fork (.fork (leaf 58384665) (leaf 56498907)) (.fork (leaf 58384717) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 21 5 (by decide))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 65427854876743)) (leaf 1158785629363639204299945443412)) (.fork (leaf 99515801968661) (leaf 4260217))) (.fork (.fork (leaf 57285435) (leaf 85221614641283)) (.fork (leaf 4424149) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4555255)) (leaf 74225826193411)) (.fork (leaf 437334549187) (leaf 128108474425541))) (.fork (.fork (leaf 4424177) (leaf 141304224768245)) (.fork (leaf 66528440279095) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4506057)) (leaf 4596271)) (.fork (leaf 4235779) (leaf 476665144109))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 26941189365777)) (.fork (leaf 4571527) (leaf 688339999733990172990103502854)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1119161876109595754168954421316)) (.fork (leaf 59928820162629) (leaf 455858856691))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 442032743119)) (.fork (leaf 443509318355) (leaf 128107668906181))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 461630923525)) (leaf 4538785)) (.fork (leaf 4227437) (leaf 134702322573365))) (.fork (.fork (leaf 35737953542185) (leaf 4522389)) (.fork (leaf 48856629288) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 29139004465157)) (leaf 30238650343447)) (.fork (leaf 96214716899371) (leaf 54628696190))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 62129722466349)) (.fork (leaf 822053845287203943693542785036) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4440501)) (leaf 51944013910)) (.fork (leaf 48051224604) (leaf 4260119))) (.fork (.fork (leaf 62125695672337) (leaf 472369652513)) (.fork (leaf 52883652708) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 53332287348761)) (leaf 57731273269289)) (.fork (leaf 1228113899115946189564484649072) (leaf 134702322327605))) (.fork (.fork (leaf 67626206978075) (leaf 48932092846103)) (.fork (leaf 57645927) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 34636696870927)) (leaf 4325661)) (.fork (leaf 136905641205941) (leaf 58384765))) (.fork (.fork (leaf 4358521) (leaf 4506089)) (.fork (leaf 1223161534459014884902752075886) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4276569)) (leaf 911196409186092209084383756336)) (.fork (leaf 4456905) (leaf 17044242358287))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 106113677893785)) (.fork (leaf 141304358985975) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 58039191)) (leaf 66526426882133)) (.fork (leaf 57105189) (leaf 26941055115281))) (.fork (.fork (leaf 94018647187587) (leaf 452771472107)) (.fork (leaf 54532587) (leaf 88521223397525)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4407779)) (leaf 87421577486363)) (.fork (leaf 655) (leaf 4292961))) (.fork (.fork (leaf 4292909) (leaf 54483429)) (.fork (leaf 124808194449539) (leaf 4292989))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4342041)) (leaf 53332690018385)) (.fork (leaf 44535388905489) (leaf 55530236715013))) (.fork (.fork (leaf 69826438094895) (leaf 57269049)) (.fork (leaf 4587985) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1158785629363652716749034913876)) (leaf 841863303177095435342177665044)) (.fork (leaf 69827109511271) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 40132468775) (leaf 693292364427729395758477246472)) (.fork (leaf 5014110) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 86322064891931)) (leaf 140200686117039)) (.fork (leaf 70926889607261) (leaf 69825364353055))) (.fork (.fork (leaf 4587983) (leaf 55024167)) (.fork (leaf 106114751783085) (leaf 1030033819615609698665949691936)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53975463)) (leaf 470758843163)) (.fork (leaf 931005867408065628105368862776) (leaf 48933972287513))) (.fork (.fork (leaf 4374801) (leaf 757673105447744466510940487698)) (.fork (leaf 46732801122309) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509502063450554376) (leaf 72018481422339)) (leaf 114912724066449)) (.fork (leaf 34636696870935) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 55450203) (leaf 70927023808625)) (.fork (leaf 871577492225609516479488393248) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 56515293)) (leaf 671)) (.fork (leaf 70927023825015) (leaf 58384719))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 4358465)) (.fork (leaf 645) (leaf 66528037642341))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 69827109511223)) (leaf 111610833232003)) (.fork (leaf 45636067449) (leaf 54319569))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4227441)) (.fork (leaf 4309317) (leaf 26)))) (.fork (.fork (.fork (leaf 4506029) (leaf 58384669)) (.fork (leaf 583) (leaf 4465183))) (.fork (.fork (leaf 42334217707533) (leaf 136904835899593)) (.fork (leaf 57088803) (leaf 1178586625400023222798062420060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 58219437)) (leaf 4587989)) (.fork (leaf 70927023349823) (leaf 4587979))) (.fork (.fork (leaf 470893077275) (leaf 110510650499207)) (.fork (leaf 4497955) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 54843921)) (leaf 1148876064014398190837610709072)) (.fork (leaf 66527500738601) (leaf 43354087511))) (.fork (.fork (leaf 55531042021381) (leaf 62128917192783)) (.fork (leaf 68726792233005) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 88521357615247)) (leaf 4210999)) (.fork (leaf 44) (leaf 4440469))) (.fork (.fork (leaf 56367819) (leaf 114912858317003)) (.fork (leaf 35737953558581) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 106115288703129)) (leaf 53582199)) (.fork (leaf 4260169) (leaf 112706183602245))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 42414448713)) (.fork (leaf 4497955) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 64328745918563)) (leaf 45631544647683)) (.fork (leaf 68725718556701) (leaf 97318524526737))) (.fork (.fork (leaf 4325757) (leaf 4506063)) (.fork (leaf 4432411) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 62129856897071)) (leaf 85218258313243)) (.fork (leaf 4325697) (leaf 47782756376))) (.fork (.fork (leaf 4440533) (leaf 136903761928345)) (.fork (leaf 62129453998121) (leaf 57990033))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 643)) (leaf 85214231765019)) (.fork (leaf 4407767) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 4440523) (leaf 139103053717709)) (.fork (leaf 940910596906454227163330347068) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 4571533) (leaf 4555257)) (leaf 54680061)) (.fork (leaf 4211023) (leaf 62127843434569))) (.fork (.fork (leaf 51407077454) (leaf 478410187567)) (.fork (leaf 53332690001951) (leaf 454113813233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 30239724216359)) (leaf 1138976170883411369896697167948)) (.fork (leaf 457201197817) (leaf 95110776053773))) (.fork (.fork (leaf 4563499) (leaf 35737416605713)) (.fork (leaf 101716973494325) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 437468783299)) (leaf 4571537)) (.fork (leaf 132503030833297) (leaf 51132995575837))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 66524279119913)) (.fork (leaf 53331750395977) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 46173003905)) (leaf 62128917192777)) (.fork (leaf 1079557465668652625655670014100) (leaf 4334095))) (.fork (.fork (leaf 96214717030447) (leaf 742796666782183246296282071052)) (.fork (leaf 86322065793051) (leaf 4473305)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 138003542139035)) (leaf 1129071441495734758279361364040)) (.fork (leaf 53332287348809) (leaf 70926084087873))) (.fork (.fork (leaf 4276601) (leaf 4571545)) (.fork (leaf 1247920940039705215139034103928) (leaf 70926084087889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 125908377215173)) (leaf 4522491)) (.fork (leaf 464852542219) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 43488321625)) (.fork (leaf 1059748007188411278803332268172) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 931005867666333557036501762104)) (leaf 473980461859)) (.fork (leaf 631) (leaf 50467438656))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 58384695)) (.fork (leaf 4506061) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 99509896421429)) (leaf 99513654485013)) (.fork (leaf 58022805) (leaf 125906229502117))) (.fork (.fork (leaf 122) (leaf 141304358969537)) (.fork (leaf 139103053652125) (leaf 4358523)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4325655)) (.fork (leaf 4538827) (leaf 53689057392))) (.fork (.fork (leaf 4358513) (leaf 112711552966797)) (.fork (leaf 45501833335) (leaf 4292891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 445120127705)) (leaf 4555181)) (.fork (leaf 673482905652448238364382035976) (leaf 134702322065461))) (.fork (.fork (leaf 4506097) (leaf 24740957888517)) (.fork (leaf 55073325) (leaf 140202699579599)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4374849)) (leaf 42336097181701)) (.fork (leaf 693292364427837485998026178580) (leaf 55810695))) (.fork (.fork (leaf 4571585) (leaf 4342113)) (.fork (leaf 35737416605737) (leaf 53332690001999))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 121510330736797)) (leaf 454248047345)) (.fork (leaf 1247920940039705221736103870584) (leaf 51272843340))) (.fork (.fork (leaf 4309357) (leaf 38655893521)) (.fork (leaf 455456154355) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 85218258296859)) (leaf 1084509830362490931463398277174)) (.fork (leaf 76425118900227) (leaf 4407687))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 66528037642343)) (.fork (leaf 68725718556749) (leaf 1267728283084220674327277469824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4522395)) (leaf 4292939)) (.fork (leaf 57662313) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4489723) (leaf 5218911)) (.fork (leaf 37934560485379) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 119311441666201)) (leaf 4210991)) (.fork (leaf 464449839883) (leaf 140203907735759))) (.fork (.fork (leaf 4489613) (leaf 4555265)) (.fork (leaf 4227353) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4555261)) (leaf 96214716899343)) (.fork (leaf 66526426865689) (leaf 120406925860891))) (.fork (.fork (leaf 65427854778423) (leaf 5021748)) (.fork (leaf 114912858284177) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 140204577906811)) (leaf 125909315919971)) (.fork (leaf 53959077) (leaf 96216999387271))) (.fork (.fork (leaf 4276503) (leaf 931005867666333557036501631032)) (.fork (leaf 134705812644067) (leaf 114912724066501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4571575)) (leaf 35737953542169)) (.fork (leaf 4391295) (leaf 4424081))) (.fork (.fork (leaf 28039358603267) (leaf 851768033450220264447797690392)) (.fork (leaf 4555201) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 118207768879239)) (leaf 4596271)) (.fork (leaf 88521223381137) (leaf 472235418401))) (.fork (.fork (leaf 4407791) (leaf 55777923)) (.fork (leaf 54303183) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 106115557138605)) (leaf 114912858317001)) (.fork (leaf 50601672770) (leaf 84122371432583))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 1247920940039705221737177612408)) (.fork (leaf 69826572574767) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 473711993635)) (leaf 136903762026697)) (.fork (leaf 100617059360903) (leaf 26941189365801))) (.fork (.fork (leaf 54663675) (leaf 80823165411331)) (.fork (leaf 54876693) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 97318389293101)) (leaf 58384685)) (.fork (leaf 140203907735727) (leaf 463107498759))) (.fork (.fork (leaf 42145980485) (leaf 55827081)) (.fork (leaf 35738356211759) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 54499815)) (leaf 53331750412365)) (.fork (leaf 52212482138) (leaf 4243797))) (.fork (.fork (leaf 31339772813353) (leaf 4374825)) (.fork (leaf 53778831) (leaf 118209782145159))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 57629541)) (leaf 56628003282983)) (.fork (leaf 443643552467) (leaf 62127843418185))) (.fork (.fork (leaf 4424185) (leaf 467805692693)) (.fork (leaf 24740152582149) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 4538837) (leaf 4309293)) (.fork (leaf 83022322917507) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 623) (leaf 871577492225609515379708264480)) (.fork (leaf 70926620958785) (leaf 62126769446957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 96211495673871)) (leaf 62129454227497)) (.fork (leaf 444985893593) (leaf 4456897))) (.fork (.fork (leaf 136903762026649) (leaf 121510062301261)) (.fork (leaf 130) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 836910939368709853920291733522)) (leaf 58384743)) (.fork (leaf 641) (leaf 29140078338053))) (.fork (.fork (leaf 4538769) (leaf 4522493)) (.fork (leaf 139100905971885) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 62125695688749)) (leaf 4342043)) (.fork (leaf 140204578660475) (leaf 24740957921293))) (.fork (.fork (leaf 106115691307167) (leaf 57731139264581)) (.fork (leaf 4342093) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 33538661785629)) (leaf 4456945)) (.fork (leaf 105015642808479) (leaf 4342021))) (.fork (.fork (leaf 120407060602907) (leaf 4243789)) (.fork (leaf 1015176725534081272640691126410) (leaf 61029808201775))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1247920940039705221737177874552)) (leaf 4260161)) (.fork (leaf 1168683104938148213610415063128) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 56630687899719) (leaf 476799378221)) (.fork (leaf 136905372803273) (leaf 141303419314385)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 132507057823917)) (leaf 136901614280857)) (.fork (leaf 58384693) (leaf 54893079))) (.fork (.fork (leaf 4587973) (leaf 56711925)) (.fork (leaf 457066963705) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 53762445)) (leaf 55958169)) (.fork (leaf 56187573) (leaf 56335047))) (.fork (.fork (leaf 59930162520133) (leaf 53002939)) (.fork (leaf 1119166712108040132263515553860) (leaf 4473337)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 132505178595473)) (.fork (leaf 473577759523) (leaf 475188568873))) (.fork (.fork (leaf 4473317) (leaf 66526963769431)) (.fork (leaf 965653078595662189055595044870) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 577)) (leaf 53332555767885)) (.fork (leaf 55528894341157) (leaf 64327672045637))) (.fork (.fork (leaf 4260137) (leaf 4243739)) (.fork (leaf 138003407855771) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4292941)) (leaf 103915996749877)) (.fork (leaf 4432411) (leaf 99513654517813))) (.fork (.fork (leaf 70926889525313) (leaf 4424141)) (.fork (leaf 58186665) (leaf 35738356146207))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 443777786579)) (leaf 58383297)) (.fork (leaf 4456839) (leaf 57252663))) (.fork (.fork (leaf 106115288719541) (leaf 130307497681093)) (.fork (leaf 4309265) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 56924943)) (leaf 44535523156043)) (.fork (leaf 458543538941) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 130303739125805) (leaf 4227345)) (.fork (leaf 98) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4243781)) (leaf 4358525)) (.fork (leaf 141300197695649) (leaf 58384657))) (.fork (.fork (leaf 4407727) (leaf 440690401997)) (.fork (leaf 4538821) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 127005338427527)) (leaf 4440493)) (.fork (leaf 121509793800269) (leaf 116008879808643))) (.fork (.fork (leaf 88521357598865) (leaf 1158778375661147563935220793428)) (.fork (leaf 827006209981051255601953816590) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 140203907735783)) (leaf 4571547)) (.fork (leaf 97318524477487) (leaf 96210421866511))) (.fork (.fork (leaf 139105067229307) (leaf 4456919)) (.fork (leaf 114912724033613) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 56630151028807)) (.fork (leaf 88521223397517) (leaf 43433863553039))) (.fork (.fork (leaf 62125695672361) (leaf 1030033819615609698666218192928)) (.fork (leaf 1143928535060736335292688089166) (leaf 4292973))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28d458cc27b06712c5e5888682962b085413d83390786134c3da4b13880a14bc1d64b11918217aa51aca3502b128de51b8092961f1d445264a4b814a292a524c7bf14912c36047885a961716241394b098dca0fea583c0e70f392c1625981a496070cd400e4b0185c61d3257fc47102c12bf640c853a95f708743454af98766028a57bc86b0b312bd6147870295e710540804af1869200ba577c8990b952bb615d872895d7112409b4ae98fde1422573c1f70ca92b961bc806c95c712840c94ae191b2181256fc2f30ead2b7640f854695b708b434e4a4188f2290256cc16914812b5e40e8a4095ab15045204ad384462902568c69514812b3e2f084fc959b17840f44acb8bc20dba564ca41071e1562563ca41011615624f2c9e514812b162578a40958700645204ac19196290255fc2e114812af63a58a409577057c5204ab984b62902521ca410d86290a55bca41093e290a55aca410322290a559ca410636290a558ca410c06290a557ca4105e2290a556ca410cf61562555c5e100cd2aa64208a40954f15845204aa584b22902551c5e111a12a862f08032953f0d345214a9d806a290a54dc89d14852a662e68a42952f0b045214a959486007c125494d929a290a549ca430bf2092a548c86d14852a3e2cd8a42951b0a445214a8b8e0a290a544c41714852a1e0818a42950b1ef45214a838992290a540c1b7148529fe1a58a4294fb29043038a4294f7290417a8a4294f31d645214a77948611ec5204a7594861a7c5204a7394820f245214a71948602dc5204a6f948621ec5204a6d948616a45204a6b948622945204a699486087c1254a6794861a3c12549299252290a532ca43047a2902531c3d31485298605e8a4294bf220c5214a5d8552290a52dc715148529662f0819a94a71bf412b4a39947212ec1464a578db6290c4a68949009527f63da85af090229544fe84d30786295c51c89fd13f2294415b83d1051a0c0425d8227021604f45294a5784f60ce41464a538aee294a52ac9f90a261b34529c9570685294651a88c1130225fc10a81590bd628ea527ca35118208540ac85eb147d29362ce8a4b8372292647988f11326265421688850ade0af432c4a4784f60ce41e14a458aa224441214a41908a2902521c567148319c41c94a3f943e288c51ec3ad12fa1a0a51dc3ad143a1a0a51cc863146f202c51ac8c105b128ce2328490946320342484a2f87461242516c029092128ae2de8490945307842484a27892220d40bd4a258922093c0bd4a2389220f840bd4a2189221ddc0bd4a1f892205fc0bd4a1d89220c440bd4a1b89220f0435a4a19892202b435a4a17892221d435a4a158922168435a4a1389c21562508c1cd0ab1283e31a8558941b0d642ac4a0b808a1562504c8af0ab1281e39386b4940b157c35a4a038d7a1ad2500c3e70d6927fe30a86b493fb1ad43b483de93f71ad435683de93f31ad444483de93ef1ad42da83de93eb1ad438c83de93e712440ca80c693e3124418f80c693df124400880c693db124446d80c693d71ad435c830e93d31ad41f1830e93cf1ad43bf830e93cb215c2ac49e3853615624f0c70d0ab1277e0e0855893bb18ac2ac49db86a615624ecc33b0ab1275e2ac8027049527562ac84390495274e2ac81df0495274603b80c6939f212c06349cd8aea031a4e5c325018d272630680c6938f0bfc06349c58ec6031a4e1c3cf018d270606382a50ee526fe06384290ee526f606384e30ee526ee06381cf0ee526e6063835b0ee526de06380470ee526d606388b10ee526ce06386bf061d26c606383e9061d26be0638785061d26b62fd855893570b942ac49a98e9e15624d3c30f08e6031a4d2c30f02c6031a4d1c30f0a7a031a4d0c0d5061d267e3c5830e933b2374187499b8c120c3a4ccc2f7061d265e18780410001265618785d70001264e18782c7000126460d6817a931f17040bd498d856605ea4c5c05b02f52626129817a930f05ec4738490930b05ec30e849093070c240bd498182f60914248497f82f62234248497d82f61c7c248497b8716092a4bcc081049525de2c1824a92eb09b412549738dba092a4b8c37107bd25be02f83de92db20f41ef496b87ca0f7a4b4c0cd07bd259e3c083de92cb12641ef496382de0f7a4b0c82b07bd257e2a783de92bb09041ef495b87be1f5435a495987be139c35a495787be0e4435a495582f604343b9495382f61f143b9495182f613543b9494f82f6070c3b9494d919e092a4a5c143049525263fb824a928f146c125494583fe092a4a1c663049525061c3824a927f213c125493d8afa092a49dc269049524e636b824a926f092c02b8558926b092c41b85589267156c1254931849609442ac492f849612542ac492d849606042ac492b8496186c2ac49298772092a493c8230ee524962a48772924708cc3b949218d461dca48fc7730cce031a48ec77300fe031a48dc77310a6031a48cc5810ee5245e3b980e3018d24563b984ab018d244e3b988c7018d24463b9846b018d243e3b9842b000124363b981170001242e3b987d30001242612582b90ab1241e09a824a920b1fb412549038a0e092a480c1f3049523fe327824a91fb0ddc12548fb800201a43b948f9864e000247bc013000123d600084bd061d23ce0008369061d23c60008055061d23be0008833061d) (ReplayFast.packedGroup 6 0x308e4848b0714222ab44f689f318462ccc43886f3099e17b401c4c4793c21d1c5838a1112b22b5c0a08b10967315bc4788b3896f71abc38d836316f5311600b8c4184de28d60a58ba983a2293e52780bb06022ea413d8a3507e631042894b5b96b61e0a621c30107a12d963c18b6516392c562ee8089095a294e2378c038b2e30f661e8375180529560998c3f987e295458a8a5298832c5415b4c3f93d6295261ec347132e095a61dc99704ad30e657282750fe130de49c892910362a042764c359616091a619ca9b04ce1162618c563060d30be498892f024a014c5338b5314e6296258ac98112fe2c52522cae50fe1292e5258242970b2a4c074893b03a92c460908b11170a0b0a587cb0b08b2259c2f34c01980205c41fe8475161e21bc2a88a4912221aac2d18242963b05c44df89bb07fa2c745878a44985b0d5c1f84c2b92762a4c3a283570d9207545f7cbef07012d660688b5898532c2c53b8a73117526ce57b87791365309e4d58a0d13c616e40b982c316ea063a612c91b038d308e4f689f30e112ff644a8bfc984325544a78977090e113260fc89b0a19307643286411265306e21883a10e2e012a60cc4f10861305e21884f10e2d305638988b2982719bc3cd4c119252076251bca370519303e2068a730b252cce4ec87091666101a52ac51307e60c0405d81d1029609bc00b85370f721bf434382570bea29541fc84810a4a16bc1ae4b15962a2fcc58b4c0d8cb60d7a605c4c503e12dae5b5852898132bbc454899d09b52d4e4948b52980f24a40d88a8f03b12c46556855d00c92c664ba832d01ad29465288b19051928f60288a750e7528d65128a21042a28d45888a3c980b2b7407f873696cb03445b24c0396b61e0a600ca4b08ea0ff40b84bff87b62ad44174bfb95d22a4c5fd4bfd8cee0fc25fdca8909d12fe63f586ba97ef08542c64bf5853e238c4ff4b7b82a2217a4fec30b0edd294e15b8a4f03a2052c13780170a6e1ee4529868713fa2dea5f9ca1d1446291e1d68a4705192fc61af8bef8cb60aaa5a6cb4d0edd2fb657489e508a601f411b848511422fae5a5800697d30ff458785509753255c5d44be789e209324f5c7b5144e134c4f583c297030f5c5c0830297cb1a1c07e4be38656027a4f5ca2513d625f4341828d16222f8619c821504f52f7e4bb88ab16b92f7634b88ab0df52f6e54f88e897b310141cf852f0e8228f25ebcaf103952f5633780e497a709f4002898297a31e3c2404bcf947e0f0c26987b49787115c4f68bc2979b15745a74bcb95f223a25e4c8d701612f1e23e8186978b111c35d4bb7960e171c5db4bc393e627bc4ef854d01da0e6414f859f037a275c3fe803897832c2433c4bbf8a4a1b840f54b8997121ed25dec7830d8212225ddc099075a28d42c64b4f95a617cc5a74bb98ca22ae25dbc53316812dce29283f90bea086c030809b1192191c3a4879b10062dcc09684c104aa0f2c05389d6976b130418580a6976710143418bb18e820e7a51fc45f042a09ec3008339080a0a341cf852f0e8228fa5d4c3f316be144c1a189f717512e9e58a851307e60c042d783d109020adc3c78ba70cbd275e20d89d702092d6e24e8b5a96b305d45ac4a399472150a526c20f1499293e527823a96bf2d7c2bb4ba197421eaa5d7c87711ae0a325d6c257098a19325d5ca1514320ac25d4c28d0f6a0ce45c44ba79442289c1d6828d0f6a14bc314840511ae21da5d2c749075d2e165c28648974711443704ba18d061d0433e4b9f87da149c0da4b9d861616b251dc405073e14bc3a08a3a969f2ab45a74b9b95e218ca5c8c83b17212e3618588509547268c5514b15962a0a3450f87b509a62e341d64b998d2e1bea5cbc2770bf92e56096806108a2086c1fc85f493d7289c4f5828c972711441fc4b91955a29043a38b4e96ef17d45bb4b8f846221f25c6c52f078610143004b8b8c52197a5c4c3c309a52cd659a882c970f2b243d74b858de6133a5c1c32b04d52e0608e804d100d2dfe44088b2949f237c1318b5f827a2d7c1138a39804a28e4527827a96e7026c3a48b730f352df62fa868696db2db42944b7b8bea0d745bcc52507f12dde10d8060946f0ce451b809896eb20843854b738a4a200c1fc812d0bea290c10d825500c12dc623e85da9487224c52185be96df1abc38d4b6d809a1e0c08e86c109120f5a5b5c3d7023a01325b4c32b027d27ae51083ad148f1ed451a8a4709a526ce4d989eb13e228640c14b6781b220a25b2c82d16c719cc06084eb116d2d86366848096bf042c3da4b4f80ca22a45a7864896bb2c1c1f84b5b8aa62d6644581d70bc60e5c5264b57825a018440183af0f361d225aaca67150e2d4e45c896b09d92d4623b8a8709d92d3e37982a2969327744d589f313da2d2259fc341167d2d3618587c2969710740834b3193562cc25a4c5b9099a2ca40b94b4784122d163c181890d821daa5a1c98506d52d063c6892f04c12cfe18680c500a225b40414b3d91fa2b7416a8206967719cc3c188b701a213ac41680c09673264c2164b3789961a341214b3581a21e0a599c8210d212cc62dc8172965f1bcc4384b2d86560e62595c821062d2ca643886f311c92c9e23e849a964b0a8c591c6f303552c862d6830b00192c7e43784ca963b292c23a83fd02e129360b887a302ca293258dc3ad051a)) (q (ReplayFast.packedGroup 6 0x107425a8aa29b8f242424b80eb15452aae53286f30c962aaa6e2ca650a062aaa6e1c9090f422a8a4f3c909034e2a8a567caeb13ce2b3a565caeb13ce2b2a566caeb13ce2b326e0c9370cb6051c3354dbf926e1ffc3354dbd926e080c3354c6b92b2046c3f48c6a9b77256420e850118d536e64ac830b03de31aa6dbc9590de619246354db592b204c46354a558f06062452a85630c312d663c18b59031130c63c18a5518612dbe1818b6f06c61152526c303149a03042754b9782e22e5c2a84be997d205c25bdcb7b02e136ce0b8827705cd2d6e0b883fd08e92f9612186ab0a7e1062524c2430d561a345244bc9851a2f2437d4be197c20a32621c28d05de0a625afc343056e2d7c6214b6196c20d0a5b3cb6706852f5615b83f318852dfe5bf82b6962b2c5415382b6974704b40f58ba917452e4e0968ba9172528d651a858503d5294e0f58bd514a5310612b864718820cc45f24c4584ae0184622881501f9302e12b86bb18162d6a5bec25716fa03f26d8c0210aa136be1d680990a5e1bba5d0cba107592ec604c868317621bba5fbcbf70131293e52784e5088536b631b8442989b191c0308c41189936ae32388c90135300e60182df0c8d2e960308ba5187928e63da86fb1472134a5c5cb8b0f6930fe3da803b00f12f1661f8bc49267196c27b893294b3196c1fa8a589b53196c1b94da78cb60e026d2c65b006d368e32d88ac9b43196c38e4a7989e20c7453c4d9f89e2036c52c4d9d89e2076a6cdc4f11145366627885549b2f13c40314d9589e208626c9c4f103cd2ee608d8bb893b3046c20389d89b23046c2d34d8f823623aa6c6c11b1179362e08d88009b13046c29c49ff883a06344ff4d87883a03cc4ec4d85883a148a6c1c41d0055360620e83b49aff10741dd4ca7861615b46534d7d86161d6a6bdc0bf0f1229e248cc0bf0e662462612c0bf054230926bcc0bf04ca29626bbc0bf110d35d605f85b69ae702fc0e9498390b21dec4c14d7190b21f7c4994b4390b210fc5a14d6f90b207ea6b6c859024535ae42c85b29ad321641564ab9892e07d455c4d67892e1bc44ec49c3892e11fc4e14d65892e0df46534d63892e1bb26b0c497102d28a619584f51451357e19586a91385357619586c7194d356e195845c9ab30cac0cb4d57865603226aac32b104931c62c8828518e131d62c882f918e9354e2c88201123135462c882ea9a9f16443e84d4d8b220db26a5c591089535262c884a69a8f13e418a89829a8b13e40078a789a8713e428f89189a8313e40f28b429a7f13e43e68c249a7b13e43c88a589a7713e435b4d3989f2173a69bc4f9022934d627c883e9a671aac1db8418983f1aac4378a48967322142d88c1f167134c637987dd145134be379800b13fd34b63798843157134ae37984bf13b134a637982391385349e379872a9a4b1bcc0b54d238de61712690c21718e1347e1d28c709a3b23b46384d1b8e4a2d0a68cc7e31685345e0958b429a2b188c5a14d138196260a688c1851305328e15a8ca29a1f123c6514d0d855e29e2685c1e31265342621b89329a0f0c8463a4d0582223092681c423184934063878c2499ff13646124cfd89e6309267dc7fb123133e6227891899ef1b3c52c4cf580a62962679c127145133c621d8a2899df1eb44ec4ced82da270a675c827138533a60388ca699cf097c6534ce58eaa21da671c199105133863a4809a949b22dc5264bcd95de25645088bcc99bf2b8407c4c33961630ca66ecadd040d2c665838b1897b72be45ed4cdb95fa1a8266ccb071141335e583862699ab2c1c2e84cd3960e0d42668cb0d0389333e57983fe999b2bcc3744ccb95e61e92664cae110d1331e57e822e998b2bf428b4cc395ba1cda572cae50f75330657281b2997f2b942634cbd9616116265dcaf9087932e658586b0996f2be43914cb595f204a2659caf9056132c6570808695f72bec3ca4caf95f6037a656caef06a932ae57781c899532bbc0214ca791ea0fba652cb0b1175328e4ad864499432c2c2ab4c9f9616030a64ecae101f1326e570828699332be40be4c9796160b4a64acb0b0bcd324e577808299232bbc1c64c8f95de2152646caef0409322e57983be99132c1c06b4c87960e128a642cb0d0f8d320e56e820699032bd42454c7f95de148263ecaef0cd931ee58386c898f325643b34c7795ba201263ac91d0eb931ce56e814c98e3261c37b4c6f95e602aa636caf30d2531ae556806498d32bbc3174c67960e00e2632cadd02e5315e5498c5698c727b457f87f2970b2ba45c24c6192862d4a612c94d18492ede1648bb696ab250c5aa4bab95f22eaa52bcae914ad290e57c8a4297ff2c2c5ff4aab935e2aaa52cca6714b12d0e54a8b42947b2c2c51e4c0f95c2303a62fcaf90eea29dc2494b41960e2d0259ec94b1679301e49c8477180d317658382c298b704b4401879a98b310742954c5795d2012c10584e898ab2c0c36f4c5395ca1c02628cae5082130ee5b2864d098a30ea627c30b0d113136198821a98971e7c49d8bfa9893110c3cd86370cdd2cce06e80f896232bcc0764c23988e27840908747160e15745088959184601f45888ab517d9308e50889e1121227946118b33160e27e448287c11892269c57887dd0e421bcc08d84cf05f600e42a686a4989327dc5144b3393ee167c19584f51451) (q (ReplayFast.packedGroup 6 0x2d045898469143a2eca775c3a710263b5c6b78c889dd3169454b88c51a813b9e6d38d1698eb217463a4e4b997e392a772c93909863042771cc5b19c13b864828d089dbf2a346e74edd813a194c0898c8a9db7354449e863118da2c643628bd29db301ec64e4d0394b2340a76bc469065a2f4a76ac46906ae3222769cd6f0c713b4653880e901ea30744c58bd298db1bfc3188c6c9d9f241c49d8dd51ba629d453980e9184a33fc5e98d1b92f6346a766c639116a35ac69f8a731ba92d0e2a2890714ea29cc5a18d009d972a246e54ec984ba18c404e8c6c9477117c0cf874514753b1e0cf874517a53b161338e309c3b25ec70e491797c20b7425489169d872f840a0807d1cfd3b065f0857b0a3239fa75fc6c5162d3a6e5bc8e9b19c13a3674689d69d7b282c6cccad11bd12bde5cd8af71b32109a75dc7871b593ae601f8d3298ef1bfc63b4eb78b4a25ec4628a971a293ac67588b449d3f241c74f4eb59c5a025c6e54eb39b96203c6614eb1986e2e02757c93d1d5b03fc6614eab816a25d468a4b2996523192754c469065a39ba753c07d02820b145dd4ea5823235ac2c388cd0bee15942d28bd29d4724ec5448dd49d43183c6e44933941a24ca74fca610d3633f274ec41f179525464a8894f03453a6e5df840116ed3a6652d8e789d2f08dc6694e9594ba3a4e48289f89d2339345b54e8f821226f2746c59f165a33325dacbb5148527664ec86909d1729cc67a4e8988d20cb43cb8e089d0f25dc5ae4e85878e2a7c68a4e839baa25045de8b809ceb22445128a211ce239d2740ca2514422f8473fc97d163539f65cb8911166d2eee5dd8bf712fb25f458b4e7b91a62f9469989111b6139e64838e7790f233f273ace751276374a73ace71112224ec0748dd5162e29d45398b13016a33f44988d149ce724ec3cf8dd29ce312a416e8e6f962e2c4a736c125183239ac38b8dd4964b2c946554e6b88be12a416e8a3a9cd300247104e679b662ef45b54e6584ba18c46454e63927a398607f8c7693f3121c67a4e1b93f2386a72fc95716c139766648e5b9b2a1c5a72cca1100ba36ea72bca8d1bb52fce5f98512929325144a48e4d170139562298dc897fb144c5c48a3f0ee2282451c893f17f9394e4fb8e449ca3244c48a8b971495393e19b8dcc9c9b2f145de4e4b94d6286c1858229016539265108cea9c8f327c5a68c5c9c8b16bc4ab8b5f16c227ac2894e4385262c5a6e0c9df0a9a319a499c54d19b12d5e5d28c130b5e2dfc1ae8c3b16f22dda5cacb5b17d226d45254ba99752062c3098b94987b30f4004848716ad39065d68c0b1c822cd45b14e4196b623f47208e0b11fa299c5498a5f126618e445a8d6b1a7e374c07480f51ae2262c4c1493394be23f45338a931986320c40786f51ba60aac2178a59126634fc4b1898b0bd23702720ca4b136a2fa43cf80ff1ba60aac6068cc29c1b36cc7064e3f950e373a71ecc0d1c77373c71cc67f198538de6068cc29c6b316c5d24e338aca0cca718ca89193938be661867f1c5b2a1c6e74b379b662cda715cb7919c236ac7158e2118b538ae5bc8ce11b56002462d4e279b66389a714cbe916b624445254e279492307c4888b96962b305458a8c1319c230ea712c7b31bc9388e45585c718f52d0e2a28b429c4324145318cf497b3117c5ec4e1f966a2d8a70dcb8b1c353876448845f1aee2c4c5fb8015152e346a70dc95716cd386637c8afa9c2f35bc1a74e1599ca2e2a709c9f717162d9a672cdf5130225fc6728baf143e288c5d04bfd91562ff2708cdb3122a244c7064e0f92aa253c6fc8daa9c1b307c52489b5172d382e48a8be9122626d45ad8a4a9bfb265c5d64b39932e34ba48bc917163526f64898a4b122a265c5be8b970a0a2db2700c915183e2e5c4cb8b6b16fa38026ffc98112fe38265fb8bbb122f287458b4df79bee2e5a701ce03122e24544898e091bfe245c48989bd136a06fc2688b39178a37f459b4dff8b4608946d88b371c0d382670189151226382470188d3122e244c4de89b502122f9459c4e099c0a307c6188917122a26dc7048b6b177a2f140578b7b1bfe2ce2704c915172d381e4ca8b389c0b36c45244e0398622dea700c505177937fe6d88d329bfb2db46d94dfb98be2e4a6fcc13b12621fd26fbcdb3136a2cda6d1c579129e2544258858704e235b46d18a3d12da31fa6fac98112fe117c51d4df3922a245c59c8b97163d2cfe5778b3e97f72b744a38bfb17e21cda5a7caef12b22d3a5c8c95914122e426f8ca9315d20cdc2744bfd960e25dc5fe4bed960e277c5f64b4995ba28345a44def94d613c431685d2970f261408d8867170d37b653580bf0f92174a6f5ca1b06560f140594c7994d6164401e85d294d329a427c861118f137a64c286f308122e1a6f3ca1b0de61a640594de594d205e463c4de3930a0a045c34de1930a02545c34ddf930a163c5c34c33952230ca610c677120a30825a8c92912822d425e0ca171781377650b8b0902ad376e49483649bb324a431d4dd795d6033a5cdc95517352f5e4aa8bd692172b7c485877c9bab2a4c574804a9ba72a4c57483609ba324a445c4dcf925213b26e6ca9315d207526e5ca9315d213a26e4cae913ca1212578cb0506452cc64f18add166127a64f48af113e61a92487c9e915e227cc11a4af795ee243c4474aa39212) (ReplayFast.packedGroup 6 0x26ac52e8c13182a32740ee88130a6a1a046b48a591e2a2bac3098c5b16722d9c5088a410376029c6dc8b031e0a2e02657cb1f1be6244c4888bbd16fe2dac4df8b969e0b24e46e84b39944228945ec8a27175e2e2a681c6e7120626ac4ee8a5d0866142c632861711ca2cbc68189d714222bac59c8d3d1e0a1a0456f8c0e96e7289c4f989f113de27b44268b72936f16bc1ae8b7916fa14147848ce11826274c4db8bf9195e396c49d8a89137626fc58e8a4b177a2dac5cb8c4b055636845a98b809cb72dfc7058bbd109a32145c04caf8b5e0d745bc8b7d1e12338460989d3136e2fe449d8a891e72141452e8c0316ee32bc4dd89bf13da27bc4f889f3144e292c5de8b6b16e6396c5cb4caf96fe382c5de8b63170232bc28586e7135627747978b69168a2b7c41c82d71e6236b2657ce31195e204a71bca1100ba18926d7c50b13561edc7984bb188be26044bf8bb1143a36ba6f9ce3d16fe24545de8b6b1bed38f64dd8b6d166d32be6b48b52936f3ce42d7835d16f226dc08480af137926de6018f390b5e0d745bc8b7d0a0a3c246708c1316fe26ec4df8b1d14962ef45b58b97136e0d745bc8b7d0a0a2ef458e8a2713e627c44f789ed14ba33846098afd16e60ca43698dad18b632bc7998b80936f2e0452e8939151a337c4098d6916a5321652e8939151a32744098d6916a532ae2ae8caa95e33cd46078b4515be09e465f4caf8dce2c745b18a25144227c44f789dd168a2d1c16b8abb0f6e32bc57883b10c1e15fc2108cbf1b922bec13c899d16923212578ca2713e227b45918d2f00ba290a657c7b707520e7457d8cbf1b120e225b9cafd0dce26ac4ee8ce118260d745bc8b770a1610cc6328b730c2e2394006874317062cbc5ce8dad099a1be45088caf1952281c59c4f398b5e0d745bc8b7d0a0a3ce45de8f0919c2304c4898b7f163a24445b589bf172e2c7c7038d4d17013ce62d7835d16f22df42828f0919c2304c79c8b7f06ba2de45be8505177a2dac7058af117013ace49d863f11223aca6fbcdf7163d2bc65788a8d127229741ae89b7136a2cdc70388fd1c7a213464e49b7951a24e452e8b79137a26dc6f988fd109a38f464e4af1951a24e448a8af1136a2cdc70388fd1c7a23f45468a5d11de332464e88391c6e047c69a8f431a792bc65468939122a0d745bc89bd136e37cc47e8e3d11fa2a3452e88ef1992327441c8e37023e34d47a18d3c971b2a3449c812516a538f640985351ad238f27a1c0dd12ae375a79cca5d15c23384609835d16f226ec4df89ef13e22c745258bbd16d62e045cb8b3712722a347038f3f11fa18e445a80491ad234f46ca8f3919be33245bb8afd10722b7c7a18dad171a38624e9cef916fe2cec58e4d599b2a38c27a1c7a911a939962c58e649e7f24f447e80ff19853ab649e88fd1d593c267848f431e7d3ad652d884d1c612da649d8a891cba332404b88131ad2373a7a1cbad166a2d8c5ad8b1f1e86381c7938993072a296c4898c03149a24e45468b69175a2cd45b18b5b163e3d0c70381091e4d2da66058f2f16b20b3c1a282d716d22d5c4268e31102635a46b58eb496d326ac4ee84330a16319430b88e516d235546ac8f051e3e2cbc4f48d0313a6284450685151a5e288c5784d0392061f042668aeb15fe340a782c8bf1e092c865908caa9e872eb459a8a4d1a9b24f44818a6714b625345468d4d186e047c6b48d351a7e34f431c881319863ca464e86f50eda3d0c60e4d4d951a24f448188ef14b624447a08cc30cfe373c3eb8d691a9a204c79e4f4392c6375a7a0ca5b1222177c0248d4d1b2a3cf279fcbad1e7e26d45258b5b1dee2d8a79fcf091e363cfc7a08f071e8624ec5448c4b055636845a94f4397d22cd45b14f41981602bc70f4f3f9c0e3cfc47e8eaf0c7235a47838a8d18c13cfe5f48b3516c53cf664e8cc91072242a79dcd691026327279bc6251e6e06ea71bc93d186e373c485867f1c6e13ea79cca8d1ba21e6466f4f3788ae27a279aca83090633225fdc0ff0f3e2fea799ca8d186e120c6b4881319913cc621986f918ca329c0064e5b9512312c72d8cde9cbb2a2472e8dca9e43396c7184f099e123c9c6df8f21175a387c78d82971c0d3cbe5438939186e305c6f84f2d962600545fb4f2b942215746354dbf975a3c6678c8c1e9e433c247938bad1e42168c70f4d9792c6262c14e85e91bae365c6df4f2991fe24f439e8c829e4f24445d68f129e4b11dc0168dd898a717246294f2394c63c52790cbad181623f47888f069bcf29ac6f34f1f81f608346ae4e1f9c3e3c0278ecb3b1e013c6e58f8f199c3e2d6a789cb3b17d13c1e59a8a4c9e2f0c1467a4f09975a3c2478b8b3516c63c1c2688f129e2f26d47808ef716c53c561828d3c9e2723fc6058bad1e222cd45264f11927a38bc4078097198638fc60c80489e1f05745d94f0d94fe37c2629c2d718a5384e4ab8e129c5f23f4543893d1b960aac6d08c0d1c5d3c2e5088db69e132eb477d8b3516c606fc783cb5b183d3c161448d5c9e07057458b4f0196b6292a77fcbc9187d3bf65438b809df72eb47038b1f166a2d8c5ad4e0791e6381a77ccb3b1c15300e2d7835d16f2300c6d58c1318762dfc7058b63175a2cd277bcbad166938860048e209deb2efc779c6ff18e53bc614e8cfc9ddf24a40928d090352373a776c45f1632)))) (q (q (ReplayFast.packedGroup 6 0x2eb470f80af181624ec7a382ab1b423c647834f4798962cec5f44bf1855636845a94e2f9c5e2fc46708c130b5e0d745bc8b7d0a0a32bc7038eff127a297c78489071e8e084c2438d3d116a320a7a3c91117d216bc1ae8b7916fa14145de8b631e122e0449e85af06ba2de45bb813919c2304c4e9891316fe14144838f470b5e0d7449e891319c2304c5bf89f113da241c4048c830c7222d46b48e8d186e36245a24f4797f22a1c7978b450b920b5c4938c8319862bd47a34bf19e4e38ba493ca5f120e244c45a89270a8a34fa77fcf091222304c2d7835d16f22df42828caf1c0e2ef45b5891b1c4e2fa46298b809e83047c5a94c53927a297c5338907129a2a346298a8d11de18e47a08d69186d314e661867f0dea373c685cd0b1ea734f408f4e2f9c5e338460985af06ba2de45be8505195e381c7a9893d122a16bc1ae8b7916fa14145de8b6b172e314c60f8f091e9a3bfa7a9ce2f19c2304c2d7835d16f22df42828b7f1376292c5de8b6b172e3d4c6708c130b5e0d745bc8b7d0a0a32bc7038f09120a24f46028ce1182616bc1ae8b7916fa14146578e0716fe2ef458e8b6313e227b478489d3170222d474686391ad2012449e8505120a2fc461b8bf9168a36242438d9f16a53d4e6708c1316fe26ec5258505177a2dac5cb8e2719c2304c2828caf1c0e2dfc5de8b1d127a3cfc31c8d691e322e0277fc9051ea12d9e671865d0fea25dc4bc8af516ce2e4477f4f519012320a7a7ce8d023e2d427a6cce1182616bc1ae8b7916fa14145de8e0b13a62e0431c8d690a0a2ef45b58b7316a22fe2629c5af06ba2de45be8505177a382c49e8c531e12241449e880919053aee61b8f3c98a718e46b48f1917012ac616e84a917a5367e5398d9e9b1317245608ce118b62a9c5bc8b7702721f2c6588149059a2c8c6c48cb315622d1c6294f19951a2d4a717ce2f1e322eb47038ec718162b6c78349278bbe18e46b58c5717a53c4e4938f129d1b24140048a631a792b6e5f88be9166a2d8a779c93d01de3bca763c5a31c3d305e47988f1186e1f5c6b48d530c723ab25f8ca87127a1e7c6e58bf11d5938be5d68f1a9e332eb478c8f391c0e38bc5b18bad166938be5d68be918063c1a557c48714b13c165d68b349a1724f46418cc305fa19fc6858c191b9d300e79f86391ad22a346304f39975a3c6a66ec901042633724d9c97b1a1132ee00a8e6e9aaf239459186171aae32ec4d98cb49e133c246708c131e72274c60185af06ba2de47828b1d16c62df42828caf177a2abc53d8ac1157a2e045fc8b45066e38bc7038c17024a30da60bc6570dce2d2448f8a27144a28846708c13182a338c5ec8c3f179230dc60b8ec70fad3cc65ec87711d52116c7984b6997b21dc42f48ea91e6322ac5a04c1b9502306a5f7c297037e26f2636caf50242115c5cc8c6d177d2d5e0928b549837206c6084aaf9e0a3c246708c130b5e0d745bc8b7d0a0a2ef458e8f3913a6300c5578c1b024a22441128bf9170224ec5438e2d012e372a60dcc130a0a2ef44e9822517f2195c3738b1d17022a4c6098c15144e28845128bd91692338c61f8bc9127e2ebc5c589ab13ba247c4f989ed150e306c543893f123e1b6c6ea8bef16ad306e63288e5165e13345088b67081e37443eb8ec718352abe7828f0919c2304c2d7835d16f22df42828caf13a62abc7828b1d16c628945108f0919c2304c79c85af06ba2de45be8505195e2ef47038b6b17023cc45ec8125186e2d142e482d70c7e23f449e89bf137633845bc8ead1986320c5cb8af516d2292a798cf051e1216bc1ae8b7916fa141479c8f3118052abe5fc8e0711fa2ef458e8f1117012d5e2d7835d15ea17942198bbf16ae18c41d58b409cb72bac67a4b118a9a2c4277ac93d15ea115c77a4f3191fa24f447988f1123e27cc4f789ed19c216bc1ae8b791e6223f449e891f1e96330c72d867f023e130c6ec4f3196ee3cc45578a81186e38ec7a287d71d5a330c6a98adb0dfe297c5df8d3d01f62bac7464aaf963a2d8c5a282d70b922d1c47e893d0b5e0d7409c8f311e8e330c09c82d70b9223f449e89db13e627b4609835d116a35cc0468f4514e634f457589d70442167c5e38d6116e23c7c6e48c53177e2c34557886119622bf44538ebb11992da652f8b6916ee04e47a34f4b8c7235a47a4c477098637627a3c9f313de2b6c37f8bbf01f635940a98ccc9e8b18e46b48b529e6323f449e88f1123e289c6098c1519c616bc1ae8af50242115c6418bbf0bbe18e46a78d6f187e2f5c76d8bc89e7316bc1ae8b791e723c145be89bb137e3cc24ecc9d909993a3e0578e8e9e87327441c8cc89e6314145b68e2696d323f449e863f024a33d46418cc3034219fc6ec4e5b91fa23cc4788eaf1e52350a71dc93d023e22d471d4f059e12338460985af06ba2de45be8505195e3ce44e98b7f06ba2de45be8505177a2dac7088f0506ba2de45be8505177a2dac7088b7916fa14145de8b6b11fa382c5b98bf91e222e02782cb391c0d305e49c8337186e305c6e64b39852e06fc7284bb199ca2ec47098c429e2b2bf4609835d05b612946d68c5b112e340e5538cb096e7168c2688e50936f2df42824f398b5e300c7848ce118263ce44db891316fe2dcc1ae8b7916fa14145de8b1d144e27cc4f68d0316ae3c545468b809e2b2c744f989ed1206) (q (ReplayFast.packedGroup 6 0x24ec5448b3516c633fc7804ef79826338479c8c531c0e04247824c53927a304c6708bad1e12314c6058a931dee297c59a89271c7e300a77bcc1319c23c144da8f011dee2d8a629cf0509a2304c6708f05136a314c7808ef716c5300e59a8a4c96772cec60f4f05982633845d68f071826338479c8f051c0e3c9c5d68e1f1806304c6708f391e0a381c49c8f27175a387c54680af18162fc46258be9166a2d8a601c2971b7d2b6e2d58b4e9e0b304c6708bad1e0e304c6708f27175a387c7828dbf15b6168c6054f05975a3c1c7828b6318062fa2685c14117313bfe77f85af06ba2de45be85051a1633846098caf137a381c4e98df5127604245fc4df59dfe16bc1ae8b7916fa14146858ce1182632bc4de8e07137e2dfc5de8b6b122624746fa85af06ba2de45be8eff1a16338460989d30a0a32bc4de8e07137e2dfc7058bbd16ae2e026fac1bf1c192d5e48e8a8d1ec22d5c5f88f5496af0d745bc8e8f17f13d565468a5d11de3cbc7a18cc91b96242c04b8f550fc938e631c8d6916a526f649e8eff137a342a7a7cad71b6d383e4048c82937b16bc1ae8b7916fa14144df8ce118262dfc5de8b6b1c16274c78489bd1e1216bc1ae8b7916fa14144df8ce118262dfc5de8e0b17022ef45b58913123a383c48e8bee9c1f134470649bd97f22e045cf8913123a2de454389bd1c1a383c6708f4f18b62e7c6098c1502721f2c71c88f916ae2bbc4aa894f120a33946fa8e151c262d9c5aa8c19113d383e5bb8213090e383c1a78d6916a538e65498e3f0c7235a45aa49bd9526297471f8d9300912fbe52e89051012364c0248c829eab35a47aa4d0b9dfe342c5f7893b0212302a5f7cd0b1e123bfc5d68bef166a2d8c5ad8109181626f477c8a8919fd26f60df8c1e99ff297c48288791a0233fc6b58ab11ba92db643c8d0497df3bfc5d689b51e022cd45b14b3b96762d6a75dca5d19e9342e77f8efb127a2eb47848d0b129a297c59a8c5309a2302c4938e3f1499342e77f8bad136a3c0459a8b629c7f241449e8cc30dea19fc5338a871a1638fa493c927150e2932629cbad166a2d8c5ad8c1f175a2cd47848c53149933764bd898907053c3649d8f0c9d8f03ec1068457199932ee5dd8a8b1baa315c65d4eff9dfe3b1c2d7835d16f22df466e8f091d76274c28288910b5e0d745bc8225052e2fbc5fc8b7f12762c745de8b81150e372c3cf8b6d14be39e25b6ca4b16da2e5a66ec5af06ba2de45be85051d8e32bc703893d13a62eb47848ebb0c7e337478485af06ba2de45be85051d8e32bc7038eff13a62eb44de8eba99bb33745bb49bd95de24f44e98505120a049431f85af06ba2de44de893d13a61414092863f1376168c5bf8bf91c162ef45c08e391c7d26f64de8b7f13da27c458e8b63177a2e0461b8e2119862d146c4867f1c7e2fe277fcec713a616bc1ae8b791d763bfc7158b7f1c1626f470085af06ba2de45be8505177a224409280af17f224ec76580971eaa2e02715c5af1d763c24482835d16f22df42828ec713a62eb44f689f1163a26ec5de8b6b1c4e3a545bb8eff173e38ac5c04f1389ae2b546594e2b8dce142c52e812503ba0d7449c8a8d1dbe33d47158ae315d6332464e8f4315be2bf46d68a430df22c8c6734eff93a62eb467085af06ba2de45be8505195e18fc7038eff1e2616bc1ae8b7916fa26ec5bf8e0b1c0214145de8e2f17013c4e5258bbd16d63cfc5cb4e2f927a049478c4ec79d8e304c6708e2f1b7e3c9c5d682971c3d3b1e6098ce11e4e3ce47038bad1c5e36fc7848ebb1d8e302c31f8905112224f47898f0698ef24f40778c769e272a1c6618f131b9538be6098ce11e723aec7178e071e4e3d1a717cc1319c22eb431f8f3f17d22cd45b14ddd950e3a0a75dcebb1bba16bc1ae8b7916fa3c24717891117d22d8c59a8a5f120a21e448982251a7e33fc5fc842f15623b3a75dcddd0b5e0d745bc8b7d0a0a246c4888be9177a2dac71385af06ba2de47848b7d0a0a2ef452f8911120a21e46828b811b2730646ca8d9311de2a3475d4b1193e627bc5884ce3959e36da7a9cf53186d3d062438a5d120a24e45468d3d1e8137766ee8ce11826274c2d7835d16f22df42828e2f19c6089414b8bf91e02292c49d8bbd16d62e5c3cf8f5b1701338e7178ddd19c2304c4e98c1519c616bc1ae8b7916fa1414799897f1302382c67289bd1d1e38045de8c3f1c2627245fc8c4317422ec45c04f339c5e37746708c130b5e0d745bc8b7d0a0a2dfc4dd8a4b177a2dac5cb8e2719c2304c5bf85af06ba2de45be8505177a2c74799893917013cce6708c1316fe16bc1ae8b7916fa14145de8b1d16c627c44f78f331701344e68985a51a35359644b86f91ac92ec649d8a8914ba33846098c1519ca384c7058b631bea1b9c1ae8b79190a3d845f88f2f193a33247a18b771d462d1403d8adf1b5a142c58686db05ae2ec437c8bc91d7a339a557ca5d120a2aba799ca5d0dce3384609835d16f22a346428f3316ee2d1428582d71ec233247a18c9d15be36b470c86f91ebd3d8654688131ad22d4a70ccafd118636b43db8e189ebf35943324c85909a32127aaca891282373a6eece2f1bba3d527aec9770a5a32227adca871b960aac6d08b529bbb2eb414b8e1e940f281c6ee4f599ad633e27abc6e718c93d566df8f471c5d367e5c78ca89e8f) (ReplayFast.packedGroup 6 0x363c4848e751a2a2eec6038cbb1c9a2e0266fcf351e462acc5c8812512722a345a94ab397222c745c08bbd15661412554cb91061a16ec0928b1d144a288453d8ac315762eec603807b17022c3c52a8a6d152e008c1de8c391cdd3c8e60a8c31044a289c5d78b91024a289451089bf1376389c7918ac31bd62dba791cc31137e26ec77f89eb0a262d8452089dd044a389c55c8ab716dd37ae6038bba94d737243688cd2957327945208aad13e227b44e08cb308160cf45e38ab91b9229ac1048dea9a2b11b45628c9e9ceb2dec5c88891137e26ec7138b6b1c9a39d47398e0492132e444488b651d462fe4559cc451d2a310255bcc15144e2ebc5c88125144a28846038bbb08da299455b8ab314122ab464f8621091a2d2c66985ed1a56242472d8dba92bb28945108ea9127e22ac5c8877118762d04644889512ee313265dcb9111222894510893b197535264f989ed13561c2279acc15144e3bfc5d78e8117221dc461d8a2514423cd457a843306ce0f645cc8ea9127e35244b98c871daa32244ae8b170c622c4c51a8d150b4a36aa6a4cc151442289451389eb175e3aa45c887710a2627c44f68b611156290441d8b8b1682290c49b8b031a913cd65c8850b1dfe27ac2898b251076255c5b04d499b761ec25e7cb1f137e26ec73e4b91982a289c5128a2117b22eba712c97315323892592cc15061a1dc45778c3b19c2289c5128a2113e227b45218b250f6203ec14486f9171e27fc6048b91160617cc7408baf17762e643cb8d25177e293c2f780a9147934962c585d916812c964f889ed164a290a6fec93f0be2388a72ac9db1ca92c5658f89d316c62d6a5c5cc15127e27dc51288ab175e2f64754877119112f465ea8b890a25386e4d589a91b563c9e7938bad1c3d305660a8e1b1dfe2e2c5e84c1391a62dee6188b7a982b30546098ce1162a3be66fe8ef8937328444d689b91a4a2cbc5e786249c6f284442389ad137234945978e37179f06ec2a589e896672ccc7aa8b7916fa14145f48bbd17013c1e6a985de96672ccc7aa8b7916fa3c1c7038f3f0092365447e88b516f22df42828bbd0c7e2f3c22f89111a92144c4dd8bd514ba3cd469e8aeb0a262de45be85051dfe2f446018a4d175a2d145a38ce116ee2aec16b8c131e46184c62d8b611552211c52089f717162ebc4268cdf181e2a443b28bf71b5a1fe45788cb516460ec26a4cb811e013c1e5fc8f069667242c7aa8b7916fa14145994c539b72378a599cbe9177a2e026f9cdb70919242e7aa8e0716f22df42828bbd12223bfc4858ce11be623c45994df397023c02599c9ad11fa297479f88b51a7a2bac31f8bcf0a2601246ca8d350bbe353c22f8aef17a227244ab8dd716c22f5c59989f714222a445c58baf18da2fdc31285f315a63c666dc80a698db177c6a8863f147e115c636825d177d242e5d68f069eab2de47aa8b791dfe242c78c8b7916fa37cc5bc8b7d0a0a2c7c62981250fae047c6b48a3f179e352469a8bf1151a29744098cc90a262bbc49c8eff17a2248c4908b3312ae11dc5b08dd719ee2e2c4958c2317ba06725f8cb97177a2daa629ca8d12722d4a6f9cbf91e35242e5be8b3b0a0a2fe47338d33183e381c4858df29eab3d546298b791e722fc45bb4f55983e36fc5bb8b7d0a0a399c6998e07136e3d546b486391d593d5649c8f4897e329745468bf11ad2204c4268cde97e32a3449c8b5298a723c470388f31a9a2a3449c8c5316a52dce5568a111b0d242e60f8b5b16c624e45e8891101fe23f46618c170c7e18e445a8b45147e2f3c6b48abb0a263cbc5378a731a7a2fbc5b08f2513ee28445c58baf1732311c0908bed17b12fbe49c892912be258c6ec81a918393cbe31c8d6912722d4a4e9cb3516fa2fe24dbc9b71be53c2665687e7195137ce5cb8bbd16d53cde2ae8f369e3323c47038d4d11e63c64629c7d71ad218e479f8d5291eb241c52f89f89d0b25ec7424f0f88be3cb45fb8a1d1e1d2dfe54f8d1a9d7f12dc4188b0d1d7e3a9a727c2cb191d273e21989ab139e319275fceb7119a3afc5894a7f94fe393a515ca2b17b13c664a18f189e0b1b545ec4c758aca31d277fceff144a3c145bf85af06ba2de45be8505177a382c5c08eff11ea28947828b7f0b5e0d745bc8b7d0a0a2ef45b58c53122637cc7848e0713a624540df8f2f1c21274e7828eff0b5e0d745bc8a2516fe244c5be85051be63c247038c5313a604245fc4f0998a63bfc5128f0516fe16bc1ae8b7916fa14145de89d31e1223d449e8b6b120a382c5f78e0b122a242c5b58e0b16e62e02485cbf91e5e2e025f7ce1109a22fe45c08a871c72383a5b9c93d122a2dcc5f78e109d1f288c11b8c670e8e1a146974df194fe37c2629cf050b5e0d745bc8eff144a2dfc5be850518a62ef45b58e8f16723802797ca89127629747b08f2f19923d0c48587e51ad22d4a747ceff144a3c145bf89d30b5e0d745bc8b7d0a0a2ef448a8e0b1d1e2fe45c08a8912763d845f88f5498a73c1477f85af06ba2de45128b7f12262df42828df31c0e24f46298e0113a62eb478489051e9a3d42629c5af06ba2de477f8a251e0a2dfc4898b7d0a0a37cc7038eff144a3c145bf8e0b0b5e0d745bc8b7d0a0a2ef47848b81127a24545f74f059826338479c8f0518a6381c0df8c1319c23c145d68ef91e1226d459d8ef71816))) (q (ReplayFast.packedGroup 6 0x3bfc4f5851312ae2d846c88f3519be3b745c94cdf982a24145858cdf1552289c5d78b9111222c745b189bf13762df42828bbd16d6396475389d31ce624ec5cb8dd5149629cc73b4ebf972222445b28bf9127603a46e94d91982a3cd45c88249144a28845138baf177632ec5c98b7d0a0a2ef458e8b81172204946034cbb94c6002465d4cdf982a2c345548a0913c63cd45138baf163a2d8c5128a211dba2e4c73889d317162eec2368ad31586391a5c5cb91144a28844088eb71cdd3b767108b9099772a6c3c98e9c9cb328244f189bf137611b45698e4718ba2b0c56282951ac617fa554caa91e6a39645c98e2117212aa660a8e591e6a289c4f58eff1d022e645548cbb12ae144c5b08edd142226ac4f989ef13da13344ee82210b3e2c9c5968b4f0dce31944ce8ccd146a162c5c54e59982a3cd451389eb1dfe3a045cc8aa91976255c2898b611dba28444d58c3b13e627b45be8505177a2d3c5bb88951cb2305466f8c15144e3a045cc8baf144a28847544cdf98762aa465d8eff13d6144c4ab8b611e6a289c7408b991dba2d3c5bb8677182a289c7408b9912ee2df42828bbd163a337c0168b8099bf2df42828bbd17221dc458e8c87128a2e0272cc4cd13ba1b9c1108b2718ca195c72c4b4f8a162f3276ecc15144e2ebc61d8a2514422bd421985e517162ddc44a8f30971730545108a25144e2ebc7548b910ee21acc4df89bb172628d469285d912d222546228505177a2dac531893f17162c644988ef11626292c58b8edd172d24261448ca89977255c65d4ba9982a28845128a27175e3aa449f8b910ee22df46208b930a5a3a1476a8e6e997730545138e81173224fc5d78b910ee22c745128a21115632ec0168ea91eba31042828bbd170132ee60a8a271d022e644558baf17221dc45128a21197630545138e81173222ac49f8b910ee22ea460a8af5144e3a045cc8f35172230ec58e8931126e25dc6208dab0a0a2e4c5de89091e6a2e4c5318eff13d6144c5b08aa91722142c5a78aeb19e924266268305185e2e025d4c7db18f532ee7548b40955330545138e8117323cd45d78b91061a30ec5128a2117762aa460a89ab144a288451389eb1dfe2ebc5dd8e8117323cd428989f313da32ec4d58b91187627cc4f68e2515d60c645d48433165132ee5b08a111976242460a8a251442289c5d78bbb186208845938b91024a07744df89bb13ba1b9c6038c650cae2dbc66f8e269213280c2664aa98b8e2aa44bb89751b562c4c5c98b17052614cc3c98a3c94072e443b88a25144214b475b8bb71cdd2aa62e38b910ee2289451088ab127e37f463d8b130a662c5a66fca5d15223b6265dcc150b8e289c5d78b910ee228945108af51d5222ac5a04b298a1627743738b2913ad39665c88125163a26fc4dd8b6b1702389c5468e5892bb3a547134e59928a374279ac9571e6933765c88c3b137e26ec5598cdd188a3134282890506322ef467a8b6b14ba389a66ec613024a24e42ca8dd114ea29cc6f2893119e93cd660a8f35144e27ac77f8baf1d022e44448851316ca289451089bf13762d845208cdd1cb225745cc8a091976305477f89eb0a262d845138e81175e3cd466e8e5912ba2e645048b91024a27c44f68cdf15523a9c3d88c071486280c62c8909182a3cd477f89eb0a262d8466e8e59172204945138baf1d0225745cc8cdf1d4e301c6c88bbd1d7e1412484ca3516fa14145de8d909977277465d8bbb08da242462c8f230a0a2fe45de8e711d462dac7138d8d158a391a791cb7d188a100451a4cbb982a289c5d78b91061a28945108b0b1976311462083410af23adc5898b17181f0a4c4088a3c99772d9465d8bf89d7f30545138baf1d4e2e445128a21188a31042bc8ebe956730c44df89bb16de2acc7134c599b8202440de8b2d1621257661d895d0a5a116c6264aa9982a26ec4f58cdd1dfe144c5b08e59044a26fc5548c151dfe27ac2898b6119ba39643738c591e6a289c5d78e81172203145be8c4518820e6c243895d181e2e647538b11068215e47918a34955314145de8b6b1c4e3cd45138baf1722049466f8ea7180e2aca791c4ff18fd39664f889ed00ba28445da8d4899bb305477f89eb0a262d845208a27175e3a045c88771163a289451089f313e227b457a8cdd1356017450885e50b72290c5cc87b11d5235fc72c81bb160625dc6928c87146a25145be8505177a2e0266ecc1515ea3cd45138baf1d022e441868125144a28844ae8b99181e2c3439789091d4e301c6c88bbd0a0a3114620857906823adc51e8cd19c862c4a6c8cb811639242660a8c0f161a3cd45138baf1b1a242473a4d8d9dfe27ac2898b611482256c5128a2113e227b45538cb3081603dc5b88d8d1b1e364432b8cd1158a32e465888970b922f02607cc15144e27ac77f8e81175e3cd4289895d17322d845208b9107ba2d945128a2113e227b44df89bb181e39c466f8bf91c9a31146208b6b1d2a121c4828e2719ba2a9c5898cb3162e03dc4088d8f1a2a2eea607cc15144e27ac77f8e81175e3cd4289895d173227745b08a41181e3c8c5548ab9156e2aca607cc15144e27ac77f8e81175e3cd4289895d17322d845208b91024a2c745128a2113e227b46078eff13d6144c5b08a41154e277455b8c311722224458e89bf13762e045b78e4d1d46389a607ccb301ee) (q (ReplayFast.packedGroup 6 0x2e2c5c98cd1068231143e5851d1c4e3d0c5274edf982a2bf45138baf17220c345c58b0e978728945108811118a39ba579ca8f172204945a94d9198822f3c5a48e0716fa289c7408d91188a2bcc49e88fd172218fc6414af3982a17a44308b99146a08345798a0d1785364649e88fd172218fc39e8c8292d739a45c94cd197220c345128a2119a13b1e5a48b91024a2c745b58b81179e2a3c6308e06969330545138baf1722049458e8a2514422d247638bbb180e2e02668cb0f147a2a5c6684de592723792763cec712d62d245b58d911722049458e89bf13762e042618d49188a3b7c60a8505144e2ebc6ee8b649dbf389c49c8ede9d8f30545138b4916d636445d78b65163a3b1c5c08d49188a14146ee8b4916d62c745c08b91024a26fc4dd8e2708ee395a6eecddd044a2fe26a4cafd172207744df89bb0b56389c52e8a8d19393b1e5a48b1d17022e4409289391e9123de52e8cf49bcb299c0928dd11bb229d453781a91bca23dc6844f1994422894754893f14ce2e443b889050a5a3d7476a8283162e342454a8b12969330546c88a27175e3a045128a21177a14145a48b991e3231044bb8ec7112a31146a48bbb09ae2ea2763cc15144e3a045a48b99177a141478c8baf144a28847548ec69a9330545138e810b8e2e62763cc15144e3a045cc8c4112ee24fc5c88771115631ea78ccc15144e3a045a48b9917221dc478c8ec7182a27ac5de85051a92311477f851312ae2d845088e251356289c7408b4917322df44f989ef13da19dc37584cd146a2774110859f01222c9c5968c65133a3332763cec7182a289c5d78a2514423aa2763c8ab1681280e2998b29852628f26a4cc151dfe27ac289895716c228447128a271b222ebc5128a210aba35240538b2914062eea594c42515a636e278ccc151dfe27ac289895716c228447128a271d022d245cc8bbd0a0a2ebc5128a211606171c44a8bbb188a2b4c2ae8f189c4b30545138e8116922e645de850516fa2ebc5c88771144a28842f28433146a311475488951a49280e60a89ab144e3a045a48b99177a14145c889f313da280c712861306322ca46224a03982a28845128a2713d63bfc5d78ea916fa2e443b8851313e627bc4f68b611406171c50884cd1a4a3cc42cf8a35188a2cb47634b49977a14145be8d9115fa2e440628b4915ea0f6427785b9188a28d4620848709fe32325a4c9e3177a14145be8d9115fa2e4406289f313da26fc4dd8b49177a14145be8b7906ba247c5888f351c892c4660a8bbd0a0a2df45bc835d144e2ebc48f8a2514422c4460a890514ce2ef42828b7d1b222bf45138baf172209244488b0b18b22c347538e4d1d4626cc53a8a731cea043c5c980091d3931665be8b7906ba247c62c8a091c89316677f89eb16fa2de41ae8aa913c6364457e8b911062144c62c8c5d146a1f0c25b8cdd16c22b4c6dc8aeb1382135c2ea8b93149e107c3c381a293832bf45c880c5188a13fc6464b119776391460a8a25144e2ebc5108b911d6e2c4c58b8b7d1716364457e830d106228241498a3d1606316451a84b70d8a23325a4cc410dce26ac5068b49099a195c28582210b3e1a446228d63165a2dd42ff8b1113ca28d479189c1155a276427f85ed19262c0c63349c19dfe27ac289895716c13cd65de850516fa2de41ae8f35155228345c88ad31e3201747108b929e333c646a44f35982a28345bc835d1b222bf45138baf17220c341248a2514422eec65d8b8b1d6e2e4c5898b171e6a290402e8d490526029c51e8b031b713cd648f8e4499bb24145c883dd12f20c641c1841f1726135c0878cdc9553247c55449b392762a4c5c88891144a28845c28dcd162e03d44d98b12955311b47224d91982a364455489e31e6a289c4f58eff175e144c5b28b1d12ae2d8450489c1188214145de8b831722049458e8a25144211b46f58b8097072e0c5858ad3170235fc6ee8bf91586327c723848d07b2338a5c1cc151b2227046208505177a289c5d78b91024a2c745128a211776301c5c04ddd9722224458e8a25144239c46ee4d7f8a0a2e444488b65163a2c347538ddd17f127065548eff13d6144c4ab8b6114122ab46c889e31e6a28944f989f113de27b44e089bf137626ac2dc84cd0442167c05386911afe35846b18b831ab62dd43738b490cae266c4ce89990bfe371457d89e513b217b42308cd918ce021411f8a01140e392c5dc4d91982a3cd45548d9107b23bfc4f585130b723b745138baf172230ec5128a2112ae2d845048e5917762b4c671848d19be2aa46c883d90b723cd477f89eb0a2639644ab8b6115ea2bdc2618c151dba28245128a21144e2ebc5dd8ad319c612345c88831163a2e045598bbd1a2a14145868b7d1726107c25285f695ef3cd45548d910b72121c2778af51722031461d8ce115ee12945d184ff18f92bde5c8824907ba031461d8ce1123e31fc09784ff1746107c6fc8c5f11f62bda66fcb77188a2e4c2828bbd16d6337c68a8b0d1d4e3a1475f8e6e99c7348c6714e599552364427783d915ea3cd45c88249018a30ec6708cbb17262e8c5bb84ff090e15e41a08c7e9dbb305451389eb1dfe2ebc5c8830d024a144c58e8a2514422c0c4ab8b6108da2eec5c58eb7180e2c4c5c08b17177a0a4c2828a3d0af2311266fcb91187626fc4dd8e271c423a545c98b769b23) (ReplayFast.packedGroup 6 0x33b2694cb491a512f965a48bd49827304c5f24baf975e30524fcc90513f12c7654389411ba1342e60a8a3f1a162f62554cc15175e3a9c5cc8ec1146d2f3e1458b609693265c5a44eb391fa2a247594af38aba36da740c4ff0682324a513c8fd05aa320a5a4cc31182a2d245138e8115e62dbc5e78e0715522e644a58b1d15ea23f45c8863f19052c766188c15144e3a045548b9915e62dbc5e78b491c0e2c745c08bbd0a0a2e4431f8b3d18622c745798b81177a14145be8b7906ba2dbc5e78b491c0e23f45c8891f1c8a2894575883b19ea298c5c94a25986230545128a21144e3bfc5d789eb17762c745798b81177a14145be8b7906ba247c7638b6f16922f3c7038e450be623f476f8b9113e227b460482a301722c8c7958a431786310259ecb3d18892f0e7108b92955330c460a8a251442289c5d789eb17762c745798b81177a14145be8b7906ba2dbc5e78b491c0e3b1c48f8aa9178626fc49a89471c9a2b0c753896b1c8926fe6188af316de2f3c58e8b81177a14145a48e07137e30c460a8bc31dfe28945108a27175e27ac5dd8b1d15e62e045de850516fa2de41ae8aa916de2f3c5a48e0711fa3b1c76f89d713762e4433a821116462e746598e5b181126ee4dd89f313de03ec1068ccc9377218451a49bf988a1cf44eb4bc398622bcc5b78bcf1692381c57a89d718622bcc5b78bcf169224f470349d791fa2e4431f8c8293d730c45798b6f179e2d24703893d18622bcc5b78b49179e381c4f58af511fa2e4431f8c8293d730c477f89eb0a26255c5b08b1d15e62e045de850513ae31145e18b6f179e2d2470388fd16fa3b1c5c881dd137e26ec67a8aeb164a23f45c8863f137e26ec7788a4b127a2e2a592cb93164a04e47138ed995223b625e1cc3115e62dbc58e8b81177a14145be8ec7172226fc4dd8a5d14c6389c5c9813910762c924ebcc31182a2bcc5b78bcf1692381c47e8a27175e2e444eb8cf514e60d045e1857919a1275e5798b1d17022ef42828b7d1d8e27cc4f889ed15d6121c1828c4117262ed44eb4af3982a289c5d78a2514422bcc60a8ec71692289c4f58eff1d022e440928513137e26ec4ae892915d637945b08ad3128a11dc6ec8b03005a2e641628a091b6a358c1764af3977624e45794943841237224a2cc151692289c7408945128625045cc8e07058a3a445e74de592be258c6f24929982a2d2451389eb1dfe3a045c881250a26255c5b08929125a241447e89031c0e38f47a48f2516a214146228b99178a308c6204929982a25745a48a271d022e447458e07179e2dac4948b9114e633d2494c929128a25045cc82c51c9924a65c8812516a53a2e0928e8b18c1306e49c8c1a996727c44f68a6514c632cc5c94edf972227ac2898ad515a62e4c5b08a63031633d24aec95d1692381c4a18eff1722049476f8c1511fa289c4f58e811722144c581802d173224a453d8a7319ea2bac4af8e7b16c124a64a18b91024a2d4a76fc4771bb139ee5698a091be737cc64f495d979e2dac5de850512ba2dec60a8bcf16d62ef42828b7d16f20d745138e81137e26ec73d89391dbd39ee73d8ac5127224a45cc802d16ca3c6448f8139179a391278ccc15177a14145138e8112522e645d78c4112ee3c624aec95d18892d9660a89eb144e3bfc5d78b910ee2144c5128a2115ea2d9457a8ad30be6327c2468bdf0fce3c2a5efcb910ee22f7c6204b6596c225cc7548c86925330545de850516fa2de41ae8939158a24a45138baf144a28845548b65177a14145be8b7906ba2aa45c88125121227847268a8716a52d9662089df120a2d945698a091a2a18840018b4b178e334c3688dc91c9a2a1c73889b296cb2de41ae891f1c8925ae5698a091c8d24260908a0d158a289c62e8e47099e1f0c5698d2f173a04e44844edf951a2e440928b529d8f30545138baf144a28847638bbb1dbe29cc4b58a8d16ca130c39c8b49172218fc61d89bf137635245bd8b49172218fc4df89bb16fa311426b85ab172639ec70388fd1de230147024d498a0a2ef45b58bcf1a92389c7038b77021e23f45c98ef11716292a5b2cb7b137e26ec5468b6516d62ef42828d911cf616ac4ae8c449b232d245c881251c0e250c23b8dd896cb2d245c88125179e381c4a184771bb125ae60a8c31144a28845138baf1d8e2eec58e8b8116de2ef42828b7d172226fc4dd896b1c4e2d945c88e691b212d965c984d7188a3a546c84b8b980a2e5a4b5cb7d1722043c5c98e211b2125765c8812512723d2276fcedf12ba2e4409289391ba1257660a8c311dbe28945108a27175e3b1c5dd8afd16922e440628b1d17022dbc5de8bcf0a0a381c5be8d911012257462284d712d525762438c8e9dbf30546188b7b144a28845138baf1d8e2eec5a48b9103ba26fc4dd8edf12ba30c45c8812516de250c5a94edf9c0e2f3c5b58b6f177a14145be8b790986311426b85ab0baa2e4c73d8a4f14c63d0a4aecc15144a28845138baf1d8e2eec5c88b1d137e26ec4ae8b91024a31824aecb81177a14145be8d911c422e4c26b810f12ba3112763cc3116922e4412489bf13763b1c5de850516fa3b7c5398a8f15222dbc7138bcf1c0e23f46c88cbb17261f2c4fc8c449dbf30546188afd1d8e2ef42828b7d16f2289c5d78b9103ba26fc4dd8edf172204946034edf96de364476f8a771536))))) (q (q (q (ReplayFast.packedGroup 6 0x2ef458f8f3916b62ddc2618b80937f24ec4df8dd49ab3275c47f4b1d9cda2a1c6e84a2b9456265c736891d16be0d745bc8b7d0a0a2ef458e8b81149a2d6c5ca8b35175a33846d589bf14be240c58f8e6d163a2bbc51f891f08be35645af835d147e2bd409084331732381c5218ed31de935666ac8b1f1d8a3b44481893b0bd2320a762ce070a1626ac4e788e5165e3b1452f8903147e247c22f82ab085e2f0c52c8d3f16262bac57f8a130c493b1675181bf183d35665cc8d5913be28fc7638a251d8a2cf26accbf7167a25646ac4a25932e3b1c51f8b5f06ba2de45be8505177a247c60f8a250b562d347238bd89da3240c7684a2b932e247451f8b5f06ba2de45be8505177a247c6688b81149a2d6c5ca8b35163e240c5d68ce11b5628ac09084331732381c51d8ed11de928ae577891d147e247c22f8a2b1dfe297c4818b0311de28fc5c48a891d8a2d844af8d3d085e1a043218f0d1e7928ae60f8139167a2564508855d15b62fdc7878d589da318e46b58ed09ab32a2c52f890312763754155842f0e2e36a452c8d3f1b3a375c30f876d161d3b1657789590aba3b1457982a3137e3a8c604871715fa3562762ca3f123e117c5fb8f0f1d460aac38b8da914b236547628dd69ddb3bfc51f802d173204845068b89123e117c4ab81b116c22fdc2ae8ada99a339b45a84ceb932e26544c98a3f16be0d745bc8b7d0a0a247c7938e2919d633b46d58b631696274c49d8cd112223bb40168b9913be28342618b770242319c62e8b3d046e28ac7954cd1932e24ec5af835d16f22df42828b0312223bb67368a871ba12c961968975127e01d44558c7a999b17c45cc4b8b947e247c22f8b8b199a2fdc7638b9906ae25cc5924b8b9dfe28fc5c4891f08be2d8426e8b8b16be0d745bc8a3f123e3b1c2f98eed17312e2e5fb881116512c962348c7a999b01ec4088a9919792ca603d8b2893df2a3449c8dd09e772a3479d8dd09ddb2ddc22d8eec93e72d7c1ae8b79147e00b42618b99188e2dda72dca3f123e15ec28c8bd895e728445698af299672c1c50689db13ca28fc5a58cd318ba17b459e8b7300e636ea5f5c9db046e39545f58cd2936326bc4d88d2c9377352c5428ce500460ef46528a6d152e30e45e94ecd932e063c5ba88e50866277451f891f141a3a3c59e8ecd17b1273e4ee89ce9d9b2b5c79548ff91fe28fc48f8f291cd63b4645a85df12762a4c6728dd51ba63b4476649d78556303479449bf947e39ac48f4bc38556369c51f891f147624ec4ba88ab18f5290e4558b4093db277c50687c3147e319c2f68b3d155a33ba685ca3f123e117c7638bf7180e300a782c6611e092c1e5838a3f123e01f468549f19d8e2b4c6dd4e6f8dea365c6844cc197c6286c50b82cf05ae0d146604a5194be39e272fceff13ee397a5afca3f19ca2f424bfc97f12ae2d7a4c0ce7d1c0d25fe300897f1302294450f8a231cdd269e5cc8a3914a22f92667c60b02a6269c6674b3d967a3bfa4c3c9871dbf28fc5ec891e9cbf28e472f4e6d824a33947368ab10fad39b67368c190e2e03a449d8dd29cdb04946728c190e2e1f5c5e98e6d131202d47398a209cdb049460c871719ca1f5c7368a21156239ca736c93b024a28fc67287d717a6247c60c8da11cd639b453a8a731a2e24c46824ec79dfe28fc5c4846d12ae2d824f5c9df19a528860928ce511e21f5c4798d52944b2b1460f8b8116b52f360908bcc923f3bfc5d789f7167b2e2472f4b91943a287c5d98bae96df30147034bf5852e38a25fec97f1d6e28fc5e84a27929e25542264a6192fe26047374dad95fa1e4c604825517253d5e2858f56921f282c0a089e118b937fe51b8dff17a137be77f89fb13ea2d845af8a511711383e61b8b449d4b24547524c2b95d22c1c6154d978e7a1d7c6cb4c2795ba2c1c6134c2d927e2c1c6164901928e2404707493393be0b444994f1191fa3c42778c8ff1de137c649d8df096db241c52d8b6c921b24346f74c79921a31e26f3c9b11bcd269e4d3890e93d3269c4f44a399472144a5c4cb890a25294e6d68a529db7218476d4eef92723bba59fcb0b167d391e3308e4692d711b44b54da38682368a68acad31a292d3e2198b4e9b2729746c94ec98b163b2276ac93f1da9399604e8e649c4724fc7114c05927a3012778ca611de1280e2e38a029297252c5134db194c23bc27a4c9391e913bce4808ef298ef240463b4f25927e3c925a1c97b16853b9623b8ee49d570cb47554d2f951a2d4a53fc93b14fd2dfe1e38b7e9d7723f475d4ebd8cc23af2716c9411c59380e5748e02969b265c2d586d514462d344ea8a09046e335426787c31a5e27f46d84b4d932e2b142d586d514462d345fe8bf513be25aa6d8c4b917fd2ff636a81bd02ee335c729ca3117fd2d3636a887f0972335c5a68bfe9cfb39f458f4a4797ca144c7298a46922324447808bbd170124464888bbd17022fa26fec9751bf93bfe4cb8efe96f72a2c0ae8b84982734cc60989b516f5391613884b0982b2a2c6e64e7f97c21b543308e7e9c8f2b445058e46969324e423b8dd897a32d245e84c6d98da30525eacb4917aa2ff47224b5f96922d7a5cccb99182933966728c1493872d244e14ceb969233aa6afcb491abd2dee5bd8db0986330c45b74cf1969233c2679cb4919e528a65a48a289a632d246984ced9692) (q (ReplayFast.packedGroup 6 0x2e645688ec719652cce4cb8ceb16be0d745bc8b7d0a0a2ef46018bad12222e045ad8b1f1802265c5af835d16f236ac6758ae919ca2b840578b3299d7265c6758c0b175a300c7368b509a5b379c6964ceb932e33ac5af835d16f22df44858bf9136e2d6c4cb8e6d16be0d745bc8b7d0a0a2ef45a88b809a9f17cc59e49ad947e1d1c59e49b7936e2d7c1ae8b791b5626b4670891b163e353c4cb891b1e0e26d451f8b5f06ba2de45be8505177a23f47888d511e0e28fc48f8e6b11e623c46728f3f1eb23a8a6a8cd5113be2e045cc8c7317d1354678888fd12363c1c4d68ac716be0d7451f891f08be307c6a88e6315ea17a44308b99177e28345128bf7195614c459e8aad0e8e34ac58e4cab96be0d744308bbf01f6083451f8af5027232ac51f891f1cd639cc6b580ff0f3e0fac2f78d071d8a2b7c5818ca713d932ae62488a7195604e46b24cab879a32ac59e4d51932e3c444da8b5f06ba2de45be8505177a2e045f44d4f9c0e27742198f571e3600345ce8617165a2d7c1ae8b791b5610cc28586e7147e247c735893b19c223cc4788ce515123a8c08c82ab0e2e35ac6a78d511aa6369c6ce8bd70f3e3b244cb818f16ea23945af835d16f236ac21989dd147e247c5068ecd1d1e2c0c5c58bb29d932e647648bbf01f631946708b5f06ba23c46a78bd71aa23b245df8a3f123e33945818b8b17662f4c3b08975199631ec580870708ce3c846834c6598d2157459e4f218eca3122639c5e91cc52c762678dc0936f265c48d8f07147e247c735893b16be0d745bc89b511e623c46728b77136e246c7838a3f123e39ac49d8b1d16b631cc7908f1a936f26dc6a1842f1d463c6c47e873d19053c8652e8f2098e723f407f873d18e52fee22d8a429d8b1c5c6ce811919ca2a2c51e8cbd152e0a4c5e94b1d932e2d7c1ae8b7916fa14145de8b811d8a2c7278dcb1f183e0a5c7034f07947e247c73588f311e2339431c8f071ad639ca485cc0316be0d745bc890b16ee3c6c5fd8e07136a2cd45b18be911fa24f47a58eae97f72d7c1ae8b7912162ddc14b8b3b190a300a485c997147e2cd45af835d16f236ac4d68ce1123e117c4858a110aba2fec4ee86e70a1610cc632861711ca00340c78d55165e38dc4dc8b9d16ea1f0462d8aff06f627a45ec8b13149a03ec7478a9f127231a45cc8b030be622ac74489751dce31ea5fdc9b5166a2d8c5f48f1b1c0e23f45b78a3f1e36381c59a8b63136a2d7c1ae8b791b562fec59d8139121615745088be919c2247c478845f0bbe18e46a78d6917ae31b456d8bf7180e300a485ca3f167927b651f8af50bd227b45cc4bfb932e3c6c70388fd166a2d8c5f48b5f06ba33945708bfb12152fbe47e89390c7222d47a28d691a7a29bc5f74ceb932e28fc5af835d16f22df4675891d19ce28ac6754ce79816274c5fc8b1519c236ac5b18b95129a240c52f8ce716b22be47038c791a6a24745b18b95149a24f47a58f289a6b2ddc5268eed167931e66738b5915f2381c48e8b63172a2cec6a68a4c9ddb04e449e8a6716be0d7451f891f08be2564508855d08ee3bb46ec87d7023e306463c8d351a7a01246eb8ef515b62fdc54d8a8f1a892be61a282d716be0d745bc8dab147e26ac0df8b3b15f232145264af996ee142c21989cf0c2e23946aa8f1f165e2cf44f48a110aba1f02673c91d16c62e545af835d16f236ac6708ce716ee2be452689391e963ca40df8e0695f32cec6428a4c93772394597862499cf24745b18b9519ce2cec4dd8af9149a30dc3eb8c191b4201d43ec8d7495f329342ae8a1112b22bbc52f8903147e247c61b8d4d023e3d4c7038d351bae142c21989ab139e2be430b88e5001a35545968b2f1e9e2bcc5ce8d7d0f822f6463489e905d2083460480fb18d2332c09c870719b526ee51f8b3c939f142c4e74ce7947e339c5818a4d18361f5c60c8da100ea1f646ba8b3c99cf04e45af835d147e23c46728ce704fe268459e8a4d1dda306c3eb8c191b42353c03a87d917ae26ec090843308ae2e647038edb177d26ee2ae8a11027228fc48f845f18d22b6c15180b917ee3d3c5ba89bb17b22c4c6338ccc99cf28fc59e844502720e545af835d19ce157450884450272247451f8b63172a297c481839516be0d7448f845f1e9e2bcc6db8b1317ee29f45208a85077a316c1158ca3045604e45af8d5d0df231242318ed314be240c69f863c9da7325c7768a4c9947185c4e78e07149a34fc71d4ce799ce2bb407d86f9177e31243e78167149a008c09c8c371dda328a6bacb03147e247c672845f0be61d1c5fb8b99137637f42998bd2994735d46514cd1907636da7a7ca130aba3d3a633c121141a08dc6334ed180b22b3a782ca3f1e0a247a790c84d1e423a8a515c99714563b44668891d1d8a2e5452f890316b63b4c5af835d16f22ddc4df89d711fd26fe70381bf183e2a244df82ab0e2e29646ca87991c6133465d68cd118053b464cb893b16be0d745bc8b7d0a0a2ef47688b1f16b62c745c04ed1932e28ac49d891d16be0d745bc8b7d0a0a2ef47688bad16ee2c745c08b5b172a2f0c5448c1f037e381c4eb88fe978724745ca8b5b178635640df8e069787307c4df87171b2a3ad2768c93b1cda300c5438dd09d8b265c5af835d16f22df42828bbd16c62e0459a84c316ee2eb2769c99716be0d745bc8b7d0a0a) (ReplayFast.packedGroup 6 0x2e445998977185630645af835d16f2265c72d89d31499265e60c8b91132e33dc60c8a3f17222ccc4bb8c2b1b7e265c5688b891a9e27bc5758d7906ae2ccc4bb8ce515fa3914670852d1dd62eb459d88f9193935e664f862106322d845078dba93df353c5688b9106ae2ccc4bb8b5f06ba2de45be8505177a2e045268b5b166a274c4828c1f175a2b0c67089ef141e391464f8d791be6123407d855d1bd22efc57f87a70706385c61649ef947e2cf265fcb330bee233443c8565172933de599897716be0d745bc8b7d0a0a2ef45c08a4d16b62cd44828c1f175a29745bb8677090e30b46b78cf69b7f2d7c1ae8b791586274c5264e45966625dc5af835d15fa135c2ea8c5b189211a42968ed5083e034c6d38e449af32d7c1ae8b7916fa14145de8a5d15862e045ad8b1f166624146a78977193e18845c78d790a222d7457a81551952142c7034d4f947e353a4cbcc1917222ccc4bb8c2b149a2d7c1ae8b79132e274a77fcae109a230024cbcb5f06ba2de45be850509a2168c4884c2b81d230aa791c9971e453c9e4cb8f26962b265c58a49d3932e274a7aac9971ea93ce64cb8f389883265c6204b7d932e2df24ffc99713fd2d865b08efe988b265c6224ceb932e25544a78df9188139064cb8e40975b265c5d64c0b932e302a61ecb3316be0d742d5810f18793066599897717220d5c60c852d16b9306603a8c191ba1284e5098de896672ccc6758dbf197e30644f78dbf166633ac5af835d16f228fc581802d09862e645838c171cf92cde59a8b63172932fe4cb8a3f16be0d745bc8dbf197e2ccc6758b37160600b42618b99160e305c0578f26966f36fc5998ceb13de265c6df8cbf19d62cdc4cb8a3f16be0d745bc8dbf197e2ccc6758b7d0a0a2ef45b58b31132e3bfc5af835d16f236ac3eb8075147e36fc65f8e1b166624e467589db132a264c5c4891f19ca117c76b8b2514862fec5898bd315ea2ddc50983571eae31ec30b88e512e635546af8b2f16c20dec79b4b3197322cc432b850b16ee02bc6428e2696632d7c1ae8b791b5636fc6758cbf0dce26544c98b310c2e02bc6af4b37815e3c9a60bc6e71b562ddc2858c2693df27bc057899716be0d745bc8dbf197e33ac5be8505177a2dac1128e269cfb265c6758dbf197e02bc7934cbf9b7e04246754dbf99d636fc26889971b7e33ac5af835d16f22df42828bbd16d632fc2d18e7c997f36fc59988f311e2339470388fd197e305c5b18b371dfe2d7c1ae8b791b56338447e8b33127228fc5c48f4b1e5e2ddc5378a7315023bb259bcb6f166e265c6758ac11666276c4ca899316be0d745bc8b7d0a0a28fc48f845f151e2a045fb8b47168a396c2e48dc9189e183c510891b1a512cde59b8d431c75305e77f8b5f06ba2de465f8dab19c223f45998939147e2e246728e2917d2246c7578c171e963cbc5bb8a6f14e63bb259bc8fd1272299c4a68a5f1986320c71d86f51a7a2cdc69f4eed9dda2fbc5b04cbf932e33ac2d18f269b7f265c599893919d62ba45af835d16f233946df8997166624e45338b5f06ba2de45be8505177a2dac6d989b5197e247459988f311e2339467d899714ba33ac0a7891d1666276c51f8b5f06ba2de448f845f1206353477d8d931b56341457f80b51626284c7508eff16be0d745bc8dab1666297449c8ceb147e2e2403d8f3b13e62f3a750cbf71586396c6cc8ea099f7364c67d4cbf9676292460f8d33175a25344818a5f16b6381c5b18cbf023e306469f8d3d0092330c64186f5166d36fe7aa8dab175a3ce46df8b351c0e2a345b188fd1e8a2dbc5f44b379b2e307265fc99719d6053c5998a3f16be0d745bc8b7d0a0a247c22f8c37168a0d146278c0717ed313e16b8ceb15762d7c1ae8b791b562ccc4ed8a3f123e396c6e488e1189e32fc0788bd9167a27cc5a44b33932e33ac51f8b5f06ba2de45be8505177a247c22f8b33123a2cdc53d8ac115862e045fb8b5b172a2c7c60f8a5f1b02381c03d8c0d19393606675810916652cde4cb8b3711c227f462780071b022cac3078de71cda33ac599814f123a2d7c1ae8b7916fa14145de8b81149a2d6c5ca8b1f183e27347a189971336266451f8b35175a338452f8ceb16be0d7448f845f15ba30345508cb3132e2d7c1ae8b7916fa141451f891f08be2a445418bf7168a32fc0788bd9167a17cc7a74cb3993a2bf403d80dd17ee316c72d8ad5193e17cc59e4f438212381a4e6c997147e2cd45d68ce114be240c5c78ceb029e0e545af835d16f22df4282891f08be04244e68e07181a3d0c5488a8317ee2d1472d82d7197e09e40788c4917b22ecc4618a131966034c6cc8aff184a02341994f4396be0d745bc8a3f123e117c64e8f4315fa213403d89a116ee2fdc6648b3c95bf25b451e4cc98be615746564f4399c20d745bc8c9d1e8633244268c4915be2ddc37c8ce8981b24f452f8903129a299c40985350d02303452c8d3f1906330c6cb86f51ae12cde4cb8a3f1cda33ac599814f136a276c5af835d16f22df42828bbd16d636cc48f845f021237245868b071cb62e645fb85c7166e24fc47e85e9148614446b98c82966f381c6998b3712062a4403d8a5d0b8e327440985351ade35b46d48a5917f630cc65e8a991bad379e4cb8b5f06ba2de46d58bad180539b667584d1166532ce6758a3f123e117c408846917ee))) (q (ReplayFast.packedGroup 6 0x18f469d8cba953328fc5c48b331ae625e45b08ad71a8e2e645838a0b099e37a46938b9f17222eb459a8a4d180e047c63185a31a9535ce51f8b89166635cc54c8b611a0634ec5c88d3d16be0d745bc8cbb1b3a2b046a58bad19c2316c6358b769b3b35cc69d8b33147e2e2465d8a9916c22b5c6a38b991a062c1c5058b9116be0d746d08d9d14d620ec62d8ce1175a2cd46728b3516762d8c77f4d9d9722340c6b98d3d16be0d745bc8b77175a2cd46ce4c6b95ae2ab451f8d4717322c1c4f08a0b159226b4623883b1b7636dc6dc8c6b1bbe133c0378c5d19a60f642f68dc319dd352e59a8b3b19cb2d8c6724a6b93c236ec6db8007099e29aa6d0ca3f1a8e2e6469e8b5f06ba2de44d68b77175a2cd46cecb6316b6339477f8c1e9a0735cc51f8b911a7a351c5cc8a0b1cd62d7c1ae8b7916fa2e2459989d317f2302c5b18ce116ee26b45b68a9916c22b6669d8b9116be0d745998cbb18b62b646728b3b02721f2c41d8c6b059a02e4656899f1a05339640888f3166623c46728d9c96db2e445af835d16f239ac4e98b6316fa2fe44798b3311e233945b68a7b17222d7c1ae8b791cd62df45fc89d3157a2d6452688731036306c3eb8da11a961f6461c8a6d102232925b6cb3b10223676594807b1b3a1b8c5b68cbf1a861cb47194d73972218f4594811f180e35066a08b5f06ba2de45be8505177a35cc60f8b8116b530ae5998905127a20246414c77947e351c5cc8b5f06ba31dc5994d7396be0d745bc8b7d0a0a2ef45c08efe98ef0f640278e0718ee2efa68fcb3516762d8c77f4b2990222ca26d3cbad180535067358b5f06ba2de44e98a4c9a8f351c5c884691a8e2e441ab8d41109224fc7ae8b329a8f3504424893f166628fc48f845f162614b44558b189a8333946a08469065a351a6a0c93f166614b46a08ce5147e16946a388f111e621e46a1835712ee3b542b28da710ba347c138845f123e2c4c6b988cd185623c44798ce5166621e46a1893f0a5a16946a389771daa15cc6448a7114de170c60e86f518e930ae4b38c2a9ae724fc599852d11e223cc6728d4110f2350c4bb85a51a8e3b542888d731912398448e8e6b16be0d745bc8b7d0a0a2ef45b58db31e3626047038d330b462c5278dcb5f06ba2de45be8f1b16be0d745bc8b7d0a0a2ef45b58db3015e08945244f1b93a62fe45b18e1f16b63c6a644c90516653506599852d12ee33946a08d471daa144447988f11912350c4838a5f18493226599852d12ee33946a08d471daa369c1388565003535066a08b330a5a25dc49f88ab1912369c1388d3711e22e6c12e801a97372e6c5cf8d389a8324fc59989771a82339429688ab191235bc53b88f311e2350c4838d00982311dc6084d399a7224140fe4a2f993e28bc65c4e6b947e247c599893b1cd63b3c1558ea5170e2d0c4798b3311e2339469f8d77011a1c5c6cd8d95170e24645858a3f123e39ac5a18d391a6e24ec5c48b3311e233943cf8bb30f3e02345c389191e0a3b1c51f891f1cd6261c719856514162bf400d8af509ba34845848bff0c422d2c4ef8c5c97672ecc6a3897b16fe346c53a8a7714fa2a745b08e5307d609744928b9b1bf223c45a18d371736282448c8b3315ea0e6c2098809193638d47828ec716be0d745bc8b7d0a0a2ef45b58db3099e123462e8cd513c628c43538e0717fe3ae45294df98bee37e42438e5d198937e65cf8df89ca72e1c48c8f051d8e28fc48f8e6b168634dc59988f100360ccc57a839b096e2bf45cd8e35099e12347298cd49a7f350c4838a5f1a7d3a966d38b9911563d72767ca3f123e39ac5a188f311e233947398ecf1a8538d65048b8712323b1c5a18d3916be0d745998db715d638d4482865c9c6b2bcc02e8e34970f24647828ec7147e247c7358b4315d223cc59988f119ca117c57f85a50e5a21e45898d471a86282c5688b871d7a03a42b2891d1ce63a9420184cf091a046457e8c9f17fe2b145848c71160a334c4f18752923328fc48f8e6b168623cc59988f119ca117c5fb89191aee27546a1879f1c3a16946a3856519ad387651f891f1cd6117c5fb89190f3e35dc5a18e1d0aca335e26e82931a41387651f891f166633945c88e1d1a8d27565a18b33120e21e452f8d3e99ab33544ea8cd69233117c51f891f17ee2a2c49d8dd4968728fc5a188f3085e24ec48f8b3311e233947358e731baa374c48c8a7501d2344a5a1ca3f123e39ac2178b429af7346c6f68d7a968724ec51f891f1666117c6ea8dd3168603a45c88b129d9f2ccc67288791d9d2b7e5618e5498ff2ccc243845f147e247c69e8b9116262a5c599897b068223142bc839b0b4a3504165863d15be31fa69ec579130e2e441a08b33120a121c69e8ec516be0d745bc8b7d0a0a2ef45c08a4d13a626345578b9106820a4c4088a3c931b2d6c5488eff183d34f649c8a8f1ba2047c6d08d3d0fb229dc4c64ec5961628fc48f8b7b1e1e3b124c6ccbd131a325a557cb9116662d7c1ae8b7916fa14145de87d9086a36846bb8b7b1dca2e045268b5b13a62abc77f8c1e95332a6418c8a6898572ccc4bb8a3f17220d5c22f891f18562fdc2998c7b0ae623c46728d53166614b451f8b9108be247c6158bf70a6625dc1ab8c7b00ea36746d382711092241c43c89911a7d354e4798d5310ba15941498c70932330a44c8801a9857) (q (ReplayFast.packedGroup 6 0x2ffa48fc601123d26062d18980946701746db4c3d888232da5ffcf3f1c0d3c161bd8a1298a723f4757494393b6250a5b9cb7300e607e46294b7399de2dcc6dc85711bbd312e5af88911895373e5af81251272373a758cb6316be04945de8eb09d8f2d7c0928939151e373a4c4cb5f112224ec5448cfd131237525fbca5d016a240c67e4dff957e03c46504d2f96be049449c8d2e934734542d5810f159d3296149830d0b76008c5428c3914da32924d2c9a5134634aa5d7cbf31bfe2eba6a3c9e10e8e31725f9c9f712fd2e9e5f28ba717e62c5a735c45b08d22d024bec97f13ee2ebc5308bd1148e25f45f0497f92fe2cf2599c5f312fe2cf2786cb5f11223c325afcb5f06ba2de45be8a3f123e2ccc7358d4717322fdc7638f0517fe30f45a58a3313a62fe46a08b631676000c2468a3117b22b245058ebd1b8e28fc6a389df1731371e62e8cd30a1e17b459e8aad1a56272c71481bf1b8d28c651f8d471732277c51f8d47173208dc61e8b4b147e351c5cc8bf71e0a3b1c6698a09167927461bf8c5c94672fdc5618a3f1a8e2e644f08f05123e28cc0018bc71b92274456f8bd894672fdc5618a3f1a8e2e644f08c3d16963c14763891f14662f645188ca115a62cf2519cbf7158628cc66a8a3f1a8e2e6461e8a0b173e19a44f88b3c99ab28fc6a38b99187a2d2c5fb8f051d8e247c66a890f046e2f6261eca3f1a8e2e645fb8f05123e001c3108d4113c22b0c6e489d115be2f626a0cd4117fe2fdc7358b5f06ba2de45be8b3317f2302c59d8ce1158a28cc57e8c3d0b56043c5bb8c5b09860e6c7468e4e973f28fc6a38b9913c22fdc5688a0b15923c147638b331696360c6698b9f0bda2cf46c38aad14d6359c56780031bc201645194d419a822ffe7358b5f06ba2de45be8bff17f2300c51f8d47173236fc7b08bf71e0a3b1c55a8a0b18ba39ac5ff8b5f06ba2de458a8b9119c22ccc49c8a8d1e822ddc71c8c769b7f28fc6a389df17312ad651f891f17b23d8451f8d4717322fdc7828ec7167a282411b8cd29ec339ac5ff8a5d166624145af835d16f22df45fc8a3f1a8e2e645fb8ec71712133c7b08ab5157e36fc5ac8f5315d60c645b08a091b6d3d863e189fd1cd62ffc52e8b5f06ba2de45be8bf91466300c57e8939151a3d8464e4bff947e351c5cc8bf71e0a247c4f08ac317fe2fdc5618a3f1a8e2e647638b33000e183c4708b4b1a4e27f45198d1f14162b4475e890f0a1e2cf46dc89c91dd1347e5fb8ac311c227f40038b4b147e351c5cc89e11e0a3b1c48f8bd9146232845698b3c97ff37244e88adf17b1274651f8b3d17ee2b4451f8d471732282c7638b3313a2133c5a58d271d7a36dc5ff89c9057e3ba24e8cbf7147e351c5cc8a0b13c23c1476386d119a53ba602c8c62946328fc6a38b9917ee3c147638a31167a28246694a33947e351c5cc8bf71e0a3b1c5194b91947e351c5cc8bf71e0a3b1c7358b33175a302c79c8b35120a2b0c5b18b91175a2a346014b9197222bf477489391c72274447089fd146527465fb8ac3147e351c5cc89e11e0a37244e88e2917d202bc5b74ee9975a300a5c8cbad180624e47b08b909467327c5698b3c97ff2fdc5618a3f1a8e2e644f08f051d8e247c00386211b92327c5ff8ad114662f625c8ca5d19392fde51f8e6b123e117c5fb8b9116262a5c774863d1a3e3ba4340863d14ce117c51f891f17ee2e445898a97166625ec54a88f31a2e2a4452e85a5118a01ec68c8c951af629e42b48c9a9a3f2eb46058d1f1522231403d8b0e9a2f338477488b51666241422f8a3f123e2fdc5c88b13152e25ec6a38b991cd62d7c1ae8b7916fa14145de8b6b1b662e242d288c51a2e34646d28be71976316c4b68af518fe2ddc4d6812107b2013c1c18bbf15d60c647798b611c0e28245208b151a662c1c5608a6a92db25b45af835d16f22df42828bbd18562e045ad4c2b983e2c7c22f8a3f123e2fdc5c88ee9116a2f646a38b991cd62d7c1ae8b7918562b0451f8b891a7a2d845048bec9857274c6158b631c0e06fc14b8e289a7b28fc4ac8b3c92db3ba408f845f147e247c6038bf69dd32ccc22f8a3f123e2fdc5c88ee91625324664b896d19213ba64bd8ee897232e4469e8b5f06ba2de46b981b11b4e2ddc54c8ce112f239ac52689d318d6316c69d8d40953328fc59e4d3b94c62a441338681193925e66b981b11cd62d7c1ae8b7912f228fc5c88d3d16be0d745bc8d730362369c5bb8ce11a762ccc59e8c6b1976316a4bcc9d3149935ce51f8b911a7a351c5cc8a0b1cd62d7c1ae8b7916fa2e245998d7312f22d8454c89d317f2302c5b18ce116ee26b46858b6d15b1342e5af835d16f239ac54c8b7d17f2047c6038c02953328fc5c88d3d1a8e2e645af835d16f22a644d68b77175a342c6d0811e953328fc6a38b99160e27845c48b331ae625e45b08a0b1532334c2f68d87147e2e246a38b99160e27845058a9919a617b42a68c5d16662e7c6b9897916c22b5c5568b911a7a2b245af835d16f2359c18980311bc2318c6358b77190204247934d8795ae2ab456489c91bbe271c6c34d679ace0f546e34a99947e351c5cc8b0717122ccc6b9897916c22b5c5c88d3d14162d7c1ae8b79099e37a454c8c6b00de2ddc7938bad09a22cec6a5863d16512a665c8829316be0d7454c8ce118b62ccc4088793147a) (ReplayFast.packedGroup 6 0x3c5a781ca1f14463b7c31f8bf306ba3c0c55e8b5b163e2c4c5dd8ac514322dc409c865713362e947038b591432300c50f8a231dbe049461b4b5996b22b945f181771756043c62d8ef118a62e525b8ca19157a2d6c58f8bf306ba287c5118edf16e229945528aa71e02371c7038eff1ce22cd449c8a4c9ce33bc47388ee29b8f2af45b88aa5037e38a2738c903143e288c76f88911ce233f46e980b501d22f625b8ca1f14462c4c5dd8abd1e062fcc1ae8b710b56043c5d28c5b1b8e287c5118abd16b62c7c76f863f12362e5414b8cb09b8f38a448e8dc69963314c7034b71943e288c5898bbb158a2af45ad8b1f1dbe18fc5d5800316e232c42228e2917d20a5c6298e069757287c5118b1317762b145d58e5f142e285465c80851869286650f8a2316262eec5628abd1756397c7818bf306ba2de450b8a15143227dc5d68b770b5604e41978cb90c42000c2468d83171e2dc4591899f17e60d7455e8bad19c22a945538e2918b624746e3499f9962267c2228ca9195a38a409089c91e262b2a589cabd1626300c77f8ea916162fcc1ae8b7916fa287c5118edf11222fe47968b689d532a2c5478ea896d324ec6ea4ea9957a2fcc1ae8b7916fa300c77f8bf897572af45ad8b1f175638a475482971c0d3aa650f8a231d522da25d5ca1f14463aa455e8b5b163e06fc5b48e069d53288c50f8ea9143e288c2e38bbb127e2b144b2802d16062af45ad8b1f17e60d745bc8b7d0a0a285c50a8bab143e288c76f87711eb92eae5d58e071c8232e40bb8a4d1c3e33042688b449c3f2af45f9835d16f2287c5118edf112238a45f485a31ce6274a720cf0317e60d745bc8a1f14463b7c2d5810f174a2ddc62d8bad1c823bc42d18e1e97572af414b81bf1c512af65f9835d16f22d8c5be8505177a2e0475889391e062fcc1ae8b79166a2eb45bb8a1f14463b7c0928abd17562b8c7168dd91d8e286c0018bc712863a9c0168e5e9c5b2eac5f9835d16f2274c50f8a2315c63b7c0928e2c943724e450f8a231dbe049450b8a151bb23b1c5818bbb0b5632e2589ca1f14463b7c0928c069757287c5118edf024a2eac55e8f0317e60d745bc8b35175a2ddc5be8505177a2dac50f8a23142e28542d58b13157a286c50b80031ac231441048bf306ba2de45738939143e288c76f889113a62a1c6e54b13986a32e40428b031cbe2c4c4e98b69044a13444c04bab980e2eea589c939143e288c76f8125150e3042781cf0317e60d745bc8b7d0a0a2ef450f8a231dbe22445898bab15c22e0475b891b1ce62e5275bcae117e60d7475b8a4d166a2eb46708c5b060a2de45be8505177a2e0450f8a231dbe3c044818a5f19e92b8650f8a231dbe04945438ee496272fcc1ae8b7916fa14145de8eff16262e026e3ca1f14463b7c5ca89031b612b9650d8a170b922b92781ca23143e3c0c7548e5e9e072c3450f8a231e06371c5628ae1141639c45d54dc79446287c6e38bba95c32b145f9835d19c22b845bc8dab15de287c5118edf018a285c50a800711c22d2c4fe8933186a32845df8afd007e2c0c6248e9b03da324a505cbf306ba2de44a18a0b1dfd2eae5f9835d16f2274c5898a4c9e072eb46018b13943e288c76f81251e913ade5118a1f1d6e2eec1a08dc7143e288c75b8bbb0af2287c5118eb717762a9c5708bf306ba2de476f830d147a2c4c65e8f0319c236ac5d58ae117e60d745bc8a1f14463adc5dd8edf061a28f45898cbd1e0636ac7988e5f141a32dc5778b4b187a287c5118eb717762c4c59f8ede97571ec40548bab028a312261ecaf51b823a6a5d5ca15143230f45d54b139446287c5894cb7943e288c75b8bbb1dbe0c345f98b03196e3adc57789fb13ee1ec46c28c54996f32dc57e81451b8e28f40548c4919c23c0c5898cbc996f3adc5538aef142a27ec50c89f7175632dc2208acd067e362c62a4b13952e390c5894f03975a2cd45b18a8b1dfe302a6e3ca23143e371a75bca15158a043c50b8aef154e3adc61a8a1f144632e458180851e62397a75bca15143227dc310848d1b062c8c5d58cb708822b32570cae1143e288c75b8bbb1e062bbc5f9835d1606130c5268b35175a25c46704ae1943e288c5f9835d16f22df42828bbd07362b8476f863f18fa27e45268b81166a2d6c5d68b1f19c23c5432b88f51c0e2e54480891d1802274a78acafd143e288c75b8bbb158a3c0c5778bf306ba285450c89f718b63c545538735181e052263eca1f1446121c1cd8edf018a323a4b8cc5b154e2b1450b8a15143227dc0878cb90c42303c24649f9890e287c5118edf018a04944fc8a731bb625c463e4c0f9b062c8c5d58cb7057e2b3275bca1f14463b7c1868eb70af22c4c58b8341181d3c0e50f8a231c423b7a796ca1f14462eec7818f2c999f15346674b45968a3c344e94cd594ce2d7c31f8f0116b625344818b1f1c0e24f468486f51985371e40888c517b1282e5be85051d612f6658b8b1296370afc5094b7b96be22445f08a3716f62c5a50eca1d14462c6a530ca0d0b72317248fca61123d3cb6796891e9e633cc448f4b6996d2247a5ddcbbb123d3a26744891e9ce339c448f4ea99d52247a753cea7123d2c4e589891e9c13382448f4ee39dc6302a518c51913b637226a0cabb1285251e54589471ba928be56f8ac311c227f45174bff96be18fc5ad8be9163e)))) (q (q (ReplayFast.packedGroup 6 0x365c5be8a3501f615341068dc10f8606f45ce8b2d1b5a332c5808f39129e2f444a68b9518162e047618e4c9d6b31146028d96949731042828d97177a24745c08bfe9cc72ebc7318731102223145c4895117c9398e47e8e63129a2e545d78c07128e292c7268b809d13269c2f48e89197722ac2e38b4094473a1c0908c0b972a30c45c08e0d18163932648ca6315363262675cc41090e33aa668ca4119a1292e47e8e63129a301c6188ed91c1a13445cb85a31495287e4998a349d0f1d1c4bf4abd9d86050403e891f17a1365e2828bbd129a2e546038b8094cf297c67a8a671b2d3c765498bf91e392d7e5068121166631725ecc19f0e8a2e2253fce4d14fe295252dca5b17b1365e6cb8b5e9e2f3c5c5af4e219c422d7a5bdcabd16f523be4778e8697ef2fdc5af4c15943e305274cce9916bd39ae4778e6a994b32945af48f991f2288c6484a7f943e29fa707ca5b1c1d269e55e89a696df2cec5b74b4994b62d22739ca1f1ce539fe55e8e7e9d0b3a145af48f791ee2d7a77ecefd19753d764778f5c9d47287c7514a0391f2280a554cabd155134964778d249d03288c7404dfd91de37f2745ce8b16bd252e59d894a9d872af47614eb39d662d7a60dca5b183537c650f8df09b6336c45af4f4994b63d22781cf031d693cfe59d8f3e971b2e345af4ead96763ab2792ca5b1e49245e55e89169dcb296c7724eef9dde2d7a749ce9316bd3a5674a8b5e9dab23bc76a4ec1957a3b02589cb131cc93abe59d8eae9d07287c7414eab9d562d7a731cb3b1cc539e673c8b5e9d3f3a7c5af49519a86254267accf516bd36ae7108b5e99fb33f45af4dfb9dfa253c4a98afd021e37ea5c2ca1f1709315e50f8c56975b36ac5d64c4d989a2eb2514cabd145134c655e8d3093ff2af44ff4d0f9a1e2d7a68ecd1d16bd301e52d8c06985f30bc5af4c39922230e25bbcb7717592f8655e8be09c4723bc7114e319e0638c2675cedf19d528de55e8a36980b2cec6024b5394b62d4a630ca5b18c12c3e47c8b0e985323e46144b1991de2c62610cedf18412ede4778bb697b73bf45ed4b5194b62d426edca5b1bb5295e50f8a569bab287c6ea4dd3943e374a6e8ca5b1ba132f647c8cbc9b9b287c6e64b379dbe1972522c911148928f647c8a3c993b3c0c64e4c9b9e06326a79ccd430665326677e8c9898bf3bf462f4c9791f2325a647ca23191d32365118c8c99172c4c6454c8791de321a641cb3b19052d064778b4098f723bc63d4c6f962631ba608ca5b127e00b4608498f943e2e647514a0f941e25fa770ca1f151624ec6ea497b96be25ec5338ee099e72af411b8cf296bb23bc643898f16b92f2e77e8a7514e62f2a77cc5f315e52e6655e89170db62e62605c9e1141a31744e1829499f300b45cc4b89957a33e45c44bad943e2d7c5d68a6718162a4c77c893b1be23ce46e580e901ea2cdc52f890314a2295c6848cfd1baa262c5588d111b7a24344b08d0c9e732a1c6014dcb943e372a605cc0b1e7204240578f269e733ce4703894d16763ce470388fd175a2cd45b18eaf17292cde3cf8b36929b2cec5af8a5f120633d4533894d19fa24f46418e6f198528665628c311c192eee55e8a371711335648989151bed3aee47c8579068228f2678cb5f11f213741498b7d146a12dc3628d1d101e33c44b484ff147a31143c9883b17253b667818a5d1db13cf65af88fd10f2297c67e4947943e251a678cb13146a1f3c6454cf999f22f825d3c8ef1cd60cb45d34a05940a366402c8cc699f3287458b4983930633e272acabd000e39540a78a3119e13c764a68f1c944f3b7c51348f9861a2d7a477c77116bd350e4188b5e9dfb09245af4b138d662d7a76fc3dd16bd288e0628b5e943f22445af49118b762d7a52dc12516bd3c0e0ee8b5e967718fc5af4bf388662fca524cd7d13fa32846db86d900ba331a4e1c9951326168c26889c297e726ac7ab4a3f94722e245a08771147d39562bd8e54957b2af45f9835d16f229244e98b3b149929265248f031206296a55eca4912362af45f9835d16f22df42828bbd16762e044888b5b163e04247034b3b9a5e3c0e5f9835d16f22df47818b3b143e288c76f81250a0a2ef460f8b5b17022dac5248bd917f22af46d98d331c0e246c0848e2697b32a1c4a08b5294b7296c50f8a231dbe2244544893b1312315c5ec4a4994923c0c5f9835d16f22df42828bbd16d62c4c60f8b3b1c1a2d6c5fc879f12763bf450f8a231dbe22446e54b1394922fcc1ae8b7916fa287c511891f16262fe462588f111e6350c3218a5d11de312c5448a1f14463b7c0ee88f91e792c4e6978c0291f3287c5118edf112237c2524ca4917e60d745bc8b7d0a0a2ef46978b8111f1292655e8f0317e60d745bc8b7d0a0a2ef45b58db31a6629240578e0691f32af45ad8f01163e02bc7034abd97e60d745bc8b7d0a0a2ef45b58f03157a23e470688fd143e288c76f863f1d5d23e647c88fd143e288c76f8a5f19e923e647e8a1f14463b7c31f8eaf1e062af45f9835d16f22df42828bbd16d623e447e8a67143e288c76f8e0d1b2f253449e863f1906330c67e86f51b2e342255ecadd143e288c76f863f157a2c4c5ca891b14b6240c67e8ebb127a320c6cb8cd496272fcc1ae8b7916fa14145de8a1f14463b7c5c68b80957b287c5118edf0c7e3cfa78bca6311fa) (q (ReplayFast.packedGroup 6 0x38a474481bf1c0d293e52780a9147928e64ac8b7906ba28e44bf4efd9dfa2e4a58ccb19171128e651c8bf512b228e45768b7906ba382c5f28b5b183e3cf452e8d2f1206382c4ac8b7906ba2f9451c8b5b183e34bc79e8aed13ba246c4e48b9515ea26a44728c0317f226e462049039e02240c67e8db117ee2bfc5c98a471076283c4d58c4117f2300a5fac1bf17e926ae4ee8433135626ec5f949b98aba26e2576cb7906ba142c7058be516b639e45ca8f0115ea2bb44e489c5138e0a5c60f8d5714ba39e45ca8e0b06ba2f940048efd083e03745dd8bcb14c62b4c2f98c9b1712291c3b28d43141e293c58685d51b3e377a6a1cd431c65355e5c98a411076355c4ee8f569cf3297c73c4a3992b22de41ae8b5b163e3a247034af595ea0d9c1ec8a3514722c4c3e7893f12d228fc58c8469171126a64d48f5695db2de457680fb0df228d4527809d0f9e01ac63784df1915312e7448e0691df24fc45588ee9e7b2d6c60f8f3d18962fa24acc95914ce2bf47568a4d16b638c44ac81bf1d5938c66978c1e949b29344e989b51e02297c5ad8e31037e307a756cb5b163e381c4ac89b5129a3c02533c959136a3c044818b5b163e299c4ac8ead16ee2df45ad81bf183e3c0c5fc8d2f1805299e5338e069d5b3ab44ac89b51e02240c5be8f1d16b635542858433037e307c4e789591d5a26d47808a5f120633d43658cfc939f273c47b8b5b183e26d47808a5f120624ec54489891baa315c1fb8b99122e38245e68b3c91ef2fe46018b2f11ed35564ac89b51e022d6c58f894d1c0d3c0e5ad8c1f136a3c0c7804b2f9356142c575800d173a239459786171aaa24e45468dd11dde2c0c49b8c690f8203ec4f44ead975a256475689b51e022d6c74c8c1e9e7b2d6c60f89b51e02297c4818a891276262462b8b889d5b25645ad8b1f1d5a2eb44ac89b51e7a3c02756c1bf1c0d25665ad8b1f17d225647568e069cd700545c449599c520a5c4ac4eff97ca3bfc4d3495997d22d6c60f8959149a312c4e9495996b634bc60f4b2193ba142c2198b2117e52f6e5ed895912fd2f6e5ed8e6b170227445398e931296278453d8bbd0a0a2df455e8aef18822a14620894b12fe2af47828e0316e52a165d78a8514aa250c0038b4b126628d47918e8093c329ec5de850512962af44f08afd1b0625644bf4d8392fe2ab45048579175e3c445698f0512d6327c7018d8313fa334c6208cf30bda378a4e8c9d115862ebc2bc8bdb1cd62e044e88abb14aa2b0c5d78ac118620d041de8023192e29b453b8a9718722e245f28c9d1c2127464e8895912fd27465ed8e6b17022ef42828b7d12962af44f089d114aa3c145d783410af20ef464b8a6d148a2f6c7358b81177a14144e88f05175e15e447c4a459882008c5228ae702b63724687800709fe2d2c50f4f05929625fc5048aad1bde2af457789e51e222b4c7828beb12fa2f046918d2d1b6e37a458d87e1159d3c164bf8ad31e2228245568abd13c227946208beb16e625f42678b4b1e0a26946968e55135e39225e0c73f091a327c65086d917812c6e58d8db693a3252c4bf8bdb1cd62e045de8505157a27444a58bdb1cd62e045de850516fa2af42bc8de10af223e26f0cc411286001c5a58933146a100474049d1975e380c6c18b731881360e4bf8ad312963c445048abd13c22bbc4a18beb000e2f1c4be8d831b7627445178ed11bc1380e14a8bc7128523e624383411d2629dc47c49d194120a544e88db49cd7130c5a4494b929639ac4d3494b934e116c4a58e03109a2542735cbe51dff225422d8eff12ea2e2426e8e6a9dff24fc76a8c87065a2e225d3c57b0a32247a5edcbdb175e2d6c5d38a5d1dfe307a5d3cb5b174e3bfc60f4bdb97b626d40578bfe97b7382c5e88ec115863c044818a5f19ea2bac4bf8ad317b6269c7888a6b941229aa5d3ca91070a32725edc8951c162f945ed89751c1624fc4558ba718f52f6e5c483571cd5298e53183c717b53c46236897e9d133a247888add157e2b0c5e2894d11f92b7656e897e91fb23f459d8c5291fb3ac45ca4add9d122b744d38a311e2228344ef88fd15a611b47598b5f16e60a5426787c31b6e35f44fe8aeb00ba328464f8e8b0db229346018cc71386274c5fc8b931e2e31125b9ceb308da28344ef8cd308da2b4c5568a0d13be17b411b897d159219845b98c5c9d67198436a897c9bc72b2467781f91bc53c467398f111be228c47598e8911fa24f46188e63177a295428282d7129a38342e48c8316fa1cf44308c45146a2ccc07d85ab02723c7c7844e63970225347314f098e223c22739c9151ce5398e7058b951ce72f4448b8e72946328c46208505177a398c7888b811c162f4448b894d1ce62e52731ca311cc61cf46268bad10c228d41068add134e2bd407d8ccf188214145de8b6b11fa3abc4a68b9516c62e0459a8b8d17f2270c7064e6391fa24f46414a31927a202447e8c829453000c0d78ad308da28244d18db49b1f043c68a897e96bf11b457984cf16bd28be4ca8993193e28bc001848d02ee363c5148bc7141e28c46cc814f139233b256ec5e911fa24f46414a2f8af628ba744cbaf1d122ebc6038add1cc62bd439e880910c2292c404873d180e3b6458683f7102223145c48be5122624546cb8c4514463102525ca4b11fa3ad447e8c051d0e28344a38c071db2) (ReplayFast.packedGroup 6 0x2d6c5858baf180e2b145858baf07ee3b82562ce4d17012c2e4bf8b6316162b1478889df1d662cd45cc89f515a628245148bc71a2a3acc5048d231e22277c310848d169631746698d2b07aa2a8a68acd151b1e2bf42d58b77188a31346718b931d2e250c4798bf896172d6c6918f1113be3acc585897f141233bc631897f046e25f456485ed14122ab46918f1113be3acc4f38b5b12fe28245698b0b1a463c444ef8eb313fa36e441d8aed099e31743348c9f14f62afc6e78df11701279e3e18d2713cd318e6698c631be22e047588b51178933be5b18b5b16162cd45cc8c450a0a2fe45de8b511701349e1ec8c5c95db349c57649e793ce33ba631cad3099e1f0c5a58d2719a227f46318dff1bbe25f2585c97f158627946918f111616277c75989f5155a2b4c5048a6b17d625f46968eb312862cac5074d2d9d2e34b475e87e11555283e4c98b5b175e283c5ed8ac31caa268c5d78a0f158639544bf8ad1175e3c4479289a693472e045de8505188a2ccc568897e9a47348c4bf4ea39ce6245c7518e0c9a473c447598a0913be348c669823712fa17b46c34d2394122b4c7888eb31732133c3e189fd158e348c5de8df11c9a141455f8b7d188a310464f8cd115fa23cc5c94d2396c62d6c75989df158e133c69187c313fa3c445698a091b6e268c14a8a31164e246c59a8b9916d62e0449c8d2f182638347038e7317f2311433489a8927328245698f1113be3acc49c89cb046e334c3e189fd193e29ec5a949cb927228245698f1113be3acc4be89cb15a63c4475987c313fa327c53d8dce9397334c4e5848d193e29ec5a94ac7852a2f1c2678ad3155a2b1c5618943138a34b24e5c9df1d7a272c6954c13982634cc7398b1e9b9f11dc6e748f3801223cc4788e9f083e39cc49d8bcb18be298c6e5895301d2260a6f8cdf11c9934ae4bf8a09155a08dc2f6897d159234aa7aec9770a5a1b6c7ae8965190d255666a8e06966f253c4aa8b369d8332f47608ba717a132f65ad8cbd16fa14145de8a1d175d32f65ad8cbd175e301c54d8e2317ca37346208b99188a3acc4d385c7161a24c449b8975148e2e244bf8a2d14060b241498bb71932301c2ae80a1082630a467e8d1d10ba30c46fb89ab1c0d2a6e2828bbd1701388e75989a7161a388a50ecc071701373675989a7161a25dc7114b7b96f637344ba8a1c947b2a3c6084cbd975e2c3475989a70b8e32f451e8b99177a14146228b0d1d66269c2e38a9b17262de46928c991976301c4bf8a350a5a20ec6208c3119aa0b5c07d820d1c0e27745908daf15fa293a51eca55147a306c03d8c3119aa38447448b391c0d32f65ad8baf180e2e0264cc5e919752a6e4a7895315361e4c64c8a7319793ace7598baf157a36ac7268a8b161a24ec6ea4dab96b6301c5c04b9997320e6c6d54a33948228ca6d5cdab1cd62f945c489eb1e922f6c726893b01d2374a742c93b01d2374a735cdab1cd63d245de850516fa27ac5cc8e8517262b544c2897d16ba269c7888e7f17b62f543e189fd1bfe29fa4f5cdab17a23d245ed89171c992f567358b5d134e3c4473f8b9917aa08dc4f54e6b97ca3d245ed8e4d175e39ac5cc8baf1e922f6c7268a93170a24ec60a80f512f52e165f28baf1e922f6c7268a8b170a2e22735c15d1cd539fe5f28bd116ba269c5cc8b0d1cfe2ebc5fe8b8905263aea6d5cb5d134e2e642438dab1d2a3acc6d18bae9d2b2e6474a8905090e289c6178c311c2225fc5ae89a71e922ef42828ceb141a24544898b7d1bf636ac5cc8905090e289c4978f4917b639345458dd49bf72ebc5698dfb143201747108b929b572c345cc8e95120a121c5138c2f12fe2d744d38f49177a14146758a0d122a244c5ed8e4d16fa36ac6478b9315fa290402e8a1907ee2eba50ccf11143237ca5aecb5b1e922f6c7268b99112a25dc33b894916ba321c0cf8b8918422f92647cc8f12d2323274bc4cf1d2e2f027a4cb5b1e922e026e6c93f151603846e6815b18f537c66f88a5497332d6c5ed8f49170239345cc8b5b1e922e045ed8e4d12763b945d78a8b07ee3752577c19f12ea31ea772cb6316b625fc5048bdb166a3c447598ee516b62b4c57784cf0f8636dc6be89fd15d63d245c08e4d177a24ec6f8850514aa2df46208abf1bfe017464f8ca11a622e4c57e86d9130a36646638aff1bf62f2c6dd8be49dcb2dcc620850517f22ef45c08a871dc936ee6e58b4181d22e225ccc9a717322254455845b16812b4628c8ac313b6053c6e488e113fa183c6cc8d27136a2b4464f8ca11b761b6402c8a051e9e318a502c5191586276c0a78dc911c235f430784d1140928f61de8a3c9327264c4ca8cec9d8728445e88ec3188e2fac4be4b1f978a399a5b1cb6316b5298e0048a6296b72d6c58f89591e0225344ac8e290212382a4a6c94d1c0d25665ad8b1f12b2246c79f8b9492b3381c0578e0b9c1625645bc835d17ca2fd479e8b5b183e28e45e88b1f1d12381c76a89dd18062fe46228c41109a3bfc2dc890314f62a445dd8e7f12fe3c445068ad316e625ac2678a490f85300e6018b5b17ea34bc60f490394ba327276ace0b12b22de41ae8be517ea3cf45ad8c1f14723a546228bf91a5e300a58cc52d127e22ac58c89770a5a3b52576cc631d792fd65fa895916f20d745ad8b1f1d120a5c7034bf592b22de41ae8b5b163e))) (q (ReplayFast.packedGroup 5 0x291c5c48533194a280c52a8d410c1e2b5c2b5879317252a3e5ad8a57175e2e045478c109d0f25fc5048e870242283452b8cbd18ba28242ae8afd1d0e04843e18b9d181131764ef8c5c95fb2d6c7438a57175e25fc57e8a7b15162a3c5c0891f1c992bf65ad897f15fa3a1c5048121141a295c65e8baf161e25fc504855d1d0e04845068a57197a2ebc0d88c9714fa36dc2678c5d126a374264bca57175e06c457e8c9712de376a587cb81177a14145be8b0f141225fc2ae8e870242283452b8cbd14fa36dc26789df18b92c3e58783f7118a311c7268953129e351c64884cf14662e4a623cbe514ae2ebc5048a471712311c0ae8e4c94af2d6c5b18b9914ae2cd456f8bf9188a2824599897f15e6133c7268b8116e63c944d34adf94122b7c4d38a0d1d822b0c7888beb13b627944bf89f5155a2b4c5b98ac712fa2f045a589b1134a39547244adf96b62e6456f8c450a0a2ef47928b8095bf2b7c5998ec112ae37bc4bf8ad317812b7e5998a0915e625fa5e0c60f1586350456f8bc094af295c6188a8712822d4a52bca57134e3c445048a0d1d662e64741891717a22fcc5af89e314c22ce42678e1114ba1b9c613850b193a2ddc06e8b93146625fa5afce83122e312c5e84e8397e62d6c52b89a71d6628245cc8dd51d0624d42828c4516be25fa5f9cb5b14ae269c7598a0917322a1c5c08bbd0a0a31144ef8b5f12fd295e4bf8b5b14ae2c0c0168c3117322e045de8505188a2fcc5f28bd917a22824739893b1d4637dc2d58e89169e381a5f9ca0915e623945f94a5796b628245cc8a57170230c45de8505188a2ccc5748be512fe2bcc4728bf3989627745f94ae991562d6c574894917b22bbc7428b8894af2a1c6084b7b975e171c5bd493b9276295c53a8dd31d562d02625ccd518952b5e56b8a12923f28245088ec117d6311c48f8ec294132d6c5cc8a09161631142828bbd17012c2e5ad8a091616269c5c08bbd0a0a31044bb8b1917c925de5ad8b0b134e28245c08bbd0a0a31044bb8b7d19a623bc5d78ac316663b044bf890515a62cdc517800909ae2e4a477cb5b14122c2c4d385c717022ef42828c410a5a23ba669ccd31616269c49f8ac51eba2f12669cc410a0a2d6c5048bbd17012b165ad8a09177a2e02504cb0b1e4a269a585cb5b16162ebc6038a09188214145de8b8094132d6c5858baf12fe301c5048eb317322b145c08c31177a14145be8c451d0e334c2678cd11df9334e6a38cd307b22f84518895517a1334e5ad8b9916162ebc4bf8c07158a2e045de8505188a3a1c4f28a09155a277c7598cd31a8e08dc2a685ed12fa2c5c6c38ad71ace20446788db4958b) (q (ReplayFast.packedGroup 4 0x274c5be85051cce34bc5de8c1f1a662dac5cb80af16dd2eb64e989b5180e34bc5d680af0b4638047aa4c0796fa14145de8b5a936b26d44e9c9d3180e2d224e9cb7d0a0a2ef45ad4b499692296c4e94b4996922de24e9cb7d0a0a2ef45ad4b7996f2274c5b14f5597323d52700cb791c012eb65bc8bac96fb2de45be4b5b97022d6a5a4cb4912262de45be85051a82389c0848d409c4f08945de8b6b1a5e389a6a0cd4113262cac5bc8b6316fa14145548e0e9a8335045bc891d16fa14146978bbd16d6134473c8e0c9a832de45b18b7d0a0a2aa46a0814f16ed35064c98b2b1c1f35047074aa9805a2aa25bbcb79175a2df42828d2f16ee29ec5608c61177a381c5b58db31a652dde5bc84c316ee256c4ed8b031b92001c30789ff14223be47a78a371a622fac67c491396f22df42828b5b177a2e025a4cb4916b62de45be8505177a2e025bccb7917330d745ad8b99122631142828bbd14ae2ebc6038b809227244c74389a714ae2ebc49f8a8f17a202bc7268a8b01c237525e8ce87134e2f4451e8c311895244e74389a7151e2f444898915147a30c47288b7b021239344c781bf1c192dee74389a7147a30c474389a718962f424c7ce87131d28f652b8a3d175d2f465478a5717a22dec7268be5177a14145be8baf0b8e32f4504897f1bfa) (ReplayFast.packedGroup 1 0x5438b7d16a62df44a08b78950f2df45438b7896fb2df42828bbd16b52de65bc8c07175a274c2d18905136a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40100000000040081060000008000040482000000040400800500000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40100000000040081060000008000040482000000040400800500000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
    exact eq.mpr (j16.mpr trivial)
  have b4 : plus l z d 4 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j1.mp) (eq.mp a))
  have b16 : plus l z d 16 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ _s 15 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
    exact eq.mpr (j4.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b48 : plus l z d 48 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ _s 47 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ _s 47 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  exact peel_all [5,8,32,34,47,58,66,97,103,106,114,135,161,162,168,175,186,224,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b16,b17,b23,b29,b33,b48,b51,b53,b57,b67,b80,b81,b84,b87,b93,b112,b117]) rfl
