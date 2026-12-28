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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 92919001391241)) (leaf 4522421)) (.fork (.fork (leaf 4440533) (leaf 473711993635)) (leaf 1148880900271092483463989821520))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332287348821)) (leaf 136905372803301)) (.fork (leaf 4588017) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 35738356146207)) (leaf 911196408632676376074215096368)) (.fork (leaf 647) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 693292363247137775041065943048)) (leaf 139104127393965)) (.fork (leaf 55073325) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 881482221023039860632889884708)) (leaf 4506061)) (.fork (leaf 51407077454) (leaf 475322802985))) (.fork (.fork (.fork (leaf 470893077275) (leaf 48934106112023)) (leaf 85218258313243)) (.fork (leaf 105015642808479) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 14844950634499)) (leaf 120407194820635)) (.fork (leaf 117111747322053) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 633)) (leaf 119311441764553)) (.fork (leaf 35738356211759) (leaf 846815668756404478836625522758))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 55974555)) (leaf 54303183)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4555257)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4563499)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4588027) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 1084509830141125496230477217846)) (leaf 4555181)) (.fork (leaf 464852542219) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 140203907735783)) (leaf 4522389)) (.fork (leaf 4276533) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 85222151577731)) (leaf 132505178546321)) (.fork (leaf 673482905652448238364382035976) (leaf 56711925))) (.fork (.fork (.fork (leaf 4489723) (leaf 86322064891931)) (leaf 1084509830362490931463398277174)) (.fork (leaf 112711552868493) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 625)) (leaf 110512261111943)) (.fork (leaf 45636067449) (leaf 4456873))) (.fork (.fork (.fork (leaf 4506083) (leaf 54499815)) (leaf 55827081)) (.fork (leaf 1129071441495703231432567619656) (leaf 4489729))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 931005867666333557035696324664)) (leaf 122606352326811)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 47832447000599)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 44535522664463)) (leaf 4596271)) (.fork (leaf 4374813) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 846815668756377456688769843222)) (leaf 45501833335)) (.fork (leaf 4473267) (leaf 4571545))) (.fork (.fork (.fork (leaf 54352341) (leaf 138005287166179)) (leaf 58384669)) (.fork (leaf 841863304062539150880236142612) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 139105067032699)) (leaf 4497955)) (.fork (leaf 121510062301325) (leaf 4424141))) (.fork (.fork (.fork (leaf 4243787) (leaf 5021876)) (leaf 140204444672231)) (.fork (leaf 53332287348809) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 4358445)) (leaf 1158785629363639204299945443412)) (.fork (leaf 57105189) (leaf 4243813))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 119311441666201)) (leaf 62128917192781)) (.fork (leaf 635) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 762606125262424593148619816980)) (leaf 4227353)) (.fork (leaf 54663675) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 1247920940039705221737177874552)) (leaf 4571537)) (.fork (leaf 437334549187) (leaf 119311039013061)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 1267728283084220674327277469824)) (leaf 439079592649)) (.fork (leaf 58384725) (leaf 55990941))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 836910939368709853920291733522)) (leaf 121510062301261)) (.fork (leaf 1163737994057491022556762914902) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4243717)) (leaf 70926889607285)) (.fork (leaf 141304358985951) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 55450203) (leaf 53331750412305)) (leaf 106114751766697)) (.fork (leaf 4522457) (leaf 141300197744801)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4292973)) (leaf 931005867666333555936184696888)) (.fork (leaf 96214716899371) (leaf 1267728283084220669928156954752))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 136904835899561)) (leaf 38655893521)) (.fork (leaf 114912858284177) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 70926620958809)) (leaf 4571527)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 109410601984131)) (leaf 172))) (.fork (.fork (.fork (leaf 467537224469) (leaf 70927023808609)) (leaf 111610833232003)) (.fork (leaf 53332555767837) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 62127843434573)) (leaf 66526426865737)) (.fork (leaf 827006209980988204657079271438) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4309357) (leaf 66524279119897)) (leaf 792339655980340863884071403552)) (.fork (leaf 4424105) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 1049828770395719859609753681960)) (leaf 57645927)) (.fork (leaf 42334217707533) (leaf 4211015))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 134705544192197)) (leaf 871577492225609516479488393296)) (.fork (leaf 4473335) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 141303956299993)) (leaf 114912724066449)) (.fork (leaf 1079557465668652625655670014100) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 58384741) (leaf 4292941)) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500755017) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 441898509007)) (leaf 99517413531813)) (.fork (leaf 120407060602907) (leaf 4227441))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 56875785)) (leaf 4325755)) (.fork (leaf 52212482138) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4243829)) (leaf 1084509830362490931464203714614)) (.fork (leaf 48051224604) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4374849)) (leaf 767577834835439091427274276886)) (.fork (leaf 37934560485379) (leaf 119311039013063))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 4374837)) (leaf 98)) (.fork (leaf 4489679) (leaf 114909770817679))) (.fork (.fork (.fork (leaf 4276583) (leaf 4366867)) (leaf 1138976170883411369896696709196)) (.fork (leaf 473577759523) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 62126769446957)) (leaf 461765157637)) (.fork (leaf 136905775308983) (leaf 4391245))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 7129)) (leaf 827006209390692394298373619726)) (.fork (leaf 56531679) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 478275953455)) (leaf 139100905971885)) (.fork (.fork (leaf 132503030849709) (leaf 4407779)) (leaf 4424117))) (.fork (.fork (.fork (leaf 460020114175) (leaf 139104664461493)) (leaf 42336097181701)) (.fork (leaf 464449839883) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 53286355050)) (leaf 53331750412361)) (.fork (leaf 4530727) (leaf 133))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 99509896421429)) (leaf 1119161876109595754168954421316)) (.fork (leaf 4555201) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 124807791796355)) (leaf 464718308107)) (.fork (leaf 128107132035269) (leaf 4555265))) (.fork (.fork (.fork (leaf 54696447) (leaf 88521357615247)) (leaf 846815668756404478836625424406)) (.fork (leaf 132506789388457) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4555237)) (leaf 87421443301511)) (.fork (leaf 4407767) (leaf 451160662759))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 132507057823917)) (leaf 141304358985919)) (.fork (leaf 106114751783085) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 51132727140421)) (leaf 4456887)) (.fork (leaf 1252872095844639916863203786938) (leaf 460288582399))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4342101)) (leaf 4227333)) (.fork (leaf 76425118900227) (leaf 113810124955783)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 61029808201775)) (leaf 53332555767885)) (.fork (leaf 95115071037453) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4538779) (leaf 4473285)) (leaf 1064700371882249584611865968782)) (.fork (leaf 458812007165) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 114912455614661)) (leaf 134702322458677)) (.fork (leaf 132506789404841) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4211031)) (leaf 4227357)) (.fork (leaf 88521223397517) (leaf 114909770817673)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 673482905652448238364382052364)) (leaf 105015105904687)) (.fork (leaf 53823291506) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 33538661785629)) (leaf 4489627)) (.fork (leaf 1119166712108040132263515553860) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 53332555735117)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4587973) (leaf 585)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 96211495673871)) (leaf 101717107974313)) (.fork (leaf 57613155) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 443375084243)) (leaf 4309253)) (.fork (leaf 4587981) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4325659) (leaf 66528037642313)) (leaf 463241732871)) (.fork (leaf 64327403610181) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 451026428647)) (leaf 827006209981051255601953816590)) (.fork (leaf 4473317) (leaf 4235779))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 65427854876743)) (leaf 56138415)) (.fork (leaf 931005867408065628105368862776) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4325753)) (leaf 46843117578)) (.fork (leaf 50601672770) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4424185) (leaf 437468783299)) (leaf 114912455598217)) (.fork (leaf 1059748007188411278803332268172) (leaf 96210421899279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 43891023967)) (leaf 53331750395977)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 58384767)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4522401) (leaf 4407755)) (leaf 841863303177095435342177665044)) (.fork (leaf 70927023825015) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 438945358537)) (leaf 4587989)) (.fork (leaf 141300197695649) (leaf 478410187567))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 29139004465157)) (leaf 24740957888517)) (.fork (leaf 4342047) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 53332690001999)) (leaf 1247920940039705215139034103928)) (.fork (leaf 70927023349823) (leaf 4358465))) (.fork (.fork (.fork (leaf 4325757) (leaf 812149115899509319876720754696)) (leaf 31339772813337)) (.fork (leaf 4211023) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 92919001325703)) (leaf 4342043)) (.fork (leaf 443643552467) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4555255)) (leaf 85221614641283)) (.fork (leaf 132507057627309) (leaf 4309323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4456951)) (leaf 68726792233005)) (.fork (.fork (leaf 4424177) (leaf 4276581)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 649)) (leaf 30238650343447)) (.fork (leaf 4342091) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4522453)) (leaf 443509318355)) (.fork (leaf 575) (leaf 4227345))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 53332555702301)) (leaf 4309293)) (.fork (leaf 4587985) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4358523)) (leaf 132507192058031)) (.fork (leaf 822053845287203943693542834188) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 4227393) (leaf 130306155323589)) (leaf 74225826193411)) (.fork (leaf 70927023611969) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4292989)) (leaf 121510330736837)) (.fork (leaf 66526426865689) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 62129856897071)) (leaf 476799378221)) (.fork (leaf 68727329169461) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 708149458509379421723259224078)) (leaf 54494462076)) (.fork (leaf 58384665) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 58384737)) (leaf 91819355463811)) (.fork (leaf 1228113899115946189564484649072) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 119311307448473)) (leaf 4530727)) (.fork (leaf 4276565) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 141304224768237)) (leaf 822053845287149898848545570828)) (.fork (leaf 48933703852101) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 1163730740281207899548793618518)) (leaf 134705812644067)) (.fork (leaf 4276505) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 42145980485) (leaf 58039191)) (leaf 4358451)) (.fork (leaf 4210975) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4424089)) (leaf 4407799)) (.fork (leaf 693292364427837485998026178580) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 106115288703129)) (leaf 114912858317003)) (.fork (leaf 940910596906454227163330347068) (leaf 96211495690287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4522393)) (leaf 4309361)) (.fork (.fork (leaf 42682916941) (leaf 112705378295877)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 136904835915945)) (leaf 134705544077493)) (.fork (leaf 99509359501333) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 57990033)) (leaf 56171187)) (.fork (leaf 106113677861009) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4440525)) (leaf 132505178595473)) (.fork (leaf 130) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 26)) (leaf 68725718556749)) (.fork (leaf 623) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4292893) (leaf 4440501)) (leaf 4505997)) (.fork (leaf 58399683) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 103915728511021)) (leaf 130304007577645)) (.fork (leaf 4456839) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 4571561) (leaf 4276569)) (leaf 5218911)) (.fork (leaf 100615985488007) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 57809787)) (leaf 141304358985975)) (.fork (leaf 4374801) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4538837) (leaf 55040553)) (leaf 61029942616163)) (.fork (leaf 95117218521101) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 97318390276241)) (leaf 639)) (.fork (leaf 1247920940039705221736103870584) (leaf 4407751))) (.fork (.fork (.fork (leaf 43756789853) (leaf 54843921)) (leaf 110510650499207)) (.fork (leaf 48934106505241) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 911196409186092210183895384112)) (leaf 140204578857083)) (.fork (leaf 100617059377319) (leaf 58384695))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 69823216607263)) (leaf 106113677910169)) (.fork (leaf 583) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4292891)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 4235779) (leaf 470624609051))) (.fork (.fork (.fork (leaf 57056031) (leaf 70926889590881)) (leaf 472369652513)) (.fork (leaf 792339658304644129070137081888) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70927023743041)) (leaf 5014110)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 140204577906811)) (leaf 5021748))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 861672762837914890463374573596)) (leaf 1148876064014398190837610709072)) (.fork (leaf 4325697) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 118209782145159)) (leaf 4538785)) (.fork (leaf 140203907735727) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4506057)) (leaf 56630151028807)) (.fork (leaf 4473315) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 50064736314)) (leaf 114909770817677)) (.fork (leaf 812149115309177476872504115208) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4358521) (leaf 62125695688749)) (leaf 118211393167559)) (.fork (leaf 136901614297269) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 454113813233)) (leaf 629)) (.fork (leaf 56187573) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 49796268086) (leaf 56515293)) (leaf 4325657)) (.fork (leaf 4243763) (leaf 132504104607917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 88521223397525)) (leaf 1183547452611514839355532492894)) (.fork (leaf 4243837) (leaf 681))) (.fork (.fork (.fork (leaf 4506097) (leaf 97318389293101)) (leaf 53332287332425)) (.fork (leaf 4260169) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1218209169838954549289179250796)) (leaf 136904835801289)) (.fork (leaf 70926889607261) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 48453926946) (leaf 135805726941411)) (leaf 141304224751809)) (.fork (leaf 871577492225609516479488393248) (leaf 4571553))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 56154801)) (leaf 40669405231)) (.fork (leaf 4522423) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4407727) (leaf 135804250415303)) (leaf 69826438291503)) (.fork (leaf 4424129) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 127005338443943)) (leaf 70927023743073)) (.fork (leaf 128106594902153) (leaf 463107498759))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 53975463)) (leaf 48185458718)) (.fork (leaf 55401045) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 121509793800333)) (leaf 615)) (.fork (.fork (leaf 69827243728991) (leaf 4243805)) (leaf 4276563))) (.fork (.fork (.fork (leaf 601) (leaf 140204578889967)) (leaf 55958169)) (.fork (leaf 88521223381137) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4538765)) (leaf 57088803)) (.fork (leaf 55528894341157) (leaf 4243789))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 118211393151111)) (leaf 87421577486363)) (.fork (leaf 935920755438411884356153589818) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 133605898084451)) (leaf 66528440279095)) (.fork (leaf 47834058006599) (leaf 4522493))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 125908377215173)) (leaf 132506789159081)) (.fork (leaf 132505178595533) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 127008827564131)) (leaf 45631544647683)) (.fork (leaf 61029808365639) (leaf 39192829977))) (.fork (.fork (.fork (leaf 450892194535) (leaf 110512261243017)) (leaf 4243739)) (.fork (leaf 473846227747) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 101717107974297)) (leaf 4407759)) (.fork (.fork (leaf 69826438291535) (leaf 4473257)) (leaf 4473223))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 34636696870927)) (leaf 250)) (.fork (leaf 1158785629363652716749034520660) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 66524279136309)) (leaf 4440573)) (.fork (leaf 99515801968661) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4374809) (leaf 464584073995)) (leaf 55433817)) (.fork (leaf 138003407855771) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 134702859460661)) (leaf 48934106603603)) (.fork (leaf 106115691372719) (leaf 47245819920))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 128107668906183)) (leaf 53332690051153)) (.fork (leaf 53959077) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 767577834835439091427274276902)) (leaf 822024830477183337389646970892)) (.fork (leaf 69823216672815) (leaf 58384765))) (.fork (.fork (.fork (leaf 4538769) (leaf 931005867666333557036501762104)) (leaf 43488321625)) (.fork (leaf 69826572574767) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 53331750363153)) (leaf 66526426767385)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4489665)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4571575)) (leaf 56892171)) (.fork (leaf 4456905) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 1257824460501553204927940493436)) (leaf 87420906365063)) (.fork (leaf 68725718556701) (leaf 56498907))) (.fork (.fork (.fork (leaf 4587983) (leaf 57629541)) (leaf 4407803)) (.fork (leaf 140204713140347) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 119311441764563)) (leaf 4587977)) (.fork (leaf 4358513) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 121510330736797)) (leaf 473980461859)) (.fork (leaf 140204578824383) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 121510330671253)) (leaf 4358525)) (.fork (leaf 4374789) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 1129071441495734758279226654792)) (leaf 96218610196615)) (.fork (leaf 35737953558581) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4473305)) (leaf 127008023044231)) (.fork (leaf 4276601) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1049843277800703140339202981928)) (leaf 452368769771)) (.fork (leaf 68727597867061) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4374835)) (leaf 1138976170883411369896697167948)) (.fork (leaf 44) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 53926305) (leaf 58384705)) (leaf 4391281)) (.fork (leaf 70926889525345) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 66526963769429)) (leaf 124808194449539)) (.fork (leaf 4391295) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 140204310323383)) (leaf 67626341195803)) (.fork (leaf 83022322917507) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 53332287299657)) (leaf 62128917192777)) (.fork (leaf 4211071) (leaf 4276531))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 458677773053)) (leaf 52228882915351)) (.fork (leaf 72019286728707) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4374811)) (leaf 114912724033613)) (.fork (.fork (leaf 53332690051161) (leaf 62129722695761)) (leaf 4325717))) (.fork (.fork (.fork (leaf 4276485) (leaf 4342041)) (leaf 53942691)) (.fork (leaf 4522497) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4489633)) (leaf 70926620958785)) (.fork (leaf 136905641205941) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 56367819) (leaf 53762445)) (leaf 54680061)) (.fork (leaf 58384761) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 58384753)) (leaf 4407731)) (.fork (leaf 4571573) (leaf 55777923))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 117110136348821)) (leaf 671)) (.fork (leaf 100617059360903) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 58384671)) (leaf 58384685)) (.fork (leaf 53332689936415) (leaf 4587979))) (.fork (.fork (.fork (leaf 122) (leaf 1228113899115955198962762645616)) (leaf 56351433)) (.fork (leaf 52883652708) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC true 6 3 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1030033819615609698665949691936)) (leaf 58186665)) (.fork (leaf 56548065) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 64328745918563)) (leaf 4596271)) (.fork (leaf 56630687948871) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4489713)) (leaf 53332690018385)) (.fork (leaf 137997233119323) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 125909316690019)) (leaf 1178595087991454503742496538716)) (.fork (leaf 105015105871919) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 109411541508227)) (leaf 4227413)) (.fork (leaf 44535388905489) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 51809779796) (leaf 46173003905)) (leaf 4456945)) (.fork (leaf 99517816021045) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 136903762043093)) (leaf 140200686117039)) (.fork (leaf 58022805) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 4407791) (leaf 53332287348761)) (leaf 136905641074869)) (.fork (leaf 4309265) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 48934106603545)) (leaf 124801482793059)) (.fork (.fork (leaf 67626206978075) (leaf 4456849)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 673) (leaf 4571571)) (leaf 55056939)) (.fork (leaf 29138736029701) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 807196750615330164414538596358)) (leaf 136905775440087)) (.fork (leaf 1134023806189555049689116655690) (leaf 54483429))) (.fork (.fork (.fork (leaf 476933612333) (leaf 1168690358751333829216279134296)) (leaf 4211047)) (.fork (leaf 55530505150469) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 65427989127267)) (leaf 46732801122309)) (.fork (leaf 4227437) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 53332287234073)) (leaf 4473301)) (.fork (leaf 458543538941) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 4538773)) (leaf 454248047345)) (.fork (leaf 68727060930605) (leaf 4456913))) (.fork (.fork (.fork (leaf 4571585) (leaf 87421711769627)) (leaf 70927023808625)) (.fork (leaf 1267728283084202655529647472768) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 140203773255855)) (leaf 645)) (.fork (leaf 134704738771141) (leaf 4342113))) (.fork (.fork (.fork (leaf 4276597) (leaf 138005018534011)) (leaf 96218475782191)) (.fork (leaf 69826572574823) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4211019)) (leaf 4325661)) (.fork (leaf 4522451) (leaf 442032743119))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 62129454243913)) (leaf 851768033450220264447797690392)) (.fork (leaf 101716973658265) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 136904835670185)) (leaf 53332690001951)) (.fork (leaf 457201197817) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 57285435) (leaf 4555261)) (leaf 1129071441495734758279361364040)) (.fork (leaf 56908557) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 53331750395921)) (leaf 96214716899343)) (.fork (leaf 641) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 44964896879) (leaf 980510172086854270676569718796)) (leaf 57731139264581)) (.fork (leaf 4309317) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 141303419314385)) (leaf 139103053652125)) (.fork (.fork (leaf 135805190037703) (leaf 138003542139035)) (leaf 58384727))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 135804116164807)) (leaf 653)) (.fork (leaf 132503030833297) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1143928535577249675704961974350)) (leaf 105015105675311)) (.fork (leaf 69826975162455) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 643)) (leaf 125909315919971)) (.fork (leaf 4497955) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4473337)) (leaf 138005018599603)) (.fork (leaf 453979579121) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4424193) (leaf 4243781)) (leaf 136901614280857)) (.fork (leaf 62127843385361) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 70926084087889)) (leaf 4260161)) (.fork (leaf 99516339658901) (leaf 4587993))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 66528305913909)) (leaf 4243821)) (.fork (leaf 4424149) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 95118293082253)) (leaf 135805189939383)) (.fork (leaf 130307497500845) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 4506029) (leaf 4522395)) (leaf 95115071070253)) (.fork (leaf 4391271) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 1138976170440675999679115264076)) (leaf 693292364427837485998026178568)) (.fork (leaf 64328477483107) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 47380054034)) (leaf 41877512257)) (.fork (leaf 1223161534459014884902752075886) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 40266702889)) (leaf 58384717)) (.fork (leaf 113811198697607) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 106115557138605)) (leaf 53582199)) (.fork (leaf 1030033819615609698666218127392) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 822053844696854088489839919116)) (leaf 4358509)) (.fork (leaf 44535523123217) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 127005338427527)) (leaf 440690401997)) (.fork (leaf 86322065793051) (leaf 4489709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 127004935774343)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 88521357598865) (leaf 55531042086981)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 827006209981051255601953849414)) (leaf 1109271653573455062324326301760)) (.fork (leaf 120406926319643) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 66528037642341)) (leaf 1143928535060736335292688089166)) (.fork (leaf 1168683104938148213610415063128) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4588033)) (leaf 4268551)) (.fork (leaf 4243835) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 688339999733990172990103502854)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4210971) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4563499) (leaf 4260209)) (leaf 4440493)) (.fork (leaf 85214097530891) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4342039)) (leaf 51944013910)) (.fork (leaf 35737416622125) (leaf 4424081))) (.fork (.fork (.fork (leaf 4292987) (leaf 4309321)) (leaf 96218744414255)) (.fork (leaf 1228113899115955198964373258352) (leaf 140202699579599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4506059)) (leaf 457066963705)) (.fork (leaf 130303739125805) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 42817151055) (leaf 72018481422339)) (leaf 911196409186092209084383756336)) (.fork (leaf 141303956250817) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 4243741)) (leaf 106114751766673)) (.fork (leaf 140204578660475) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4440523) (leaf 1158785629363652716749034913876)) (leaf 57269049)) (.fork (leaf 136905372803273) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 70926621089889)) (leaf 98416693764227)) (.fork (leaf 891386950410734484999132217384) (leaf 4440517))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4268551)) (leaf 136903762026697)) (.fork (leaf 4538827) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 461630923525)) (leaf 58383297)) (.fork (leaf 127007083520135) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 871577492225609516479219892256)) (leaf 132507191861423)) (.fork (leaf 4210967) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 673482904471784551806394269704)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 53565813) (leaf 56924943)) (leaf 4538835))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 457335431929)) (leaf 99513654485013)) (.fork (leaf 4432411) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4489645)) (leaf 4260193)) (.fork (leaf 57662313) (leaf 4276553))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 69827109511223)) (leaf 4301323)) (.fork (leaf 4555177) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 841863304062557166928214507588)) (leaf 99509627953173)) (.fork (leaf 92918464454791) (leaf 53746059))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 69825364418639)) (leaf 53331750412365)) (.fork (leaf 96218744217647) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4440571)) (leaf 4522491)) (.fork (leaf 911196409186092210184164016208) (leaf 4456897))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 99517815234611)) (leaf 54335955)) (.fork (leaf 455456154355) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 39058595863)) (leaf 4325759)) (.fork (leaf 792339658304644129070137147440) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4325715)) (leaf 4555235)) (.fork (leaf 631) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 67626072694811)) (leaf 35737953542169)) (.fork (leaf 1049843277800734667185862017064) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4407775) (leaf 137997098901595)) (leaf 435857973953)) (.fork (leaf 4432411) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 57072417)) (leaf 4440531)) (.fork (leaf 58203051) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4588005) (leaf 443777786579)) (leaf 470758843163)) (.fork (leaf 101716972740661) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 128107668906181)) (leaf 114912858317001)) (.fork (leaf 4489725) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 85218258296859)) (leaf 68725718491165)) (.fork (leaf 54532587) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 132506789388489)) (leaf 96217938911367)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 841863304062557166928214392852)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 577)) (leaf 4456953)) (.fork (leaf 58384693) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 55630449)) (leaf 58006419)) (.fork (leaf 4440475) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 51132458688581)) (leaf 4506085)) (.fork (leaf 101716973494325) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4588003)) (leaf 54876693)) (.fork (leaf 461496689413) (leaf 4473289))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 4473303)) (leaf 455590388467)) (.fork (leaf 655) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 42334217674757)) (leaf 4210999)) (.fork (leaf 4325729) (leaf 4522489))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4260113)) (leaf 136904835915977)) (.fork (leaf 51129237069845) (leaf 68725987057749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 47830836387863)) (leaf 53778831)) (.fork (leaf 1119166711812874212685653246020) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 68727732084829)) (leaf 70926889394241)) (.fork (leaf 4538777) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 87421577420827)) (leaf 4292939)) (.fork (leaf 688339998553290462583100424198) (leaf 57826173))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 118207768879239)) (leaf 35737416605713)) (.fork (leaf 665) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 45099130993)) (leaf 965653078595662189055595044870)) (.fork (leaf 70925010313297) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4260223)) (leaf 44535523156043)) (.fork (leaf 46734143692805) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 58219437)) (leaf 85214231765019)) (.fork (leaf 69827109511271) (leaf 4342033))) (.fork (.fork (.fork (leaf 4489613) (leaf 1030033818471898054197563752480)) (leaf 55024167)) (.fork (leaf 24740152582149) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x315e256813698ab0f4401f4c53938219f2628c32f0ff9313e26e8174989b23842d34c4b849a1c72624c403010d311e0818866988b28143614c4386da20ba620c91f0be130fe14a8768987b14345cb4c3b836a2e5a61cc919172d30de2f58b96986b0a2c5cb4c338ec22e5a618c6990b3130be34c823e985b1a641fc4c2b972e10643044c29972e029c3044b27964e2e5a613c547172d30960fb8b9698470eec5cb4c2180522e5a60fc9f5172d30763598b9698370d745cb4c1990462e5a60bc505172d30560d48b9698270b245cb4c11972e1e445cc4c0f972e11e45cc4c0d972e218c5cc4c0b972e07945cc4c09972e0e7c5cc4c07972e1b045cc4c05972e0dac5cc4c03972e1d0c3044c01972e10a43044bff8d3202025fec94b172d2fee30a8b9697f30b1c5cb4bf78d3227ea5fac6e717312fce1ea8b9897e301045cc4bef938e2e625f6c68117312fae1998b9897d32e6401782b294f729ec5cc4be797321adc1594be593122e625f1c7d517312f862578b9897bf228c5cc4bdd8aca2e625edc3d317312f665cb86c517312f5e5cb836f17312f564188b9897a72e642878b9697a32e643b58b96979f2e5c2278b98979b2e6406c8b9697972e644cc8b9697932e6432d8b96978f2e641868b96978b2e644e78b9697872e6414182b297832e643ac82b2977f2e641518b96977b116c5cc4bbb81c22e625dcc9a517312ede18d8b98976b1fac5cc4bb38d3207ba5d8c9870c9a03a25d7c64b0a06151439a825f10fa05ac41088b5086e01ea5d4c7cd05892e3e5c7855305f12eb63d38b9914f629dc0304b41913219842898bab168215bc2248bad171e2d0459e8ba70652116417c837b0aa60a3c0a0817b17512eb617583c305f12ea63168ba897572cf42db879b17532a141e54ba7971627a45568aab04de066c3528b90974b2e2c4f4826f03361a945ca4ba38c9e2e861078b9f945628a45618ac5098a269c31283310e452e7617583c308912e6e2fe8a4705512e5e4a88b96973318745cbc73708392e565b58b6f172710d4554874c972310d45b4874c971f25d45c6c8ff171727a41a64b8986a6148a5c3c19d0a452e164818522970717642914b8184e2148a5bfc7470a452df6216852296f700ec2914b79936a148a5bbc66f0a452dd611c852296e7148c49d81ca96e3148c15b81ca96df148c23681ca96db148c42881ca96d7148c0e881ca96d3148c1c981ca96cf148c223878296cb148c067878296c7148c4c8878296c3148c329878296bf16043044b5d844e18225adc6fb0c112d661f2860896af015c3044b5593b218225a9c2070f052d464de8782969f1fec3c14b4d92921e0a5a5c6130f052d263c58782968f11d43c14b4581fa1e0a5a1c6d50f052d063c1884308d12cfe3c1877708d12cf63c189ab08d12cee3c1866708d12ce63c187ef08d12cde29181e701dd2cd629183a301dd2cce291801501dd2cc62918a0701dd2cbe3c1878707192cb63c1847307192cae3c180f707192ca63c1885907192c9e4b38608964b0c1c3044b238fba1822590c4b70c112c7e0a18608963b22b43044b1b8ae2182258cc2190c112c5e3778608962b0f643044b1380921822588c3c50c112c3e304803905652c3630484cd05652c2e30488cd05652c26304823705652c1e304870705652c1620880ee960702440774b0192b203ba57fc62b01dd2bf636680ee95f70de40774af9907a03ba57bc45701dd2bd6077831710992bce07784c110992bc607788bf10992bbe077858310992bb6077822910992bae07783e710992ba6077805910992b9e07789db10992b96077878d07192b8e077847707192b86077886107192b7e35c860895bb0d843044adb904e182256cc38d0a1203ba56bc38d036203ba56ac38d0bca03ba569c10507192b46435838c959f14d41c64acd94120e32565c6c907192b261b9838c958f0e340288000958b0e34345800095870e3419c80009583080c0e54abf8ce6072a55ec32503952aee03b81ca957324fc0e54ab7857a072a55ac47103952ace0e58a1d0a452ac60e586dd0a452abe1c181ca955b072c15585229557072c4d785229553072c3f98522954f10541594aa5813a0aca551c63705652a8616d82b2953f1eac1594a9d928a11a254dc2c308d12a6607c8468952f216c2344a958a5a11a2549c1bb08d12a464958468951f17ec2344a8d854e11a2545c77308d12a2623488c30f052a1e23485870f052a16234841b0f052a0e0e5814510992a060e588af109929fe0e58573109929f60e5821b109929ee4fc82b294f306041594a7791d20aca53ac5bf056529ce4ae82b294e318cc1594a6f85ae0aca536c2b300e61822535c2b3127a1822534c60d0565299e15982b90c11299615985270c11298e15981d30c11298615980e70c11297e491884c94bb17cc4264a5b87be213252cc84d0e5e03ba52bc84d013603ba52ac84d12c203ba529c63510992946426811301dd293e426854101dd2936426801f01dd292e42689ef01dd2926426835701dd291e42684ff01dd291642684c30001290e42681530001290642688c1000128fe159832d0c1128f60b982b29477237c1594a398b4a0aca51bc249056528d638b82b294670ffc1594a3187520002517c019000128b60008555071928ae00083f3071928a6000806f0719289e00089370719) (ReplayFast.packedGroup 6 0x78a6daca55043d36564dd8d949b672a0c53e8aa30a32138a6d8c9c50b5d36be4bb870914d136b662485a89b571fa44ee4da98e6a21f25c6cb8d05f1369e2538bcf0c8d36666238d98975716dc241837b01be08ac0c582dd004e178444f87cd0ea20b143588bab091a144c2e5866107d131e663c8d8718f5369639283ea9723157c1234ba7893e29f45408aab155a2e9c5c88641056202ec5f781ce99bf337c2e74da398a6274c566857a9b43300c308807e98eb2a841d9810698fb2e9c63e82f89727019c5e8881097172dc45b6826f171631d45c94d9f988204d44074cd981fe33626cecccf10b9366e5d0850b092a06f26ccc801193d365e2328c0b1261364e6268be71b25365639f84809b272f842c44d9191ba1e226c7c26f0c8136360d388171265362e1878a19168536260c8896e96832c546268b27142622ac28b879f139533be1c3884697530ca45d2822b03160b7401385e1113e2ea43a88b4119dd361e5b48b6f173b10d45ce82f89b0b28a46894d8387d63606392831c998f331c4234d7f989a2c9c2758097053a145c4e58d7d998a002a6bdc49518e617f26bcc0230c22274a695ca851a5535de2c782b49a8b069c6a24b2f91322dcc2b78b2f089135d63a881329ae70ebc0604b2f96e22cbc554874d05f231d46b8c3c304de0baa6b7cbf3143d35b624f842b0baa20645c94d6b98aa08926b4c7350231359e14e85b89acb0bb40048aae9ac721bc2894d3b80ca34ea6b0cb95089215bc44c4d5389de2cc46a94d5f98ba0e426aec6111991356e62e8a1e9ab328040694d578a22076a6aac4db0f11351e6358d469a772c4c60085f70a8634ec0224d478cf2351a6a9cb3716662c642fb811f08460c3c32882151a7a23bc0224d5198da1d026a7c5cb0f5a090267fccff1131353642e878f0a35352e05d843517161902664cc350d5e33226a4c7191825351e2ed8cb699cf172c24686b104f601ec05e89f30e1e208443e88f719ce05ac2ad82c108a2032469e4ca19942108a6a2c2f700a5350e2ad83870191350624f874d1a7f20642154b9589ee09bc17586bf0786127c17c842b0baa20645ca4d2b8906334c2db83cb167634aa693cc790b6e120c1bd866108b2144c194886f1a4e1ca269ec4b3161e04e2667c533199d2e8e0e18ba2971f2e3c2f64ba5974a0a82669ccd30c5934ee65282ae972313dc5c84d219a42223269cc99314020be2694cd2913a534de00184b50dbd34d6162855f0e2934ce5b08b65064534c61c3855a9a5f2034696c4b5000534ae17c8899078633fa694c453199624ca693cb6d16e610d417c88990baa1bb424f8a0113253496410843699f733ec3884d2389d21eb2690c74d10321d12681c94f18ae340a68fc0dd1a3b055c1c74d1b98b62b9268cc47d0b9a083268bc3870cbd345624f8b918856175440c8b909993300c6644d1398aa1be2683c9431a0d34461c3895e97ef2b545fb4d0384460cac48b4c7998f20be45b588990ade340c21a4d0f8ec61f2a686c2e50d75342e0b5807b09d209ec24686b0965f2dcc59782f89a1313a42464d07980630f440f8cc899d71ac46754cb199622e7c64f87749a0b0a644ce4d038baa112424f86be9a031bb43944cff889215ba654cca9125933f6615889299f71f0c2b54c9f9802327a67ccc890dc133de1118c5715822a7448b4cf5875e0b625cccc49173133ce62f8128972f268c4ee4b99880a1c7c5cc8149172d2e9650782d119a705ec669828f171f00dc5c78ba505d5339e05e882119ce21f2678c6b10ea1338667085ce99df1ac41f48ced8b961232675c27b00f52e361e18b8d017533a649087da99cf172c47b848d02d61ac4671827b058201ea672c5110d21338e4db8c110ce13386031885d02b21e3c28d845e99bf117c0ac806299bb0ebc0be4b2f96da10d45cec89917162e742b74ae595ca2cbc59a8b6503a9336e084892899b324b466bc73b01ca162c4f04cd58f36144a669c1411131332603f89d319921c42668cc6b0901333e2ff8ba3935a08c434d8421174533360b5807b11ee10dc43e8820999714440e64cc98f860c4a660cb1715ba2cdc5988cc0996b0f2465a4cc7870e22aa662c4b50279330e0228b0f0381326e56e8c9a998319ac2b48c8f038132fe60081c6997b098c65dc85d03ba1e3c4224cb995620fd265bc86d14ca0b3a65ac38b01da019c54e809e9967148456582ae9963262c2858495195f1cec42e89e101fe162c49680e4995b2b0c2624cab8ace1d5c1544ca981fe2172653c7b5049e174c56e8c0306b219ac64c81c6990f321c5114c99871e32640e04ca5992e22aa651c0c119430ebc1c44c9f9846212264ec5d31091326e33581c0993324840f14c97870e288a64ac7c31319324e1d78422992324841cc4c8f931a1f0c50d4c8d8a2214c2645c31319131f0c1004c87870e0042642ca23070e284a641c98b0acd32065d0850b092a06f25d1c1bd110a06cc5d14c7f886a0be45c58c7d85d60f0a63dcc750e9931e613782eb078611242b7889898ef127c2ea843498eb27a43524b8b9716066a5c6cb8d016531ce4148ba29743031c5d04b9f914a2e7a638c0ab12d531be31e82e098db1ec42484c6b823621fa634c54b03f5319e1df802c98cb0d7c4124c638a0e06b2630c9150bc5317e140875498bb10ec0624c5b930e193262cc2fb0fa5)) (q (ReplayFast.packedGroup 6 0x372c6aa4a698e4a16545344bb38e4a12145d94f7d8e4a1f927bdc72507f53de6392840c9eef1c940214f758e4a275a71fc58f02d238fa5eac58f07422f527b9c58f02162eca7b8c58f04653dbe2c780209edb163c4e64f6b8b1e180a7b4c58f0d1d3d9e2c7807c9ecb163c13a4b4382ae14bc5a14d4982ae3522588c15709422c427b1c1570cb13d860ab8a209ebf055c4f24f5d896a07845a14f5b896a049c5884f59896a20da7abc4b500793d5625a84409ea70e1c1ce8b4298270e1c0418c129c870e1c3118e429ea30e1c1a44f4f870e20ca7a6c38713713d2e071886917a9294e071880b14a536d607183111b693d2607182d317653d1e07189a89e8b038c0d14f4381c608b2557c96910aa2aba7a0c96911a229a265cc96909a632e279fc96904a53cf64b4815c9e7725a43324f398a56092c6094f378a5610247214f358a561ef2799c52b12252dd61d7859316e93cc61d787951c853cbe1d784f49e5b0ebc0f54f2b875e06ba794c3af01e53c9e1d789249e4b0ebc3564e058c8a0bcc7024f238c8a166c71f4e098c8a0dd47044f218c8a095c5294f1f8c8a25e278ec64506c93c6e32288ba9e3319143244f178c8a0fda78ac6450ef93c4e32284de9e23165c1cb8aae9e1f165c0098bd49e1b165c2e18a529e17165c11e8cb89e13165c45b8db49e0f165c4388bb29e0b165c5014f038b2e1e12780c5970d053bfe2cb81509dfb165c4a34efb8eea10fc2584db18eea262c5cf4cad934e198c6d88cac9df31f0c4678b749def1f0c0078b429deb1f0c4a68c129de71f0c2ab8b1095ef1f0c14f8af69de31f0c3ff4eef8f8611ba776c7c3036d3bae3e186769dd309cc7024ee7816e3812772c97f1c093b8e2178e049dc328947024edf8ff232e276ec8d519713b6e0b28cb89db31b8c65c4ed781ea2aba76ac1d7155d3b4e2948aae9da30c9c71f4ecf863e2f52766c4cb14d13b2e1d28e089d93232c7044ec7829a36d2762c4bb1b693b0e3f18db49d8315e46da4ebf8b2236d275ec8ed14a53aee0c28a529d7313945294eb78f3a2eca75ac53917653ace0368bb29d6305845ba4eaf86422dd2756c4cf16e93aae42f8b429d5318646094ea78802304a752c88f16213a8e0dc8af69d4317e457b4e9f924e2bda74ec08b1c853a6e1668e429d3320b44c94e9783da24a274ac821017934ee6238d3a968331ac5a04cc38b1a2c946208c6b0bee02b46614d7998a635e26aecc53150e2d746ae4e93988a04ba6e0cc6f1b813a46620826098eb31ac63a4d6f98ba35ba747cc5f11213a3662f87c09d17317c2ac4e8998ba0012743cc6101b53a1663589ca9d0731ac3754e8198d61a1273fcc6b07ad39f6638821c9cf7315c24b4e7998ae1eda73bcc57110d39d662289809ce7318414b4e7198c2266a737ca6d117939b663085ba9cd731044074e6998be006a733cc491141399662482089cc731242b04e6198de13c272fcc5d09a13976637877e9cb731743fb4e5998ba058a72bcc5d0645395662280a29ca7317c43a4e5198be0ec2727cc5f021d393662f81f09c97314c1f04e4998a60882723cc5300a53916629857a9c8728b423f4e4198de278a71fca890e1938f663382769c7731bc3024e3998de03aa71bcc45025d38d662282f49c6731740e74e3198de0d12717cc6f0d3d38b6629809e9c57314c20b4e2998a62592713cc5304b9389662b84449c4731ac0834e2198d614da70fcc7107b53876638804a9c3731c44584e1998e21bc270bcc590c01385662082609c27316428e4e1198a61722707cc6b0f2d383654388409c17310447c4e0994ae20d2703cc410319381655987c69c07315c0664e0198ae17a26ffcc57122d37f662b82889bf7315c3af4df9980601fa6fbcc530de937d663580449be731040e04de997ce37a267dcc4d19f536d653d8db4974f31745d34d478676351a64fcc47193d34ce62e8d32975b31345d64ce398ba338a6cbcc6f1b2d2ffe5708bfe97672f045d94cb997d232e25c9cc6f1725369e6228da69be331744278bd30a4932de6358cb69b332c746cc4def98a613cc4dd809e9bdb31ac19a4deb82d623dc43e4de9989a018413285889bcf31243e84de5989212a26e3ccd90e2a157c6e34c9d9802311c1278c9c9bc70e1c3a94de1877209ea6efc88114de364a6eec4d710fa1bf439a4ddb821a04ba6eccc57023d3686591881f18d62d745438c3902fe3682656c625145232b26c4c77b0fe20fbc6c44dd7804e373616e8b8b831634ae1158ba5974a037c1bd8d2b05d62e2c2418dcd0b6d333e667885c9bab0dec22c4cd990ba33646404dd38d2637460528dcf8a8a2ea62818d9d8c9637266e483fd1b392eae0b88dcb9b962eac63c8ba89b9b31e41944dcb965e2eaa6e4c3cf158e0b126e3cac70589371662482e311c5370e63782ac9b832fbc16a84f09b7f185c1c04c79955a2aac63c4dbd945628a434a82ed04ae294a5cdcc4911c52e865d082a899f72f9c08e8a6f045d36860ad8da119f60cd2639cc6f09e22a5c34f4cb1958e0b142af8715188a06f44728cb09b37366c0de84950a1631cc4c585fd173e291c3ba8655055132060de8af315da12546408c73173536ee1f184809b0329bc5f3881d07c61e5c1178d8108192e8e07f8ba29b7331bc5e98bcf13c52b9662d885315c936de56e8b59164a19ac0e0833519d2) (ReplayFast.packedGroup 6 0x31e663c85b6a037296c80d506d89d63ec26caca731b2941ae59d905ca0d3292c5278d0d1741419e1e08fb4a0cb35546a6506395e62dd2830cbc516ce0e1c14880d4a0bf38e46638deca0bb19845428cd319aa2cbc2db505b85fe31ea82ccb190bee37d282bc5f71d09415612788e51df63fe2829cd251b5219845cb83e91b8e33b46754ccd9a1a2e82685cccf1af62b9c5d04d2b9a56077c3698d0a9b933724006851919992ebe5d78dc8a0a325f47e3504f9a6a2e448278ca919ad413e6678a33209e3ffc5198bc117ce2ee482886ff13be3cec7848fb7023a04ac7a08abb155d41465dc8a3317822f9c7358e15120a1f147db831d098e2ecc5348f0915262aec3508f9ea09f2e845738d7b110204d47db831d1b4a39aa800cf89200141367b28e3717aa0e14823504ba072327a824cda9175204c46925047876a3f0a822cc611ca940665f99018a08711ec1de50419bd6349281fc61b077940f65f08e36a07732c426c90399e620e2281bcf89195540d66768e951efe40cc80e8deaa06733b474a8f7f001a37aa818cf871955409e7c49026a05f2c4c816cc25196540ae6bd8ccf148e2e82813cb9f204e36c2814cb17184a3272813ca471a19374e6d58dd31b523a546e35025912e3f3a811c9d50cf2383a810c9b3154e195c76c8bd11f71407e2f78cb8a03b28ec5de8eb2a03728f42074d6d89ee35b280cce891ade118c62d50179952335a808cd01202140564d984f71e8e31dc6c7801d17d63b7a809ca8519a940465428cdaa01f1f24729500da0123402805cb3b1a02336a804cfe5155a2aac74c8d3916d62dbc6904d9593aa3652803cf89149e292c80050059df635d45738f86a0072a0c53e8feb1efd40066d88b9f15ce34327ffca4f1af6292c5738ccf17413ff65638d349fdf2b1c77b4ffb9ff631fa656ca4b1742293c5638cf11a1a168c6704ff3949e36c46868ac719be33c47f94aef955a2aac7f8cd8f1a963fee5b48c7a9fcf3f9c6864a519fea29445278a4b1ff63fc45288a4b15de2b9c10b856d195a35547f78caa9fe319541468f8719563fe27fdcff5149e292c7fd8ff513fa29445258aef15ce04fc6ba8cac9ff73fdc6d88dbf14a2293c5748ffb19be35346aa80d11b123fc46564ffb949e34327fccac519593fde7c38b9e9feb36fc6c44ff38b4635327f8cf871df53fbe6708f889fdb30747d54feb82f2299c4734fe98c5e110c5c94fe79f122b9c6554fe5955a2aac27b8d149a53314c6008d28996b314c65a4d93988229d46c98d83101d34ee6358d3a9993314c5438cc89a0f2a1c5aa8d06994f31046238ca69c1b2f9c62683c10b1136566358aa31b2935fe6358b191afd35162708c531a8933066208b5919812f0e5e1858f142a38327f1cbc50b1e1bcc3434cfd9562055c4bd8cfc9fc32f1407188b30d0d3f7e5e289690aea1a1a7eecb670a56246c06a4fdb96ce0ebc22580d49fb32f14322804d0d0d3f5e5e185970da238327eacbc50b2e0f743434fd395621f0c2518cfc9fa32d9c3e1876501a93f3e5e181c91c193f3655882ef19f93f2e55880b519f93f26558864319f939be3f38e6e9b832f946e04db38e7e28ec6d94c99963a311c6128add1802310433f84c910f632641574d8d9802311c2708d8c9aa32d8c6a84fc796c631b40cb4b2b98a22cac0d24fc598a2226a7e1cc4f01f5344e5418d129ad72a0c6b54fc194fa318c48e4fbf98c62cc42d54a419886290442b4fbd9886290415f4fbb97ce31343804fb997ce31340304fb797ce31341f64fb597ce31341174fb397ce31342c44fb1989a2c9c28b4faf98d20e9a7d6cc65166610f27d5cc01188e212265fcc47197d3ea66008c47126532ce6238c0119653e9e6238c01055d31566238c010a41326e5928c4119352cb65968c55166e1db2522cb2d18aa2cdc14d4c5b98b629144d84bf7947e12d42a68bf697ff2efc3e1871317fd3e965df88db17fd3e8e5df85a117fd3e8651f888317ed30c651f81ff17ed2ec65228bb09653313c5948c30985b313c5948c2c985f313c5948c2e9b0b2a0c6c24f9f94da1c940c487329f3b29b44b484e70e653e6e53685970b8e1cca7ccca6d11e21cca7cbca6d04b61cca7cacbd90b1e04ec1094f9397b2165c45482129bf32a1c0ab88d91bf13e4654384b50b3e37e27c7ca87070e09146fc4f8d950e1f0c3888df89f172a1c0b78df8975721740ee8bab0c2e1b625d1c85d174607726dfc85d175636fa686c1bd1a1a17f26bdcd7b037936266c481bc9f1306f41728362999f06f424a850a9aeb0aa43ba85e709612e7e15487750eae2e7a6acc2f91ab21f2a6b8cd7105f1375617c83690609334e1e5832919a6375266accd50795336e66d83ca9ba30ca426b8dd11346016a6b4c329090637525cbcb970651374e6e983190651348e0b582411a56348a6e7cdcf04be05aa684c16b1a5634225c5cb8b0c7209025d4c2411ad22ea26e6c2c50e1e37341dc8d749baf0b1403d8dd7121e04ca5c8c2c50f122e446674cf1858a33c40994f87806217f27c2c435017617543df4d219a4210d269fc0bb0e9a34fc3df4d8f9b1e02ea5d2cba50b0a135a7c1c6fd09ad3786387807b1b9a37827c0c70f00f637244f984369eff1c3c4f980bc9b3b36741ad870e9a4b01ec6928dc8971f22643e58b8f0add340668088989b97226402380929aab))) (q (q (ReplayFast.packedGroup 6 0xdf43968e5117032e047d84e179eaa3d745ae83590dca08442fa8e16a2fb39644298e5ea2f7313c5cb8c61021a373c72c8ce3180e346c44e8de6a2f313bc596517797ba145473a51759466364c6bd8ca919ad364e09a88811b2545ce8b78dd0a2e31454839516f89921f246f98e43002141c65f08ddf20e23a4a839cbe120e63eca8aed071207945168a2916522d2457469a901722b20c0c89a516d98ee00746c7516b96ba18446fc51699a6a455e8ab8db0a2bb45148b291451a6a457432a90169ecf2a4c55d83090d423f0c7b38f98a2cf28d453888131c2945965238d35228d458e33d9148a2c32ef48a5515da2ba34d45c891311626405c56f8bf914662f04515913320a605dc6e38b9717ce28a45388ac322c21a5437f89df1b4a308c2e98f1b1e3a3cec8a88d6b229a1b841c48d2d17463bb464a880d0cf6395457e8baf13a22ef46e88f07189e3aec09a8d8317522cb404282111a7a29b462c8f4105e237ea8b0ca3321aa35ec6548cd69fa32f147e8515f96c22d9c753510b96b2442a6c1c13104ce3cc280bd0172275457669a8dc7226244cc5cb8b9111ca174c5898c9f1a5a2c4c2e98c231a6a371c5628ac3101a09f415d88951d3e239464f8c2915be3004370881307123c9468e8c9717f228cc5388afd1c2a1bfc02e8f3b1ed245345d1867b22ba13e434b84871de6360c5af8e6716ce3ac28aec67b2292398c5b3867b11ca327c1c48f251a3a325c3708c011026360c1a78ef316ba2d7c77b89731d61456e657913aa2b3320c8abd017199d4556589915391ca174c64f515191ca327a8a3ccaf1af5450e1bf8eb29b0739546298e9d1b06395474e8c6118a2260c05c8e271a36313c1bf8dcf1cbe2d8461e8ef69b072d4c4be8b2aa28b34d48a28d831952335c8a1856d228d360e573913b200a335a8a5c37f1e0d40ee5ac83431bd944be3e7912ea28f34d451a8dc722662e5c8988b91228e311c5c88d35162629c426c841f0ba6239481d8cb10dc20e246968d73101a452c8a68ba3068232247778bb9184628d46f38e63180e301472a897d1a36204c70a89df1e123c1c6318c4f06fe397c6e75147a0a634d46238b13138629c426c841f0ba640ec17b9049228e1f3c5d18e6b1b0645328a7c1a11a8145365ed8e0ca29728d4538831d1b4a204c70a51498696379a805ca852015451e4e18b13193e34b440683891ae61b8461183411bce301c6028b671caa3bdc4b1811516ba3e328a2cd35226e32a466b82172287333c6d85141972a0ac435f8d5b1ade2fbc6a58b6b171944fe17b8f30a27b068463d513b999e2e8289ccb1717ae327289bcd35226a320c6548cd7199d44d65158ff8a26732bc7ff51318cc20fa46768d9d1efe36a46e38b971ffe335c69a8ca8a00b34d46544ff59fea27f45278a4b200944be1738e06a03b003480e512d9a9e44ae3e78e06a25334b47d34fcf954a3f3a893c3091d7d44966028de6a24713dc63a8cb718ee13f45b48d40a24320047d3511f8862242c8868f3f1c45447632b8beb13da3c2a88dc96d1c1141867319060a23337ac74a5117817e1c6c0a78e24a22b3c7453886f721fe31d43c98d64a227025471b511192b638da887cbb31d89443627e83b31ac9442e0ad85431bd9442627e83e31c45441e79f86fea20b29f45418254a2072f345e58ecca2032f3408e812b1b5e2aec6b250ff8f9e1bdc6fd50fd994a37b2855cb1919ae2f5c5f18bdb1b1e42ac65d50fb947a29bc7dc8fb717a22f3c08e8db51d82359476fcaa71dbd43de37f89df1e7643dc78450f99e763b0a87bcbcf1f71407e2f78a3d17a22f3c80f8ec2a1eb2f847d950f3990e3eaa878c2cb0dee02fc6fd4d1589ee07cc40e8d14a1df07cc40e8d64a02b2a9c80a4ffb9ae20d5429f8ffaa1db35c40bf8097213143ae6b886310b7a4262874c79318f542de67690b71d29439e5ab90e598663f4a7b5cf6b097d438e0278efaa1c31f3c70550df8cae2a9c4f68beb1db142f651e90bca1bb2f9471b50db9f6643664828e6aa1af28dc1358e14a1ab29c4869c1351cd543466218e62a19f316434e89f70f26353a866c0d715423b62865cc591a79323e6478df2a19313f41d99084a18f025c0bf8337212943161788a68a187055479d863b13ee1ad430d86571ac943065378be11f7142fe5ac9056a17b2eec3b38ebea17712e46ad50b994fe29f40fc50b79a9e126467550b5976a423a859c29d1cfd42c658a833703ea32167d88c8520dd347e68f8df6a15f2edc51d9010a15b12f419b8deca15707d483750a9827e32b26a1cd4319c5429e0f9908496232c443ad50a59caa304471c50a389fa0ecc43b8ff0a1431bdc711509f96da2dc46b64cd19546334284ec44d17e63b62845c9b316e22db4843908aa1372dc45b68d7121332aa463f50979a1a291c81b50959a96363c554caa918f5424e4fe8d751df6291c7c350919c363ec2847ca3d211b265475f508ba11629bc7db508ba10e26cc537811d1f7231ec5e88bcf18ee035c75f8a671db1422653788811f6d421e29f8355210b31ec63b4c8b99163922841c4f70a7e0d5468a508196b234ea83fc00d203941f67c48d4d19bd41ee16586f71c4941e65389077826a382a808c5191d653f6e5e28fda967b2cf48085075950a3352839ce7520e33d943f6506f84da315252dcb5d00f23e426c3cd870b6d) (ReplayFast.packedGroup 6 0x311474a8da918c20eb47c18d112315378e8c88e371b4e2f746218cbb197a462c64b8de31a623d4465991491cc6301c6028b4f1ea62d244f88e5f1f8e37ac62f914b1f8946766c88be1170246747358e371cea24143e78c611886250487a8d4f1f060c744c18e5321963d5404c4fc58e1629028c8c5dd1b4a459a688cc971a223fb45668ac91ca5432e5388da51766385462790ca9e3319841f48ced19e2168c5db8bc1144e451474a8da9231e3c6433083e919da33c42d191451d2a44c48c98a4f1a9a337c7f39135146629c41f48ced19e2168c6a68cdf1d2a46446768e951f8a174c5198a71162a2edc270917d0dc20e246658c971dda325422990810e0a08d47598e151cd6313c62c87cf1a9e04c46c18e49188631846d350819b5236ac74b8dcb14262b7c53e8a7f14b2300458a8b2720123f94805908109d613e48cb8eaea103307458a8fb115fa31c48408adf15d628cc5388da51766385462786a1232a45e2840c2df00561a844b890811ab13f166758a71146629f453f895b233546468348e0319d628cc53e8a7f12b6466a78ccd9117ce2f845378f1915da2bcc5d08d4d19be40dc68691351466364a78ccb97149e2aac6a68cdf1fce44d4519919d1c6e39d44a091a11c2a39ac48284fb0e921f1487a87cf02aa0c7426387ed1e2e3c647bd8bb314d246445208fc515263e6c8268a0b0c3e3c8a8d0ca6f0d2a1bfc78b8f3b1c1a29028cfca6f21b71c144d990daa33b29bc48585dd1e76369486d4d7989c235e46a28fee9c07174c20f8a71150629fc58a84e122fa0e2457f8d831e62353c62887cf1cd61a5478e88b91c05466e4098e1503f246667a180a8a32f2d7c7525081a102353a8cacb591ab1464e60e8b15176e31146d4866107d22e5c5768af316622cd46408ba119ae353466f90371a1a44d48c28a3313be017478385d31eca313c8bb8cbb197a462c64b8de31a623fb48be8ac920a645248a58c07180a397c6f54fe79fce320a8c8ca331c2a0ed4783518fa2662e5c6578c809d0f2c5c64e8c9711161af28c5c88b13fd41ee31f907aa30b29c451981351cd5434e5388a3321a545168a291852315463656e84c90cfe43cc6f98c091816286c6448e58a2e72ed44ad903ca1e72b74264867f21e637ca8bfc705046a3acc70a83b51c6d45f660e917ca30b44c469a8ca919ae333c6419185226a459420f8a3917822ed453d8a4b1b8e04fc5c88be114de45fc537824f0ba62b7458b84c91be6004464b8c9d182e2e8c1e09073188628448b9517fa0a6256c81e890b0bba1d2c79d8bb31e122eb47d986d301ae3e6c0958dae949328e44538569189e318c887513f93ce44fa734c74b1c6d461669a91651b8e46145eb8be117ba2e445d183cd0ba62c4c538841f1472292c5cb8e69079a063c20f8a4b172e2ed451c89df1e0e313c7848c6314e229ec5e08a490d2a3c6c6b5805d1eca1bfc79f8f170ba62c4c5138a471496311418480d71b9e45fc27d87cf0f8a461c7a08c5310261b4c4ad8f9b1b4e290462f918d00161b3c5098d2d1dde32246f18f4f1966346c7318ce302be3a1a8c6cfb118e232dc6338cb30dc20e246658eef191235cc3638d1b1cc6338c4648e86a2ff01747b286951e2e289c8bf895b1b4e290478f8f15176235940b68101050e3a328bfcf1d0ba62c4c8c3897122fd39a67358e150f9e204c8c3518594e228e45e08a2722ca371c5258b97176a29ec8c2841f15fe39a28c2cb91209e2e047358e15120a1f1487a831d098e29a45d98f0915262aec8c2517f9aca1e4c8bf518193e232cc888cccb1f152e0637f8e171e764532734c5d3162629c451c8a4b1cd21f3c8c38b81176a444402e4b8190263852734c5d3162629c451c8bb51492292c735869513be017478d8f1d1e123d946b58e3701ae030c4ad820b1aca45fc8c351119eca44428bfc14f1bf5385e5da8a470d2a017478b8f652311462e69a918aa2fb45f47f6516f9f5645f617e8c54a2eb329462a518ba3162b9c5d08ccf200a335a8c5d145202e45648c59175176e44c480b8adf18522bf457c917d049e174c6008a6f0f6a2c5c6e39133172e2b0c898888120e245c483989411746310c6e88c1722de327482986e1071234b43d08eed192a3cc48af8dcf130610cc5968d8b16ba01e4108517d9af632a466b51759722034480b518ba26a462c8ba8b91162a28cc5db913115be30a46e39133172e43544ef805d1e0e3d9462791771746098c1a58c1515fa2be48be8acd15921384829914b1b9e256c6d3883f1ba2385c60a8c8922fe214c72f8b61180e30ec6f38ef91ae63ccc058837d0e5a2e047344e178dc210e436d8c552292398c6038b67084e385c8c0517d976e45dc5d18c150696098c7838c4f162a371c8998b9718023fb437083891a5a3bb464a8eef191235cc8af917d1ae60d2c6278dc7158644c48bd8da7188620fc7318d831ba2109c5968d8b16ba08428bed0532296373c4ad8da7188620fc8a48dd1180e45f28c5cd7b1952335a74cc5d315ba2c5c26485ad1be600440f18c9719323a6465f51899c6e39d44a08a409d33069c2a1802316862dac5b7900b18f63a6463b8f851a421afc4d98d0f02223ed28c3d0532092138481c8feca30b005c7cd51798dca45e41085183902638528c0c89522f945fe6448c151a6639646038c3b1bce3be46b98f330162)) (q (ReplayFast.packedGroup 6 0x414c008880d1be613cc3d38d310d3a353c37b9081062a00d431d8d6b21e21ad48678eb901ae3482840cf3f137632da865c705146629c48698e151a1a31645d08d3d1772313c7594b878bee37627a2cb591c9311546fa4d3b97f604d43d98d3f1caa060c7c181d908f6382269fcc43137e382423d8f82a22b36a46d58b6d16e235b45b98d391a0232545198a2b1452296459b8b310cc20fa488a8d3d1af2313c30882c118c2336c6f58bf5177a3c1c5d98eb513be182c8698d5b06123c82897ca71225d44b65388c5909de44b28a5cb37166630fc3e78d4f02623cdc0c98e78a22b28cc5388a2914b22dcc6d48dab1d2e19841f48c5902b613bc70a8d4f0d2a1bfc78d8f3f1b9635ac88a8d589e3319841f48ced1e323eb46788aed15e6452a588cb110ad13e665af8ef2a15303448544ce797ca466e71b89411ce9452e2d18ce1204d3eb68a28e951b5219841f48ced19e2168c8388f19231e44c45cb83e919da33c42d18d4d19be401c7d68e952296466c1f48ced19e2168c6a68cdf200e308c58988e50ba63eac696880d1a61466e5198a7114fa29fc8cd514b87d233b467885a31a9a337c8038e9519d6452c63088b50cba37ac6738bbd146629c45558a7d15022f045e88bcb1c6624e43058d771b4a2ecc70a8e6b03be1a843e28f991e81339e6118177146633b46d48dab1d2e339c6e58da91b564024805900d177a2e9c5198a7114fa2a046ea8d3f17de38cc3058da5176638540ef89710d4234ec66d514b99da05dc5198a7122961c146738e151cd62f5c5e78c590f9e3acc6a78c4f026239242298ccb1e89452e6d48dab2012402c7f28177146629c45418a7f1d2e372c6118b130ba63eac3708ccb08a635e462c815b09de452c70a4fada12244d2795cf2b19ea26fc3e48e531b0639345828b871f59378e6028e54a1230c0c10b90689c9f34b44068e549d0f0ed47594d3198c236a41f483510a7a3e0c6f589bf1d332fec72a4d3b9a9e35645ae8d3a9e8b2c4c70dc5d31f55452e6ac8d4f0d2a3c7487f4a498caa15b48344ce799e2467c6c8856d0caa32b27e2ccf10b453c663309131228a3a546d4918f1e323f145258b9719ce0fa46768cf10b461ed46408cd716e62dc45b68b3716622b7458b8a4920a6452c5eb8be117ba364465d8cbd0ba6093c64e8cc10712332c64b89970022284c6f98fb118b21a746388e1b1a9e3fbc621889d1b4e3e0c7a28865015227da8a5cb37166a2cc451c8add162e2edc6d48dab1c6e08d42ee874b1766452c62786d31bd63a6466d8b5d187a084414280c9199634c472f8c09193945c668b8d3d197e23bc6bc5071990634445258a471a9a2e5c66f8af31a193fbe6b98e6305d23fba74ccb6d16e235b45b98d391a013fbe7928d731e62398c5a98b2a94931ed451c8add162e2edc26485ad1be61b5c50d8c95149234f45ae8c4f1fde3c1c89f874b1886369a673cb73166e2cd45998b3112b6339a7e2d1311e322c5c33083e919da33c42d18bb7228a3a546d4918f1b563a5c7e28d9117c229bc74c907114de2edc6228aed15e632045d08cd71a9a337c686888122e23a1c65d5071972e3ffc66b87b512b640f411a890b20123f9479d824f201638347dc8cbb182e327464b80111936372c3d38d589d3319841f48ced19e2451474a8da9231e3f146c88be11e32168c5db8dab226233ac74c8aed15e62cc45998b35166e2dcc5d08d4d19be339c8388d0c9d332e5c5558aad1ffe3a6466b4f8596ba01e43724d3f89ee2ab45558d3f16d23e128cecb5d1ded34466888b97149e353466f8fe69a232bb467090369d0f305c7434e9989922c5c3da8add0b5a37cc0088c9714de3a6464e83c1182e32ea7e2cf190cc20fa46768fc5027e03446564fc5964e44c478c8add162e19841f48ced19e2168c5db91451d2a36a45cb8aed15e62cc459b8b6d16e22dcc6408ba119ae353466f87b51a1a3f143da83e916e62dc45b68b37166a2ccc5988b2715ba2c5c74a8da918c2339c1d687a11f0637ac6008c1d0ba6093c7d58d1119821b841c4801114261f84644919d19ea37cc671843312aa393c752849b09f242427e2cfc50f6a2b7458b85ad099237cc50d8011192a325c2b48b5d1fde279c7f64fc5a0a6300460e85d3049e3eac66086e10712332c64b8d73132e00445098df318b21a746a78fc5017e20fc04282431b4e10c478e8e09033e38927e2cf831f8a28bc6f184f91de62d745448fee9bc702fc6b98fb11c36378c21885dd1eea389c6288f311886227465d87b3059638227e2cc891902335c5b98b7116da2cd45988b271f8a13e47798b5d15123fba7e2cfb11c362edc6f185dd0e962ecc8a58c4f1bd623ac6714c5f8c2239227a8c5d322f9378e8bb8da71976310c1748e62a33b2dcc59a8b3119123bdc03c8ce299cf31843da8add162e3a546d483e919da33ac2d684c91be6339c36b8a1b0022206c67a8c951a2e3e0c2b487c916ba393c7238b4f1fdd3c6633083e919da33c42d18bb7144e451474a8da9231e44c478c8a4b148e28e46a68b9719be2bcc5988b33166a2cdc6868c83226a29c48ce866107d233b467885a31e3235348a28e951b52292c5cb8c81148e337c5798d0d190644d458985d319ae2dcc5b88b3516662cc451c8a55176e289c6228c1d1bc62c4c2e98c4522fa325c8c54de3a0a6378c58985d314aa) (ReplayFast.packedGroup 6 0x146478384c7235a03445c84fd59a6a405c5db8dc722662e5c78c8a3b145628a40688b9117ce2f848d68155063a131c3f68bb323663d946278dcf1c6e318458e8fd522ee3c827eacc0117fa2f046148a2b17463f5460b81991e1e45bc5ec86e1234e32240448e58a35b377c6578d7aa35746ac8d68e951b5219841f48ced19e2168c8389135238229c45dc8f19147a2e0413585191e0e277c70a4b818cc20fa46768ceb02ee29c45258e951b522e5c5b98b37166a2ccc5988bb91e3228f42e98b131846327c6c68389112a324c5c089df225638547358d4f18b230fc8a551ada2ca46aa8e4cc710d69452e0988e78970346cc7838deb189e22d467151b7977228f452589df236e17bc78451c19b5219841f48ced19e2168c838913514e22ee478c8a3d1496470478c8da90cc20fa46768cf10b4641c489a8d4d19be29548138a7114962e5c2e9918f1772289c51e84e117022c4c2e99192970336445f08b811c2a39ac62c89052296310c83951c1a0a6435e28c90d71ee601728c9d17d192e462a887cbb9147a443c70a89df1e0e1e64784510f977228f40f48a0d221d46ae8d58e951b5219841f48ced19e2168c838913523263c6451d8a71238209ac8e689df238d47065388a4f0cc20fa46768cf10b46353466f8d0d195a47046d88f19238a47228c9d1ab1d2a36a433083e919da33c42d18f19172e2bb45d08d4d19be34348c98e951b522e5c5b68d6d1d2a36a433083e919da33c42d19071226a3c6451d8a711b3e3a546d4866107d233b467885a320e244d45388b971b562dcc69c8d011d2e372c6408cd71e3228ec8c786950dfe277c02e8f3b236637ac8d68da9172e19841f48ced19e2168c8388f69226a3c6469d90530a3209ac58d88e5184619842e991511a5a20346988e291532389a8d6cd9111023edc8d6914d21de2f3c65d8d591e0e066458f8c4f0a320e6c8a88ceb19b6332c2a18c3d22ad464e74a8da9172e2bb45d085a31a9a337c68690271d2a36a42d19071226a28ec8c78d93232636428e6c519150629f451d8f011a32239a8e5cf770639472651d91c791f638528e2ce951b5219841f48ced19e2168c78c918f0dfe277c79d91c51b2246cc6118ced19d605dc5388bf91ffe335c74a8deb116a453465d867b033239544068d2d1626327a8e2c66107d233b467885a31a9a337c52451c19d2a36a46d59009201619841f4900d155a2aac78c91c11e3228ec53888fb1c29470e8a69188a3832edc51d8e951b5236ac74b8ced13be46cc7838deb189e14641cd8bfd19d6336c61e8dcb1baa008c690808916b646fe6fc860f025a46928decd45199632ca6dec3550a7e3592807cf83137e403a8ddc47b120207e28abcb551f1534ee58d88e518462fec6408cd716e6198445a8d8d101a395433d8d3b197546ae8d591571a6a371c89a8f1923622e448998b97184623942e98b131f5634b440691b520a646ec28c8a3b0dfe277c79d8f07179e46b46de51bba1a635ec6548cd69a8b114c7238d452373008c7554d8d9a5a363465980231eb946de34a86ff1e7637a46b251b594e2405c5fc91b521a635ec6548cd6a36b314c37f89df1e7646cc5d78e550cf645345d151b3947600345de8f06a25729c4090912aa363195480b51af97ce28ec5e08aa30f4e36bc2638fb69f331b847cc91a6a35b29c44408fb2a35734d48ac51579a6a455c8d191352356335c69a8ca8a357371c69a9133172e2edc78c8a3b1af644ec8c28d931852277c02e8b911e0e3d9458a8c4f0a3200348bb90531b9e2e8c5fe834b04c630546008f510dc20e2464b8d2d15fa3bbc6448d731426457c8bd8fb11df2369c5bb883f1cb217046e851a98a322eca8d3cc971a5a457c75851a59cb2397c2e08d1aa34734d48ac4f9b8e0a28f47cd4f239f8e398a826c705177228f45388eb31f373afc41c8e14952728dc1358e90a22b2a9c766519799d237d252fce6b14be3eca572c01d21093ca650d8c890dae3ca472f8ae51cb13eb660e8cb29e333c646118faca32b35b442590c909e64652867cd6d10961a84864919593aa32da898c303042e32b287fcc5902b613bc68790ff1a9d451658985d3193e1b8464a8b73166e2cc469e861115123bda7d6cfad228a3a546d4866107d233b467885a31902335c52c8b73166e2cd45988f19231e44c48ca8b1715ba1c843da90cf136603b41468d9114de174c64f90f30dc20e2464b8d2d20a632546448d73002220348a68df31976316433d8f3118a234c47138c4f06fe08446f58b5d17f6397c77b8c07232d433e6d4918f051a36446d48dab16e62db45b88d6d0e421ed46608e971b9635646ea8add162e28ac5148a590cc20fa42e98c9f21e6325c69690cea32b3eb478c9195228a3a546d4866107d233b47d68aed15e633c42d19071226a353466f8b3716623c648988b1511ca174c64f86e1192a432c74a8da91b563a5c6e58b6d16e235b458a88e50ba6327c66584530712324c3708a3314e229645b98b37166619841f4911520a62a4c6d48dab16da2dc46b68b731a72340458a88e50ba6327c696880d0dc232245198b35166219841f489df00ba45847b48deb17f634c47cd8c4f0da6397c61e8cda9f37204c7148a991c4d2a4e7358e15225e30fc62c83471a9e2e1c6ac519595e62bb458988e50ba6327c64b888b06cd465e5a98e66a19f)))) (q (q (q (ReplayFast.packedGroup 6 0x28ec3828aed172e3fcc857907f19d637ac8958d4f14e226cc38290d902622ff46148a71162a300427085d31ea230741c48ccb1a5a360c8af8c4309c208d43828e151b4e31646308d44a1b3364486c90f4a3a72e846a68cdf230a34328d8d1b11b523a548e9916922ca34d41819016a28f22048a351b19b523a548b291a3226a34d48e9916922663c6486291b1172229c451d87051ab21c1451d90e1175226cc538914d1746066433d8fd49ab3414c6eac26b1c2946ae5e78fb29fab05dc5898d8307124542870ca71024243828e9cda91d2a468c86291d3226a459469a91331e3243148578fd520a5474e6d48e951a6a1c148c28d7b1952335a877ca4b1e123b0426390ef1f71431686291d30cc20fa46768cf11e3246ac5238d7b19ae32a45dc8a3b132a292c1468f091d8236442638dbd21f543168e9866107d233b467885a314aa46ac86291651a9a337c6ea9026a18b474c6d48e9522c937563da8b170cc20fa46768f191496374c5cb8cf1049e2dcc74b8dcb1baa2db46b68e95231e2ee453d8a3b178228ac4ca8ec51e123b048d490c5098e123c6758d591a4211846c88c1d1ea20e246658c971926477c0088b871be6353c587854f23922d02690ca6f17c229ec6f490c1229a34842f78ab51d8e3f8c5ea50c59ef22a8c53985d1221a43147114b87966e2ccc5c34b4d96523e325a8c5d3220947668018f490dd1474e8e98e951b52463c6d58e970cc20fa46768cf10b4646ac78c91d916a21c841468303226236445d08b9716da2dcc6b68d4d19be372c6868dd5169a42246978da90cc20fa46769131172e2dcc6d58e971b963c64678918f051a36444409089063a3de48d78d591a7234042e990429a5f414c21290c30ba6308c6978d9896a346ac8ec87b523a63a546d4918f1b563a5c33083e919da33c478c8a3b16a240247f28cad21523fcc6e5900b15b636445db8be1049e174c8828ceb12b610948e68e6896a346ac8ec8b1723a63a546d4918f1b563a5c33083e919da33c42d18f19172e2bb45b68b73174235b46a68cdf1a1a409c5a88e951b522e5c6d58e971b9619841f48ced19e2168c6408cd716da35b45b987b5162e3c647048a731ab2093c2e98c1d1fda325c0088a13182637cc5838b0f1d69382674a8da9172e19841f48ced19e2168c5b68d6d0f6a2c5c78c8e091d2a36a45cb8b271b563a5c6e58c8119ae2db46b68b73162e28ec33083e918b21de42e98c1d1fda325c50991d717962f7465e8fb118e2477422e8c5914762f0423083f11cde35646a78a6115461bdc6d789571c454776829851912b647728ebcb170ef23a546d48b9716da35b42e98fed07121ed48eb4e09849e174c7f68c97002237cc5838b0f1d692d466c88ddf02aa0c747bc824f0ba646a46758b51197e325c44586bc9a5f34bc69851af94de2a8c2e891af05e2388a807ced70cae3b7a821c4610cc20fa46768cf11b52463c1468d9121123cec31d9131172e2cdc59987210f6a3c6482184610cc20fa46768cf11b52463c1468d9121120c740aa888122622e5c5b98b6d166a2ccc5988a6f17ce1c843da8b171e3231848078c8d19ca37cc5878e0918c2314c6d48dab1e3228ec5e0866107d23cac7c189011bd6341c66d8d8b154a44fc53487c51a7d382610a83c7028e472c7c189011bd62fec72b8c0b186e382473e90571a9d403e6308461051a1c843da8b171b520fa4252872d201e31846298da907d21b5c00881e31e563e0c4808deb17f6341c72b8b431816303c6068c070e9e0bdc7a6500f9be62c3c8078997060212946298bfb1a0e395c7558c3708aa39f4742500f9bd624048075043a186153c4028d4f208604c47c18e790326472e4df87c91e6d441658b91051be646e60088c8d192e32fc0d391b8a20b31642308d5915461e9c88291cb218146a65db8a3b23512d465378dcb18ce150c6ac8aa321de27547074c13976e2c5c51d8c5908c2414c28c895b23ba2ecc63885dd1f6245dc65e4eb58ba63fb464b8c1d176e3a546d48b971b563a5c6e58b731a7234046408cd7166a2cc478c8a3b1d6a174c7f68c9714260e247978d7319ba1b846448ccb183a2edc74a8da90cc20fa46768cf10b463c6451d91df18262f7465d8cbd1f6216e45a88c07180a476c6d385dd1766313c72f903298272edc6d48dab1476304c6f58e370bba2ecc627839b19b6008c61e8f8c9d6b414c28c895b084a3ad48ee8c71221a2d046ac51db988620fc8ed51df98c227ac6a287c91f0547765db8bb30bba0b7c6d38a5d13ed475e5db8da9172e36ac74b8dcb16e628ec33091d718b236a41f4846107e235646a78aa30dee447c73a919b1886476e7c187c91e61476668c8f18a3af414c28c895b1766177471b51d58e9640f2609cbb71bb646cc3a54b818ba6093c3da8b1715ba19ac6538c9b239e1b5c65f82791b15474e8d591d317012d361aa853f1a413d367a68d171c8e37dc5a6811718252d3611d8b4d1859411655185d11c4538260aa854f1c12430c6219044a3a734d41819016969f2d3c7e351d19e763ae2704c0bf059638225a8cde71bca2b4444e8b511a8a23247e34e6f963a3004264866908c20fc464e85d30dc20e2464b8ef319ba3cb473785b916723eba8e7cc970022455e3da8df297032e048b44d3b8332305c8b74b81976e34d48998f19147646ac80b8fd520a6) (ReplayFast.packedGroup 6 0x1fb47b28a8923822dbc5b890732336310c6e887c91e623a741c48b43004632fa8d6d0531b523a548b28d35202e03445c891a9063a46b2657cd3522ca405c0688b911bbe32bc6bd4d999b523a5469a8f191b32349453891b51722451c28c8a3b1baa1bfc4ef8f3b23563c1a8dacda91b32349474a91651a6a405c78c91b50caa45a28daca71176e435a6cccda91d2a47048b28d35202e2dbc78c8d9922d205dc5898c230caa36345c8880d2369366669a8d9923822c4c2e98bb722ca34d480b91331e3228ec5b88d93230a2e444ef805d09d63d4460e8f071eca1b841c48c9722ee2be457e8eef191235cc5098ba322f63ec46d38b7d21a136666bd8ca919ad41c68cc802a9c0331440988e011a9d44c60bf8d0ea383470433083e919da33c42d191311d2a36a48388d99226a463c8ef8a6f027e3642578c41f15e22bfc5828f36a3bf470433083e919da33c42d191311d2a36a48388d99226a2bcc5cb8d4d19be292c52b91df1e3234648e0866107d233b48988e951b522bcc5cb8a3b176e2d0433083e919da33c48e091311d2a36a48c785a320e2366489a8af3172e3c6409f8d9117c22edc68c8a3b239219841f48ced19e247048988e951b52463c2d190711b3244d45798b971e3204fc6c88be117ce174c1278bb71a322c5c20f8aab1b5628ec5e08a2b144e295c627800d073640cc80582351366466c71b8e751c1a290404a88d70e163e4c7ef8ecea0173a5c8048fe5201a402c66d91051b9547267a48f7317661ba43f685dd200643040d58e36968333ac28c8f490dd2109480151df842e4002882c023187a441465f8b0f2221366653891c11b3244c2690cc391f193a6e47d8e149b3319841f48ced19e2168c5798e951b522e5c6a68cdf1496463c52b8f191b323c6468c866107d233b467885a315e63a546d48b971a9a337c5258a3b14ae15b48008bb71c0647626cccd911b3228ec5138bb7234223ec70a4d99a002461e20f84d90ba62394589915107123cc46288d19150629fc74a8a3b19da38046a7813119d614648c34e0182421f3c8958e011e3a1a528d0cbe100ba3d948cd91a11ce9461e47d90031c2a3d0c37451d999d609ac28c91d8a1f343e47d95131a38244c48c38a6f027e2e428c3d1311e32470469a91871952335c667813f172236648998be11d81366610b8db09d832ee451d89951d863b0479d8dbd1f71340e4ca8ec6a30f470469a8ae7227632a466b4e4f995e333a5d7cbb71d6544c68e0913714e234d48c791331e3228ec8988baf209213642b68b91236e44ac6ea8ba91faa414a5d7d1c11a6a2b9c89d8ca919ad3f562e98fd4a36f2ee451d89df236e46cc7838bd71b9e14645fd9053175e23942e98b131c9e45ba824cd351952335c6678db11a6a3c648998a711772435c82984e10ba6107c8c78a3b15e22bfc582904915fe44cc82984e11626174c5dc841f231e28ec57991871ea2048489583890d2a277c6d28f311e3a3c2478387c90bde267c6e88d031da541265c88be1236e44ac70a8ba92092316479bcf370d96064c5228e78a1af28ec86b51319a323c62862caa7156e103a6eaca3b1ba9474e7778ad10f92346c8e951b194de4532549c13104ce13bc73c51c1a382308c54991b10cc20fa46768cf10b461c848c78d351d2a3c6486280ed13660a348988d91172e29bc8a68c8119ae32ec33d81991b320e24696880d1a321ed47988c511d3633ac28c8d211e3219841f48ced2362463c69a90c523822a4c181913119e20a346c885a318462e5c4d98a6f229a320466b8cbb03323664696880d1a323a6c67585190e423a541588bbd217a33344408fb317a234c485d4d219bd62fec72a8c61084a389a572d09517c63ee46f48ae49ab327c44868ef69d3719841f48ced19e2168c4d98a6f229a2e5c6408cd7197606646cc83890cf6325c00886e116e62cd4598918f1a6a474c81a4ccd97423384686510f94e2434c8878ccc993f12946728e54952719841f48ced19e2168c8d89071226a29c48c78d351e3243143828a931e3219841f48ced19e2168c8d89071226a47048c78d35193e4312549ca9319d5327e0bb8a71158a2b0c74a8a3b13661c1433083e921c2353c09882671626174c7ea8c9f0cf61b841c48c931d362bdc5998b371cf2316470a4e9ba31e168c5768655172e36447ff914d21b332ec66b51c1a362463c33083e919da43148e090d9172e29fc5418fff195a3fcc8e7c66107d233b469a8f19215e33ac678824f1d2a2c5c56d8cd70b461e044d980d11b222f8453790f51c1a24140cf8cbb1a76473c62c83f11bf6353a850caa314e6428286cc66107d233b467885a31a9a431478c91b1231e2bb466f9027176e26cc86c8661218a3c6451d83e919da33c42d191b1231e34d45988b351902335c5768d4d19be409c8578ceb238216b468c87b50ba6307458b8f5107121b846448e9aa1b336446ef8d0d211e2e8283fc4530b5a11842a18d4502ce37da8e9cc890ba61ed458b85ad1e6244fc77b8c3d0046250c7c68ce3161e1ea46f94f238aee30dc72b4e9b9e5e35cc5db823507d23acc81a8c4f19c63a6c63085c10aee2f746d38cbb197a310c89f8f229d3739d471b919b188631847c18ce30f92322474d51c1a31e34d474a866107d233b467885a320e21c1489a91c123a6463c69a8e950cc20fa46768cf11e32)) (q (ReplayFast.packedGroup 6 0x46b467691351d8a28a45158d7b19ae29548ce8ced195234d46758a3314e2204c70a4ec5a31633b467885a31af6335c5198bb7178229c46668ca91a9a34d466f8ceb1a1a2e8453d8ec5144e313c3698e1722cd3b167838eb71766277c7628e6b1c2a2a143e283471f3a3d028c5cbdd19e2168c6bd8cd7176e32a46a68d3519be33ac6868ba12322256c71b51c3976e2f748c8895b1c6d3e7655d8f9c9c2f1c1470b84f71ac22f946ed519d9e421a5277ed135230a01747b28a3313be1c146b084f7176e3c1c77e8ccd233a313c5f28a851bb546765db8e9312b62a140868fc29bb716dc6b18cd516762d746808d391b1e30d44f89111205d46b68a68ced1af6335c8018ced19e2168c89a8a33176e29c466691ad1af6376c5ee919d1d2a28a452a8b15164e28cc5db8a2b1d7a3c847b28695225a30747a886e1199634b42298c0115f238dc8af8c611af1467666b8d351951376e5148d7b19ae2edc5158ddb1d2a2b7c52a8aeb162a2c9c6768cf10b46335c5198ebd1e4232ec7b98695182a09b4627912d18023d4468f86e11a5a2be457e8eed192a457c8ce91789bb734d465451ada35a2f746ed91651d2a470c68b918aa387470c5ee8a33176e29c484f8705046a3afc70a80c31c6d427e6278da914f62f745198bb71782314c5388d631ac216dc84f8bdd176e314c4ef805d1dfa3c247b28e3701e22a147e1509fa25a39ac70a87cf0f8a353c5428cd51676008c6808d39213e35a48cd890b0e963d047b38f08a3873c1c5d989df0e963b1470a80c31c6d376e7e28ba0a3273e3c7e6519ba33638dc7c18c611c8b157472251ad9af646b466b4f199f1a147a8a6d13519da2edc8c28cf100ba3d948bb914d226a2edc8c2805d1eca45dc51989df1e0e313c6768cf10b46291c6668b151e323a548c98a291bb5464e89d919319ad45366c88ba3162634ec64b888b105546b658a9193997609b48c94ddb95be28cc5db918513be3c1c62787051ac216dc02e8f651dfa1a5478d84f718a6358c57e8a851f8633546b58ddb16762d745f28d011a7243fc6c786e50d5e30d4516cf8f0191347e17b84e122fa069c68f50ff8d2a3c743828b9509de43fc1658d4e9e332c545938ac31a6a405c60085d3183a45f456f86e11a5a2be457e8eed192a457c8bc8b5d15123bda8c7cc0316ba3d6a801cca919e236427e2cfc51a1a353466f4d6780be359a688ca3d17724042818d08b211240c284ecaa72139453e27b916d1b1e2da48a74b9797e63b7a874c54f126a31c487490c69603132456e8b011be543a686f89f721d231da853ca771bd2429c7dc4d99a21a3882833cbdb20cd47063d18d6ca237186c88d518794ea28ec5dc918694bf29d452f51879f363aca666cccd15fe461c8e08b711b322e5c33083e919da33c42d18d4d19be292c6889003226a3ffc10b900717c22edc1278b1d14de124c8c78d351e3228ec66b8a4f145a46b467585d3229a470c33083e919da47045b88d99172e3c641cd8c4f231e34d45258cf10b4634448019135230e353466f824f199a085c8038dab235a33ac5b784931a32174c8ea8b1d14763a5c6e58fe5201a441466d51d59d2a47546f551c39e0e131c3a5870b23852bc60988af0a29b2f8453782351366466c8a68f8319761f2481c8d3aa35b2edc8d485dd2359461e6cc91c10cc20fa46768b71172e292c67885a31a22400c89a8ccd231e04fc6c85003999a47045b88d99172e19841f48ced19e2168c6a6918f1a6a3c64516900314e2337c8c38a711d2a28ec5418a4f14fe33b45db90d719d638048d08a3b1c0546866c891a1225638546a78c590ba613845785187a30e401a801cd191e3147665b7829d1bea207c3a78ef69c1b2f6c7064ccd9b3219841f48ced23822dc45cb8cf10b46293c5258ccd23b2353466f900321223fca8eacbb7236604348ea50038cc20fa46768f19238236648c78b71172e34d45db8a3b1a32400c8e08b711b322e5c53f8dab231e19841f48ced19e22a0c7ff91cf1fca1ed478c8d19049e2b6c51d8e971b962dbc8548b511b21400e67585191ee627242129002a3b33c648e08d990cc20fa46768b71172e33c48c78d350b46292c688913514e228ec68c91d918a636648e0866107d233b45b88b97149633c42d18d11226a29c474d8ff3149e33348c78d351e3228ec8e291c6a3b333ac135851920061ba47a191c69d3719841f48ced23822dc46cc8b97176e292c67885a31a2244d4527918f1e3228ec5168a711d3629c433083e919da47045b88d99172e2edc8c78d351e3228ec68c84eb23b2307458d91c116e236645cb8f19147629f453f8b6f1b1a002c7d888fb18e241c470a4e9b9b22468474d51ad92b640f26cccda91d2a468c6cc91ad226a085c6d48e951b3234d48998f1915ce393c8248b9114de2f846548cd71d8244ea824cda91d2a468c8d69135027e36628d6ca711b523a5469a91331e3228ec6cc91ad09b241245c88caf236e43846ea8ba91faa414a657cda91d2a3664573913b200a335a824cd990ada46b68d68da91d2a366457390492276401466b514796b2056c2a18b1f1966332c180910b16fe37d28d6cd191e31393e7278db09b3336a474a91651a6a405c8d18d99226a03445c8830322d22f848998f19235a34d48b2901701a22e448a38a6f0ba6093c58b87b522660c0c8b48bb7195e) (ReplayFast.packedGroup 6 0x212c3c085b71b8e2dc45b68cd51512275461a8d2b18ce2a6454b91d5219241147bf8c250cfe3e9c69686df061638e470c8d4518b20fc463a8b8b18ee31ec3c98ee1120a38926a2cb17201a309433f8fa7192e00441c48f2d19ba174c3da8b711a8a37cc7d787711bb72c1c2dc4d4596e6309433f8fa7199604c46a24d2b9b562dcc84d8d0f13aa34e4683884b16e22db46958dab16e6426c68789d514e6341c4258ddb1b5631648068ccd165e16dc66a8c35162e2dcc84d8d0f1916371c5338a6d15463dfc66d8c8b1a122ef46668b2f0b6e33548068d070b5a33246278eb299b730948148cdb2301376e4638e0e9a57432465b4cdb8dc23bac594500d9b562dcc84d8d0f191634e4683838b1b8e2dc45b69095201a36ac56e8b7116da2dcc5978ccd1a72425484d8d0f191616dc59b8b3119b62b746838dc7166e2cc48128c4f073634ac2648c8e99b733545ae8cdb1bb60a146468b170f6a093c6f94ddb9ec215a2806c6791a862a8c5508f7f18ee342463d82ff0bb621cc5c94b218bb60f8c7074f619a0e212c5b88b6d0ba2437c6a390849a8719e4683884b16e22db44ea8a7322ce383c63b85db18f5336e6d5867916e634e4683884b16e22db462c90c913aa32da647c5ad162e1ed46478d3c99172a146d58c8b16e62cbc6668d392136341c4d985b719b22dc45b68af315da335461e8cdb1a8647546878b551ec236ac6668b2f0b6e33545b9909b1a72322c66d8d4323aa343c5aa8c3d1b8e2cd45988b21201a376c44a8ce3169238047af8dab1916333459785b719aa336c6a18b731a72426c8ea8d0f201a431c59a8c3d1662376c44a8e5716aa338c5a48e01180a302413e8c7116423d8c2a78d070716320466b8dc71b9a37842d188f307923fa45c98cbb197a31b486b4f639ec633e46a690e90b453d7e5c58cf11efe33ac2d184251a9a3d8c67c4f61962e380c84a85011ec238048e785a31b22353484390c119be409c7af8c2720bd473e6788dd71fe712645c54e039b562dcc69c8d0707162dc45b68c6f15ca375c6e683c90c5e437c63b8c7b23430bfc4848b9295cb33645728d90a1d336ac5b98d39218e341c5b88b6d1bae373431790e89c034164056821519262e1a86bc26d1bc947566e391d50ba213cc6f04ddb9a5a2c8460e8c9c9a872cd4598807916ba350c84f4cdb9b56333459785b719aa30f45b98d392136341c4258b7116da2cdc59a8b3118b2336c56e807916ba19ac6718d0f112a43247aa8a5b0422319c65b833b18f631dc86f8dda99b736ac62c8ccd165e16dc66a8c3d19162dcc69c909b1a0e0e2c5b88b6d162e4754687858d19b631c44038f61218e3d8c67c8d4d0b46375c6e6862f0792437c5c99039a0b631da67ccb3516622bcc5768cdf204e30745fd912119f2395a7b1cdab16e634e484d91d51a1e431c6388d070716371c5b88b6d17ca02546398beb18ee31ec17f8b93079233ac6f090e917153d866d58cdb18e2322c5b98d391ebe3a5c8454f5f999a2cbc2db8cd5187a2a245b88b6d166a2cc45fd8e57094a04b46728f5f1ec23d8c3908e7d184e397472a89bf0cf6354266dcdab16e62cbc666909b1a72322c2db91d51a1e335461e8d0708ce33645b88b6d166a2cc45798aed19b6421c8068d9120ca375c6e68cdf215e146451d9027218a2fec63b8e5718f604b44848f611fee425266dcdab16e6426c69c8c8b23aa343c8068dab16e62cbc666909b1a72322c2db91d51a1e2c5c66a8c3d166a2cc466d8bfb18122c5c5798aed193a34b409286bc99b7395c44a8d2d1d2e422c611835922413f965aa8b1706b23f92882cfb107563152806cc1d199a2cbc2db8cd5162e2d541ac8fe5993a34b4665800b0602372e7d8879f1cfd3fde2808c271c71422e6df8d0713662bcc576902719be419484590891fed3a5e68389b319b243046c88dd7215e37328eacb7116da432453989d51a0e212c6e38cb71c4626ec5518de095cb341c4d98b7116da2b928cdcb17049e174c65f4ae594de2b9284fcb3716622b743ec4c8b9b562dcc6668d392136341c4258dc716e22db46458c5909920fc42308d0f219229cc84f8a9f1c4244247118a8d18f61bdc63b8b8b1db2195c7bf509f9b562db45b88b73165e34e48648d07109616dc59a8b3119aa275461e89431ba632dc6718a6d18ce427a645cd070b5a333459785b71916250c5428cd4a13f3e4444a4f4199062bcc57690969a0f36ac5b98b7116da35b469c5025953e2fb48124c8b9b560e2c4258c531b8e3a545b98b7116da2cd45988ce31916225409882f70f9234147ae8da31a0e319c357909b1a72425468788771f3a353c5d286a901962e4a7cec63f0d1a32da850c8892141322e59a8b311916338a8b3ca730d56408a836cb1520d93b1668d8ce29ffb320c8018cd7199d374e6d58a7316762dc44ea8d391ada43244258e229b5335a467f85b69ff335ec6678c83145604fc7fc4a4d948e2934667913b190603447fc4d01976e45da6b1cadd15b63dfc59ed1651a6a405a6d5cdab167a33346808d629b1327f46dfcdbf1b1136ae6d58da91d2a374c899cffd22652e665ae8adf15d63bb464a8b990dc93e165ae895315be2bac7768c951f0a2e6610885f5165935862188f13046a358427b80331bb6110c5cc51ad964e307458a8f511a5a30048af86e116ba2a2477b4efd9dfa))) (q (q (ReplayFast.packedGroup 6 0x35342d18da31a722dc45b690c91e49427e6d58b73213619e46874f259b562dcc84d8d0f1b9a2a8c5398d07109627547074da39b562dcc84d8cc11a1e341c4258da31e4a36ac5978d4d0b46427c6eb8ccd0b6e2a1466a8b5d204a2b745b9909b1982343c6788b3716662cc439f87b90ad22e2c58b82850ca202b46468c931be62b3473c4f259e4a36ac5b98d3916e22db48644f2593aa32da7b0c5db191f0bfc5c9509f9b56333459785b7150a33545ae902516e6403469c8b7116da184484f80c9191e3d8484a4c8f897a30d47c74da39b56333459785b7150a33545ae902516e6426c6608d0f1a9a168c69c8b7116da319c33c89bb212a375c61a86111b4540966d58b73213633046878d4d0b4633c469c8d0710962dc45b6869d09922e2c6eb90c913763e727b0cdab15ba2dcc84d8cc11a1e35342d18d07166e2cc47b090250da60e6c6478dd69ec336ac5b68b7116e62cbc6668d39219233c4683884b0b6e2cdc5998b3119aa3d8433c8b5d0ad23e748ca86511716375c6498a92998335342d18cf1201a318468380ed19823164230858d0cd6375c5c58dcd0a3216747134e8b8f6a40346308d070c0e23ac5d285d3205221941c48d1d1d163c946218b2b1d3933065928d4d0b4633c48068c611a0e03b459b8b3115e62bb46608dab1a9a168c6788ced07d22dcc69c8a5916e22db488b8dab14762f046a685a319e240346308b731a72341c15889b318de322c63890c720ca430488a8bd1179e422c0a58d09001a42ea645ccf119da0fa452c8c8b16aa4172645ccf119da0fa46458b251bda0c046659028a22f425482e8dab16e22dcc69c8b6d1a0e437c63b8c7b19e2445c8068c61071624d45aa82ff1726319c7008b8b0a9e1e4c4fb4cc19b9a1ed456e8b59198215a439085ad050a19443ad8dd71e6a324c67486bd170e2c9c5c591cf1bc6300c588859d0d4e38b46338df49bc7333459785b7150a33526f3c39b177a12e45fa8d5a9b4728b484f4c8b94b2322a88aca6f17ce341c4d98b7116da33ec7da8c7b0256445463b4f338f6a326a645c50120b940366d5900d19162dcc5978ccd1a7216dc5428cd515123ccc1ac8da3186a31bc5aa8b2516e22bcc576919b049e174c61286e1071234b46658b4d1ae63cbc40681250dbe114c18084611c8e397471c8df50f922b446a890c70f3e379c6f186bc9b4736ac5978da31e6637342d18d4d19be322c6e38f7f1a1233342db8a8519aa40345b98d391a0e0e2c5b88b6d15e62bb484a8ae517de21cc60e8fe518e231cc5f2828d204d3cce8068ccd165e16dc5428cd516aa300c6d18b2519162dc459b8b3516662cc457a8af315da2b743358569050a1944064875b1eaa3ccc79a8cf51e5e33a43da8cc10e422b2c5668ac90d7a3e8c7298b2716221a9c27c8e851bea02841528b47169e41846a44da39b5640346d184610cd6322c6668b2f0b6e38645b88b6d16e634e46409095150a335461a8b55169a1b848cd4b4d9dd62d32640d00d1b4616342308c591916341c15880ed1b8e3a546958d091a4633ac2ce85190c5e0f247084e19965e33342db8a8506b233526eccc871be5368e6668b2f0b6e2a1466a8da31916376470c8d089bb336ac51d8c6f1bb240345b98d391a0e26cc6408cd715e62bb467885a31a9a337c66d90c7200642245378d0d1f722e845e7908c9b4736ac6668b2f0b6e2a1466a8dd9201a322c5b98d391a0e0e2c1588dc716e22db484a90df18ee31ec17f8d2b1a12368c633881f172618bc6754da39b562cbc6458d07056233342db8b7116da2dcc69c9095150a33546ec90df18ee31ec17f8d2b1a12371c74a8deb1b4633c42d18d4d19be40345928d070716371c5b98af315da2f4c5e78bb71b7231cc81383c90d521c846758ba518461f248de4da3a336332c2298da29a8b308c7d34da39476341c6e38eb32022313c6d18cea9a572ef40068d2a9bb336ac638900d16aa2c946458b731a72320466b8b7116da386468490872006445c84a8501186a308482f51179a0e2dc45b6890921be42126aed0af19d5386680e8d069a572fbc43990ba99b72d545928af315da140461a905f1bda308461383011e6a1af2806d00d1916336c684901d1a0d40366d58cdb19162dcc5978ccd2136343c8068d2b150a16dc66a8e1916ba2b7459b8b33166215a458b82850ca232346498d5d0f6a37cc5668e79171618fc88b4cdb9b56322c5b98b2f199a426c687900d1a562a142db8cd51c322d7456e8b371662336c6d58dd91b562dcc84d8d0f1a722dc45b690c89bb3371c8068d2b199a2cbc2db8a8519aa322c5b9909b1a1e38646ae8ceb0e7e36ac6668b73165e426c687900d1a562a142db8cd51916376480e8d069bb32a8c70c8dc70f6a37644dd8d449bb31ed458b8d071096371c74a8c8119ae2cdc5998f9d196e38846918c6914ee376480181931842332c64e4cdb8ad20a1466590289abb16b46ae4d45993233aa70ccdab16e634e46e38b7116da3164264869d222e33ac4dd9194a22f36ac5b68b7116e634e48648d0710961e045798aed1a122e2c7ce868d153226ec6eb85a31a9a337c5de8a731ba631d4533912718ee2e8463d91171a1934ae5428d2aa3ab36ac5b68b7116e634e48648a731a0e212c6788dcd1a12174484e9109210934ae6d58b73165e333484d8d0f14e62c5c8068d391a0e) (ReplayFast.packedGroup 6 0x1c1451b88fb1c2940e66e690391b5639c466f902120ca2dcc5978ccd2136343c53890ad18e240ec8b8888b20262c7c6d18d070e0a2bcc576906f04c60e2469689ff1ae6203447291630cf628cc6028e551c2a37346788b732136204c62b8dd6a0732eac5ef8a591982375a52cca59166e2cc40ad8d3d0c224172810cdab16e62cbc666909b1a1e39c466f8a71215a31c481d91711156404c6788d391a0e26cc3828b7116da2f9c7dc8fb7179a047463d8c772042373481c890516b2299c7058c5912e2432e82c8b8aa077341c4d98bd7183a3ee483250ad9b56341c4d98ccd165e39c466f90ad20ca29c45b68b731a722dc48438fb917ae45c44558bcd1f6e2f9c8098b1f0e0a047463d8c772042373481c8905221640ec53391cf1c1542b65978ccd20262c7c5388cf11a0e1c1460e9171142609a44558fb1215a28dc47d90cb21c2382c6eb8b8b187e01945c350ad9b9a1e7c5ac8e7e9c5728cc1a38e14a19709ac6838705146e38528b8cb2f199a404c58f8c97196540e6683812b14663b32738cdab1ce22dcc84d90391a1e33c48b88d5318b229c45198d070e0a2cdc5988af315da432c7358651187e24446498b87171545c647d8a331a0e1c145388e149ce3373447d8d52a07340e46788b73166e2ccc5988e7118b20d1c0ca80af1bae2e2c2708b130ba62a4c0c9873d04d2332c64a91709ce329e45198d070e0a385281ccdcd032a354a724d01d1a113fce7f98e48a2272f948894cc18792330431790389c07098c7d84ff394b2207c82e4c9f984e2cd45988bfb193e3c8a724cb551f212c3e6838b2f0b6e30dc61a8d0919aa2ef40ef8eb29e333c6471c4e8b986a2d5482f500d9b562dcc69c8b7116da433a660cb7116da24244f690849aa729c45198d070e0a385262bcdab0d4225c46878b8b04ce315c5ac8d52a3ab29c45198d070e0a204c70a50399a0e0e2c5b88b6d2071368e6d58b7116da2dcc5978ccd1a72368c84a909b23aa343c6608cdf201a093c8098e8b08c22c3c3708ccb192e0c040088e4915e62bb45aa8ff3204e2edc5f28b5508c2093c5928c611a0e0e2c11a86e10712332c1808ded18e231cc71a87b50ba62f646218f8d022a3cc2724ce491ded2c3e6d58b2f199a2dcc84d91d51a1e404c8cd503998e62e4c5f590389fe711841278b2516e22db46a28d2d19960c2c1808ded051a39f2745cdab165e33345b9909b23aa343c8098b7116da34e46d190951d163fcc587828d1c053fce6d58b73165e333484d91d51a1e2c94809824f1d1635143708a891ded404e2db835920253a2e6d58b2f16e6333484d91d51a1e16dc7458b55150a3352745cb2f199a16dc7458dab16e6426c8ea8d0f164a329c6d1900d233634b41b88ff3187a39c27f9cdab1982337c8cd8c970022093c5b9909b23aa343c665830119861b845768af3204e2edc5b88b6d1a72368c84a900d18c2341c6e38f8d189e3fcc68380ed1b8e0f247154ff39bc228ec7594e8b950a33526d1cdab16e62cbc666909b23aa343c5928cc119be40346308d0701da16dc6e38af315da2a1466a8b550a0230d46d18a99049e30947458cb32302314c3708ccb192e313c1808011161e2d34661814b204e42bc7bf8ff31c4d368e6d18e8b9b562dcc5978ccd2136475468785b7150a33542808b55164a40345798aed184a32cc6968ccb024a0c0474584610cba42b435e4e8b9b562dcc5978ccd2136475468785b7150a33542808cc119be2c946128cb3192e00441278ccb06022a245878cc31a5a1b7c3708c3516aa31bc8068d391b8e2bcc5768ceb169a33b45c5814b11d62e9419590271d1631b471d8c71218e3a5a6d1cdab199a2cbc2db8a8519aa30d45b9909b23aa343c2808b55164a330466f900d18c2341c0768dc715e62bb4629824f184a32cc8c086e11996325c627830100222c3c5a68cc30296409c715d0af1efe38ac2ce8b8a961f2c946534e498f6a2c946f98b0f1c9147566d58b731a7247545518da2a3ab36ac5b68b7116e634e4864824f163a47543da85d3232a374c62c863f2296427c6d591d516da2dc45b98d39219246546e98c590c7e452c2e987b5049e2c746358b3716662bcc8dc8df315ba358c7928b8b15ca04c47a88ca11cf1427e6eb909f15ca004464b8feca2971ed41278b1d1b8e2cdc59990290712325c6498011213e32647bf914b1715374e683884b13aa32da84fcd071096371c6f08ceb15ba37cc62c869d196e1bdc5c551d59b5640346308b731a72341c42589351b8e2dc45b689bb23aa2b7433c909521922c5c3da824f193240a46758c97002237cc62c869d14e627dc5c586f70f2631d484251d59b5626ec5b98d391b8e47546d58b6d16e22dcc6668d3921924034635909f212a330466f8c611a0e24d46e38af315da15dc32e8689204e374c5518aa114163dfc63b8ced18f62e9408089f69ba736ac5db87b516e634e46e38b371666368c7bf8d091ba6316431f8b8b026239e40c98ccb2051374e6d58a7316e62cbc69c8d0710960ac42db8b7116da374c8848cd518f62a34547902518ed47566f08aa31b4540963ef8d5a9b472db45b890c914e62f04683884b14761744822910905e231ec7668be918ed33066d5900d16e634e484d8b7116da35342d18cc11a1e368c6e68aa3204a26ec6eb909f212a15dc8ea50259b562dcc84d8cc11a1e)) (q (ReplayFast.packedGroup 6 0x2c6c7f64cc7958e19743d18b6f198e2c345aa829d1d0215ac4558ef719de404a663cac7184e19743d18b6f198e354c6c58b191d15404e2a88d969aa71e8c10a81c51d06341e5c28d96998f1e8c4d085511d06331c6cb5125a24a395284bd09719052e766b485b720d62e728b3caa122cd33365638ccc95db150c7c34af397c6068467d4dbf9df636245738dbea0df2c4c60b906ea28b0b7c2a44cd98f7216747164f4197c63ed27c3c9c31a8937f645c859d1bf936ae25c8548a13335c43d1872b2131417e6198b5720bd36a66d18da8a1ff43fc6d54f999b463e628d3cda3234d334e6d18cd29a1f343c6d55009a01236aa74fcda31d3d36fe6df8f869d43368c7504ead9b463ab2758cda31d613abe6d18eae96eb368c5ba4d759b463be2751cda31d452bde6d18af69ad3368c6b44d899b1235d269ccd391b5529666d184eca26336ac5ca91311ad9431e6d58d39218e343c8758b8c9b472b1c6d1519f94662f848cf4da39b4629642d18d4d19be3d0489a8cd9228a364453a8af315da28cc6838d5315e62bb46d191450ba62c4c8a88d2d024a0d9a6a9d02717c2436a8a2cda314b2168c6a68cdf1e8244d48a28c591aa545166d5914515da29642d18d4d19be2bcc80990271f36368c7a091351466341c5d78c4f183a2c6c5b9909b0e0a371c59b8b33166229c48878d531cd634f45978c3f1222174c14286511a1e332c6498e2b1f5633ac5668e7917153e6e6d18a590b46353466f8f41226a28cc6838baf176e1c146e38af315da29c48c28d0d17423e6c8ea8de0a027451458d8a590b46353466f8f411b4644d46e39013170e36ac52c85a31a9a337c7a08da3226a2dcc84d8b2f0d42343a5c3ca590b46353466f8f411b46354c89a50138ba645441c48c9320262e1c6a9917102420b9c6f05171971633ac1358f7ea02736ac6d18a590b46353466f8f41226a29c48a28b732136341c3828dc71a1e354c71581951bc12cbe8a28c1d1b4629642d18d4d19be3d0489a8ccd165e371c809917116b222ac4098971219633aa8a2ca590b46353466f8f411b4644d48a288fb1aa5451652c85a31a9a337c7a08da3226a451462c8d52a28b2c6c7a88ccb08a61b8464a85d3228a13846e38b73166e2cc468f8d3d1dee3dfc0118df702622e2c52c85a31a9a337c7a08da3226a25c46a951459b562dcc58d8a590b46353466f8f4109c2368c89a8a332136341c6e38af315da313c5d79027228a29642d18d4d19be368c7a0913518b2354a8a2d14514b2168c6a68cdf1b463d0489a88fb1aa545168a28f511efe354c1c486a112e2324c6878b8b170f099c5c34b6d96ba2dc63088f8c94b336ac52c8a3b16e634e46838b7116da2c3c84a90111b5636fc5b88b6d16e634e4587909519e2341c52c8da31ce24074684913519da08d45798aed178e22d42e09093174a2edc6734bc79b5636fc6d18e7109c22dc45b68b731a722c3c84a8cf11a0e296451d91351e82337c676866d15e62bb45e38dab16e22db45b98b2f199a34e4587909519e2341c52c901d1a1233b41f4909b0b6e2cd45988c4f0736338c66a8895004630f47c88ff314da350c6874bc79d662efc5e38bcf176e2ee48498cab18463e1c6d68b73162636326d6c80d1caa310c33d89bf17562e943ae8daca023375c8088bcf1b562dcc6608d389b5b1ecc6d64a5b987a296a587cdbf165e33c46838a591b4639c480e8d09147644d466685b716e62cd45988af315da309458790a71b7e309451d8c011a0e2cd45988af515e62bb4857901121262efc5e388e502962c2c72b50a79bae15dc43d90a710f615dc2708c25166a2cc45fd8c9f1e462b3c7d48894a14f424c5db8eb3189e0e6c6718cd5112a36345868f909f5334b47d44b0b912a12946968ce51caa2b3c33d91511fba2c2c79c4a599b562dcc69c909b16e22db452c8dd7214e343c4dd91949ba7313c3698cd516ba4602853cdab1b7e2cbc52c8dd71b4639c42e98b13226a2dcc6668d391a0e08d45b88b6d15e62bb480990a71b56332c1808b2f1b9a2d64666901314b2375c5898cf116e634e45b88b6d1ba636ac66583010dc22cbc6e68b59199a404c52c8dd71626368c738913519e22dcc69c8d0701da31bc8068c4f206211542fb8ef71716473c2ce80791a1214f471350319b7e3d0466f8d0713662bcc57690311cfd40366d58dbf18de332c18086e116b22cbc66690131626368c89a8f4119be2dcc69c8d0713662bcc57691811dee11548188e7e9ba742543178dd318b241648e74dd39a0e03b46e985f715262e2a6e9cccb06022d6468380ed1bea0d0c5498b8aa14f32cc8a8902f17ae424c84a8bb7082638da549c59d079238b2818cc71218e40c48325181984a30d48c04a599b56174c5898b2f1b9a33c467683e916e6333484d84e114b236ac6d18e710ba62c4c5978dcd226a3d0466f8cf116e6333469c8d07109616dc5b88b6d166e2ccc5398a931b562dcc69c8d0713662dc45b68bd7183a429c8324a93a2de0e246498a9317161bdc864863f1ba6388c33c8a6d153e425466a8c350c22460252ccd0f202632fc3708c9514b139c66d58b731a722dc45b68a711ce24324350900d215a341c4258a67152a388a856cd070e0a3852738cdab16e6426c6878e7119be29c48568c71207645c40648cf119da0fa469c902120ca431c81c8a711a0e) (ReplayFast.packedGroup 6 0xf8c08e8c2b19ba2c246008a57221e0fa46768a9f1b02383c5e889571d6e3f5c53086d31d4a417c7c04ff399ba107c52b8b95213613dc6b68c7700be2a842dc8a611d6e27547074eb7978228ac51490090c52255c7908a391b5d36b68498b13184a32cc69686df172a426c6d686a718d2350c8c58c2521262c4c659838919ba2e546b38d0f1612426c68a8c971802443c1f48ced18563e6c752811d20be3e0475b831d1ef213cc8ea4dad9ada2e145bf8b73186a38ea75bca6f1f6d417e5638a3f172a426c6a18d671a1e3454537910f07d233b456e905f19d6460a82fcccd172a426c68a8b1314ae28ac67f8a292012374c82f834721023ae45dc8eb6a0bf2b1c5ca909b1a2a29bc88783e919da33c42d18d4d19be44d481b8bb91f6e2ecc18e4b09972a426c68a8b130ba629bc5f3841f14ae2f045158a29201229b45848b030b7231a4707862912ae16cc7908f47147236bc0958fb6a307413c89b4d67a1262c4c6128cb3071233742e9841f172a426c8808b0916ae359c6b65101a382424c5898c251966332c1808d2d0dbe1b847758b95213639fc6f6829d1ada2dcc8728c33230238e431380751651462e5638b13221e0fa46768b95213613dc633918b19ae32a469a8f7f19d626ec6878b590792363c81786e119960c048e08e7f1bda0a746b68b7321ca189c8c0518b9a86295c88783e919da333c685918b19d62ee451c8c8314de2e5484d9083220245746d88217230644d28c5cac71a86295c5ca8d0b1772333c633909b2316417c5638b9514de426c841904ea0bf44dc841915d042e36c28c5cac71a6a333c6418a6f221e0fa46768d251f02462c52b8b951a162ee451c8b130ba629bc20f910f07d228a4804919b049e2b741c48c97042e004472790cb193637cc5f08fb91a1e316434e8aff02aa43bc6a780d71e623c6c78e86f71aca31446b5905ea31744d4865904ea3832e548e0909aa2bb256c8ae90c0a0bf1e4c6ff4cc79b8e2e5484d8db1184a1974663905f1ad9440651c86ff1e7644026a1cac7221e0fa4676902b19ae400c5638d4315862b1474f8d2d2056335c88783e919da33c42d18d4d19be174c589919b20de32fc8a88c7d197613848138a331b26462a6a1cac715862b145ca8e9f1a5a443c1f48ced167a33c42d18d4d19be426c27b8d430fda3d942e98b132126347c8a88d8f19d6409c2098bb72079350e563910f07d233b467885a32056335c5618ac51d3e432c8338cbb069634b46a68cdf16264544860902699832e5484d84f71982350c6c78dc71a1e0f8c54f8dac998333345ca8cff213613dc66a857d1982443c1f48ced172a426c6e386af1fe6343a660cd8f1212323a6d6c4fd1c1d350e04a890917da3982647c095191d3fce67584f322452cd661c8b72a2eb1e7c1d591751cfd339e5ca909b0c6216f46b64b7196ba30d45b85093972a27c45b94f55a2622d6458a8b27172a331473f8ded0d4e2dcc8c7808d1f2135f658a829d20da35f473f4ae395c22b8c77a4f139e262f7c8048033088639045e48beb1b8a359269ecb2d1a793d667ac8f5504221b942fa8b2c9e8b056c7a24bc796ba30f47c54b0f958e078c6748a1b09922c5c5ca909b16b247645b98b0f1ad939c658b8b00a023347c5898b951f4e302c8b58b72961f30e48b54d1f972a008c5b950f786b22dca880c9df0d2a29bc5f390091f723edc88090f6a1972e54841909aa2e30c747bc8b95213634545378aa113aa383a5c3cfd91e1d47564ea8cb69cf32c645ac88ab172a37d43538b7318063a928e0c72b238144c66358b952136025c8984acd8f8a3d9c7664e659ae62d9c5b1834106960f347324b2f9772423a604cc091e5141d66668b3b20e9443e5ca90091b514216563900299a72aac5428cd298fb425c89a4aab8d7e2aac5568c7d16d62dbc8424ad99a1e2e3c63e8d6899c3338484b4e7b8d96064c56c8e7a96e72dcc6664b3195662cce5ca8d6d213541d65c79074966f265476150fda1fa32ca6e3cccd172a33fc2808a8519a9436686c8ccea137333469c8b3b16e733fc83a4f9b96d22dac6a08d389777367c89a4da3860640aa652cca5197d3e0e55590df172a36a2522caab155a42128abc5ad22ad469644a82bb2349290e6048cb2978b29fc53e8548a24f2e345778da8967f333459f8b3919aa334c63e8cfea187293c861517f946645fa6c0cc4d18d636027b3c81310723d9a80ccaab203136de6208c6b1b6d36ee5398c6b1b7542fe58c8343217d42c61318c25216128d651a91269c1b29bc7064d03947a2ed4681512198462c748904fdd978a3f727f1ca431fc53f665218fd89fa32b8c7e84ad995b22912596cad91659316e5408c5a97632a045d84b8f971e16da67fccff0b6d2ea67c18ba89b9f3e0c6e74fef98363fba877ca7721dd436e53790da9a53311c6944cb598de32d282fc72b20bd3a2e2808e8a99b326ec66c4ff7986a3fda7a2cb191e893be65b08da31df143ce58e90f2a1e318fc878510994e6442283dc0bf20f53fa61e48fe8a04729cc8114d9f94e2367a653cb1f194d449e5dd91269ec319e47b04e2b94f238aa6a9cbbb224d404e5898f50a25728dc89550e1946e4382885cb1f2215407e553901ea19b0ecc8664c9d963a3272833ca6f20cd2e5e2268b96a2fb2c6c8be4baf94662eba873c72b21cd29466268a509fdb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2de46368e0521de158c7118a8b21963352793d10f07d233b45ca8f271efe2dc45b94f27958e13dc5ca909b1f3631dc52b8d351952393c66b8bb71a1628e406b90ee970f2e448018d911ffa3a547bf8b8717460d041e68f27226a411c5b68a5719ae342c60c8c4514e20f341a583411472107c513910f162623948a8904b071234b46288d73101a398c89288131a6231b44be8e151bba1a544ef8f151e2e3c7c8b08fbd17623a3a5b6cb6d19d5411e6668b87172a2e8c7939135079a0d0452b8cd71a162ee451c910f07d233b47bf8e95144e33fc84d84f71c9e2db46759191208e33345138b95150e470c60b8bb91472443c1f48b950dc20e246b99149180e385c62780791ee637ac1848ec69c2f33345ae8a87144e385c7c68e2b2245470e8378b4906b2385c7158d0ea08f33543698f0713be1c2c71591891a1e2f94823504b96262394825512386b2343a5b6cc1716260d2c5ca8d1f22de1b841c48d7322922dcc6038b6c9e4f0f341a5910f07d233b47bf8b9515ba085c7278f27172a2dcc58b83cd06962e5420f909b182e329c1278fab1a1e0e2453989bb13aa3cc4628895b09e6448c6f74f2799d616b42648e710dae286c7938d83192a2dcc5968b5d0c22229a891d1231e7e01525c3ca5719ae342c5dc8a39221e0fa46768f7f1d2a2e1c67591c309b2443c1f48ced19d63dfc74a841f172a426c27b85d3162623948a8838919963cc41808c51042e44d45788b5d0066359c666803314e22c4c5ca8cff213613dc4dd834713aa38fc7838dd31b1e110c7688f431c5538fe4dd8b952136255c8914d679a1e359c1ac8e3f1d2a443c1f48ced14523164335815b068644d46758d4f146644bc3e786951e363c746b58dfc9c7f37d46f690591b1e31a414e8c711a9e0f242218d411c7e0b8c3c98ee6a3872e1c5ca8e4f16e6470c5ee8a57172a335c6858bb9213613dc4f890f91b1e343c20989d509e6428c71b90811215470e66b8bdd14ae2e54685841f221e0fa484d8b1321f2343c53989bb13aa470c89a8add2336093c64b80111be6316434e912312b6353c0478f6919b12bc65ca8b72990f093c13c8c9b190e466a823cd671b1d43e65ae8bb9172a426c27b9101194e363c89a8413232238da5c3cb9521362e1c68f90f9170e18445ae8a57172a335c6858bb91472443c1f4909b09ee174c58984e1230232fc6c786e1199634845e38c771bd6459c1498f0912ad43e668785d31626138465f86e11996348418090a71ad92e1e5ca8b729b5b138465f4e718b5a39c28c1cf7f042e460a865c9431f1945c66a1918b1a3e2c4c2e984e1197e332c18086e1172a45c48658d2116e5432e8658a57172a426c27b8d6d18ee429c6878aa11b5a2e1c5b88b72970f29bc5ca909b09ee363c5c38f40a2e32b1c6a1918b1a3e2c4c2e984e1197e332c1808a6f14ae2e5488783e919da426c27b8f7f1a6a45c468f8b130ba6138465f8d2d101a0e246b98b95213613dc5eb8be117c62f6c7278d8f1746136432e8341224945c68b88ac7172a3e6c08e8a57221e0fa46768f7f1a6a32a466b8d0b177228e468f8b130ba6138465f86e114de426c87c8c63208e453c68a90e71a1d411e5638b95221e0fa46768f7f14ae34d46548cd71a163e6c5378de90fda3dc418e8f791772047451c90f918c6131c0aa8d9d1a3e2c4c2e984e1197e1b845f38bc1213613dc8238d8f21ce343c8ea8c5915e23e746a751719ada31dc584904f1f7244dc8b88d0f053a118474091c1170d4366563910f07d233b467885a317c22f6c86c8db09a432d7c3088d20a14f056c5ac829d1be92c265ca90832135411e6668b951f36443c1f48cff208e2f645f78bed1bd633544a18b5b1f19462e6a18a5723162c2427b8b952136363c5f1914f14de429c6a18a57231613dc5ca909b1612363c8a78f13147e28ac5149009023a2bcc0aa84c70fda3c847b88bb905fe15f47028b9304163c22853cf9b170e3ee2789cd4314ae462c5848f13172a426c8a790a709ee2e5484d8b091b1e2f8c8a7918b1a862c4c6008a6f17ce295c5158a2920123adc64b8fb902aa0c7426387ed1e423dc451c8bb91e12417c51c8bb91e123de45e08c2b15623e6c5af8ea514c229a48238bed1f3e3d840618d46a0bf035c63b4f13958e13dc5ca909b1b1e453c515910f07d233b467885a31452402460b8c231fe605543f68f211eca3dc47898cbb1746335c69a8ccf19d645cc6d84ff389ee2e5484d8d8f17c6453c5378fb8970f13dc5ca909b1b1e31dc5f58be3229e2f9c5c350479e1e39044c78fd89d6f2c4c6598ccd17c629bc5f38b9519fe426c27b8a8519aa0d646878eb7150a2f8c5f3811d15e6360418e84c70fda2e1c5338f791ef63dc45e98bef1e0e47548238f609d6f3e6c63b8beb22ce2a845c38eb702563ed26d6ca6f17ce04ac0cf8eb71c1d2e1e5e08a2b145240240aa84c70fda3c847b88bb91e262e1a584cccd2316350c58985d314de2f9c5ca8cff213630948498cb3071233746b38d0f1a2a2c246d68ff31f36047482f8cd52302313c5ca909b1a2a350c5378a57145628a48048fb702aa131c7908a3917723c1a853cac714de295c88783e919da3dfc7c08d35209e32a489b8cd7042e342c7278bb922b9417e5ca8d431ace343c5f38a6f0ba62c4c8c59093184a32cc1c48c97213634546d68ff31f36) (ReplayFast.packedGroup 6 0x2ff41608f59234a30f45b94e0b98ee382c6f58a2d158e2d6458c8b952136420c88783e919da33c42d184f7050a1d6c6658ce92156347c4398bef18e5347e6c78dc7238237b2516c6e50c222dca878cd0f21e2353c5168aa11a3e275470786791b1e40bc3708b7116e528b65ca909b15be13dc63b84071a3e2d7c2778b95145a2dca663c6af16e547465ca881f16e528b63088c39145a1b928cec8731c5d382e56f8bfd058230ec7ac91a49927357c88783e919da3dfc56f8e9514aa320c6498a551c1646745ca909b210628ac5149009230a47448604e0b962628cc52a919d15be30a488783e9172a426c27b8db11c1641e462c86a112e2343c6a78b59198e363c62f85d716e6300c40f8ef32201317e88783e912e2353c0988267172a31640bb8c5f172a426c84190891e7604d4440847b0d523b2c5dd8c4318ce390c8c54c5f9bba274462f81772395317e2298c5f16e5382e5198a55233a2e5484d908314de2b7c6148a2b1452402478684c70ba6347c8a88fb7192e24148c58e0a992744d458b84c922ae40640088d170dae324c88783e919da3dfc26485ad0f6a2e5484d908314de3a545158a2920122f848608155063a1fb479d8f1b1e3a3c847bc8f711ad622045f98ac703c633a450d910f07d233b47bf84c9162e2e5484d8b59161e47646338cc11a812fce68790f11a9e04c45f98e95221e0fa45148f1b1ad63c748788d4f172a426c8048c67198235046b2883b154239dc7078c650fae13ec7698eca97e737dc3088b729da720fc6ee51018ad641626afcac714aa46745ca909b210629bc88783e919da3dfc5738a2b145240246758d5f172a426c8419089063a3de45ca909b210613dc8088d932202343c3178ed2a2030c747bc8b952136420c27b8bbb1b1e364c8808d0e9abf3f1478684c72182406451988131c2945765db915c9c0f28cc09a88131c0d40465ca909b09ee26ec1e48d0f1da7363c880cb592201364e27991d49f8340247e0903f1ac92eee3f68f7102aa40245f18b931cc22fac17f8d64a033320c6d8830322693c562638f0302aa3c543ef9018a33b2e5484d9083145628a480486ff233a3cec8444b8795ce2c4c2e9910f07d233b47bf8b87177633ac8ac91351b264544696880d184623945198ca919ae35ec74a88131b3e34c434a8da505be44344fb847b059637747698d4ea2c337ac6cf916113bd3b4e4df898304ce412a886cb952136402427b910d1a1e2d648808d8f13da24247694d93958e456489a8a331952335c6bd910f07d240247278d931df92e1e74a910f07d233b47bf8b87177633ac5ca8ae71952335c6bd8afd0606393c4ad901112b60dfc6af837f172a426c27b8f791766299c5f98ac7172a2dac7cd8b811a1e26ec2798dba97e731dc5f98ac714ce2e5484d900915621f7c6b68d6f16de11ac49c8b81197244346874d5f8bba24bc3058e371b4e2f4441f8c5b1abd40466f590111ef2358403c8b729ac333345fe8ae7172a2c5c3da83031c9e32a466b8d7b049e174c4ad8adf201235845ca909b09ee2f5c5f28c9d1b1e1b8461b8eef1912453472c4d619d2610c46b08ccd0f6a2c5c56f8b9519fe40243708c971f0a004466a8c9b1be6343c62c8a73137636626b0d19b1f56319c6058c171e522e8c64d8df30f6614546878c591ac229cc6cc5011972a426c88784f70bba38dc6808da717ae2f945d1883f193a363c6ee8d2d21260ba461b88eb2021366654f8d98a29b397c4758d1aa0231b7c72e4bbba21e0fa46768f7f15be2eec58b87b50b5a13246f9801103c6325c8084bbb95ce32a466b8d7b22b244d45198bbb22b244d46548cd715ce443c1f48ced1efe4534727817722e218446bd8adf1d2a30a451486951b4a3c6c16f8d6b21fe174c5898d1f1846454469486e1192e274445a8b99231637746f58c63237545c65ca8b72a3172e5462c86a11cf2343a8a6cac722b244d45198ca919ae35ec88783e9188a364c8a64b87976e0c0c7274d43958e443c1f48ced19e2350c5c38ac71a86107c5ca910f07d233b484d84f714de174c589918b1a3e138465f86e1071234b4665880d22e23f6c5638d1f1626174c2708cbf192e0044665830107123cbc7968cdd1ae61b8420f8b9506820f3460b91491cc63cc46c1913f180e1f245b990d9158e2e545b9834114de107c88783e919da426c27b8c6b1a2a19e46c7812316e235b47d78f7f16b616e48278f8d160e44dc43c9156a1b3343c5aa8f8d10f237b48ec91c11f8d3f6e7ed84d918463cc45b9908321b22b1c88783e919da18448c150d9a1b22b1c1808b9521362d547c58c11187239546b687a923b1436668786791b1e2dc48c14fdb999a45c46a1918b1a3e2c4c2e984e1197e34b436f83890dc230045378a5714562b145ca8cff213628a480484f71fb643647938ac71a86462c68f8b130ba6138465f8c970022332c180838919ba29bc20f8b95221e0fa4676909b16122b1c86c8ac51a3e2c4c2e984e1197e0e247ed8d1d0dc2300488783e919da2e5484d84f7166230ac5ab8b7318723e3469089431efe36747d28deb1a6a3bd47278c251b1e453c7f98bef05aa1fb47b88c729613350402f8b09214e0a747bf85b9209e2c1c89b846122ad3c9e6878d150cf2363c6128f27166204741f18cfb185630cc0aa831d1dea3c847bc8bbf1f4628e42bb8e391cba)) (q (ReplayFast.packedGroup 6 0x3c628dccac723713bf65638efc967b2b1c59e4ffd958e3ff2801cac7200535665638d58a0ff2b1c83f51a3958e468a6c6cac71b1945965639164a26f2b1c89b5005958e40126e6cac71b9933c65638cf09d572b1c7554d8b958e362a77bcac71ded3d765638f5c9ea72b1c7a94f1b99aa33326ebcac71bad413e563904e9a6b2b1c69a4cfb958e2e426e4cd5f221e0fa432e814b1b912de65638ccd18662e547cd83e31abe2a8c88783e919da33fc6388ce716f62de4707862912ae023c2d98f011e8e33ec5c890031d2a335c8498f1b199a357c51d90931866443c1f48b9519fe46cc6f5814b1cb233541cd8bc317a63d2278dcf1b189e0e6c28c903319aa33ac5fd91be9e37357c78d85d1188a2a8c6af8a3b199e3d0c7a485b52036361489d912b203139665fd8a5b00f2225472c4b8796be3f4a7cccca91f03335c6854f7b8f6a3dfc67585ad1b6d357e6238d5f183a3dea794c2c11e513dee5638f7b001634b47c08b951f322e1c5738d5f162a28ac88783e919da33c42d18d4d19be3e2484d84f71966404c70d8c672126363c6d28a5714562e5484d8a29201213dc5db809517ca38dc218890b0e963c8479e8a391e12035c63b8d651eaa323a6d2ce4f173e415469a8a3914e233ac31788131c2a1a5437f805d1b4a3cf47b4910d1c5a475654e8b929ef72b1c5ca8f991abe2e1c0c78ae7162a443c1f48ced19e2168c6a68cdf1f12426c27b813f1f6231c48988ce71a1e363c33c8f7b14e628cc35091d50b663d0c70a4f7ba26a3bec81b8a3917ca02545db86791c6e242c2ee8f3f1e7a3dec5d98d931b8239845f68fc29f032b1c5ca8f991abe2e1c0c78a57162a443c1f48ced213613dc7bf8d351952393c66b8d0b1ff228e45388f811a5a002c7d88c712262339c6878d8f0d4219e48838e149f03443c1f48ced176e357c58a8b95213613dc659901321263e046c7895b232243727cccd5f0ada2e1a7aacd5f172a426c27b890909fa363c6878c331b8e3d525c3cac7221e0fa46768b871a6a3dfc6af8b15172a426c27b8c1d0ba63e646968c55193a45447d5901318ce424c6758d8f158e357c626910f07d233b467885a31a9a337c804862f1c0e2edc77e8be51906425c7e28a551d2610c4485874b1eca3cf478287af1f8227b44848d649f832f946e08e6117d63f02703cac70c5e28ac88783e919da33c42d18d4d19be3e246d890551f8a29c44098e070d2a1bfc02e8da51e7a3da48868b93153a38b27cccac7221e0fa46768b871a6a357c5628ac3172a33c42d18d4d19be3e2484d84f71d3e295406886551f322b1c5ca800b15862b1474f910f07d233b45c38d351efe357c60e909b20222c547a88b2718022b7c3708c951dda34b460e8aeb15f22bf48af91ad22f218445448ef6a02333ac8088afd166a256c5db8d5f172a426c27b8c712262339c6878d8f1b262f946a1808e966b41b46b68b5f166a3f227ccd0011df644d45198f9918e244c46738d0f1b1e1a8433c910720f13e665198b950016443c1f48ced1efe2b7c6af8c1d18023a5458a8b27213641b47d88afd15f235b427c8b5f1f323f248098c3b22c233aa883d10723a92e1e6af8b15172a426c27b8ca919ae30746bd8a4d170e34b40058cb1230a1bfc02e8f3f1eca34045d182631f6231c48988ce71a1e363c350867923a932c66cd8d5e970f2b1c5ca8ca919ae357c6bd8a4d20562e1c2e98c1d162a426c27b8cb118aa358c8b49093176e46146c7805d17ca104c6a14d63958e357c6548cd7205603445c385d322b22c54626910f07d233b48048cb1202645a477e8f809a873d947494d5f958e2e5484d8d5f172229bc6a19083209d350e5638d5f2346350c89a8d63176e0c0c8b44d63958e357c8d19135158e357c6a18ae7060645a41278b95221e0fa46768d630f6a2c5c8ae909b09ee376404a810d1b1e40a464b80111be636746f58ac7172a350c5738d5f1a6a32a466b8d7b17220c0c8b48ddf0fda3d945f08c011852426c27b8c5d17fa3c745638b951a862b9c6af8d351952335c6bd8b91060645a46ef84c702aa2f84127910f07d233b46b187b5162e2f9c5e0909b09ee312460b8fd9193a3c3c6968c9717b21b7c0088df318b22ae404a8d8f2126324a55ccac71abe2e445ca909b2106350c5738d351952335c6bd8ddf1e8e02a42638f0502aa29547e08ab90d693c765d185151c6a02546c78c25205230dc7e886e09b3b34942648d9c9bb32b1c6af8b91172a426c8418d4315ce34d46548cd71af60c0c8b48ddf1e8e02a43f68f6517c2093c88783e919da358c3da8b171c6a145452e8ba313ee305c62c8dd919393f467e88ef4992731844f58e5d05d237728aecac7172a350c6af8b9114de468c84d9083209e44d4181915d22d1357e5638d43221e0fa46768cf1170e36445638a6f221e0fa46768f7f1d2a2b9c5ca909b145213dc8418d5f19263f148448155063a3c6c78e8f791ad643c45638b952136420c88783e919da2b9c6498fc521121fb47b88ccf1abe3dfc56f8e9509ee056c5ac8e0b199a2d640ad8adf18522e5488783e919fe426c27b840712a635b463b8deb177a3c5462781df19aa207c73c8f8f1816451a705ce0b221e0fa46768f7f16b22b7c74a8b9519fe426c5588d6d053a3d646668b5902b62c645de8f15189e077c3728cd50eb6207c8cb4f599bd6) (ReplayFast.packedGroup 6 0x31dc7a189f71b0228a451590091abe26547868a730ba2195c7888aa3221218a477f8bcd179619d46d787c52235360654b8d809e8729cc6af85d1145228ac8048f0b132a3c3455186571e2244242d98f431dfe41dc52b9083221e0fa46768cf10b46353466f8f89203231f489a8efb0caa3ff280cd10f07d233b46789019221e0fa46768cf10b46353466f8f8901a20a345cf5019a006364466b9017199e406277fca3b1abd3c2e6af85d1154640247858f11221216cc5158a291dfe3c3451e8bb91b693bfe6af85d1154640247858f1122123de416f861b00553c2e7858d5f0ba22a8c53989d51c463de416f8eff14523c04165802a9e03344c68c8f009e1729cc6af8aa31e1640242e889d51c463cfc5e98a2b14523c3451e8ec2a18734d46544f019e0228ec12a50fb9c722df472e5083972a426c6af8a6f210643ec18e90c319fa407c5158d5f145240247848f4701521fb47b68f6519fa294c6378b952136420c80f8f011dfe29bc67f8d5f145240244408d41110202a467e8a532382371c5ca909b21062cc481f861b16ae31840158c590afa3ba46368d970dbe331458c8dec9a8335047888aa7172e3b7c5e88bd317b22fc478d8d0708f60b2c52e8d131fd628a480f8eff1a262d545298d5f18b2109425588fb1c6a41048e08dc7221e0fa46768cf10b46353466f8f890ad6147c6f68e81164a2e143b791351b2e438c5d44feb8d6a3fac28c90731cd93fae68c8fea9a0f33f452991c11b8e2e5484d9083203e3bfc6af8a2900560ef462c84250a9e318468990410ad6147c6838e809e133c3451e8bb91e11430e7bc8d0f13aa411287dcb952136420c80f8a2b1452402484490fb1e1941065aa8cfd14a6371c80f8f01221e0fa46af8f8d189e410451d8726a0832dc403c904099fb294c8e08dc7172a426c841901f189a28ac6af8a29201213dc6318657100a265463b8f111e1a2d5c6198cfd21ce047430d8a572112430c24e856b0a3e05546308e391b2e309c6368e0518d239fc592882a94a72e5484d9083203e28ac6af8a29201213dc6c78a531e8e2c347868881202a195c788861b1d0540565ca909b210613dc6c78a5311023d1c80f90150c363a0e2be82ff1dd140565ca909b1abe40247cd90151e212c3680f8d5f147a26545dc8f089d033a045868e8294a713dc5ca909b1b1e2f8c5378fb8a03f2e5480f8a2b098e29bc84d8d5f1452402484190891f723edc5298bd1023a403a80fcb952136420c263901e9e973b7c7f08f4aa03f29bc5ca909b1abe13dc7dc8fb7203e04747cd8c76a1f7357c804899521f52ece610906ca3ab357c28c84f7172a426c8a78f9b18ee2fac6af8aa7079227b431784250cae3c2c19e870323aa3842673c359163e37b28a7c3c91abe2e548a7862f19cd453e6878aa31642023c7b8862f1ec1339e6738b3097db36447274bbb99960c045dd4b2194e62c82673cce71abe146451d83c9118a1c0c5f6914f179e2eca673c3c91f360bfc4848b92977709e458f84551cfd2fb65528beca29f0f245ca8cff1e363e6c8a78b571abe443c1f48ced19e22c7c1ac8bbb236633ec6c88e9519ce2af44628f752352393c6118cb319960c046f68e7f18b217dc7eb4bbb9abe14647cd82ff18e22e4c46284251eea38a28a7cc6f172a426c579914f17752af66af851914763e6c55e8bd31e0d339e7cd82ff0e062e4c4848f9aa367307458f8b5706b232cc6968ccb00160c047d88ac18f3e39fa7ebca931a9d2af67308abd1c612fb65f681bf1fad2de65f6839b1fad36066af8aa3172a3e6c1f184f7213636046c785db1c1e18a4514900916f2357c2e88b951f3613dc84d8d811b1e176c55183e31c1e023c7b88f7905be255c51e899515823c225bcca2b1e4225b430d82ff1c092b066dc8ac1005536067cd8d5f154636041f1910f07d233b46788c3316f230948d98c7119ce383c67d90031b2218a40478f3f1d2a335c72785d11ed22edc51d90e519d6451459b9092a3673e6c6af8aa31b0230945bc91b3172a3e6c6af8c2516f230cc67f8cc7199a313c66a83e31abe2a8c8048c61228a3a542e8911f1a6a393c5188e3699ab38e436f839b1e362d6c7c84ccd998e30cc6af8aa31f3630946668e39228a3a542e891091a6a255c7278a3b176e3c1a849d0931a1625b430d8ccd1c0a31b472e4b4b9abe1ad44fb89950c36342a872c51912b638a28d9cc33212646cc71c8e3b0f4a31848728f9b1abe2a8c88783e919da33ac39f85191b76023c7b48e28a1cb33ec58d8cb30dc234b47758eef1912002c1b88d1b1f622c0c59e8afd15f239cc5c390e51cbe2d2c61751b38dbe34b4849902e999b1b7c6968cc7205d45166af8aa3221e0fa463085770d1237ac6ee84fd0ba2442425c81011ef24512663cb95198d2de68498b79199a309c6198f9b1abe2a8c6c0910f07d233b48d98c271866197471c86df1a5a40ba8d9d1b31abe2a8c7cd910f07d233b465490031a6a3a54675873f1b763de416f8cd518c2013c0a58ddd1bd613f40808daaa367335c6678c831b3633ec675873f1b76023c2d98f69236644d48908d2d0dbe38e46308dc8a3673d0c7154d9b988a15b46cd4dc9a21e0fa46768e2919d533566138c331c72001c6ab86df1a5a2c547d883ab18a9360608e8d80999b33346278c271866357c5ca8cff073633545ad8dc92126))) (q (q (ReplayFast.packedGroup 6 0x1afc84d4a4d949a3fe251bca3711f6385272fc0791cbd3d0e03c8f8ca2a7454c1818d2d1dd535de613814b1c713dde39587a31ae93b6e26a8e5a9e97461489a4e2f880e2e1a76ec5771c71464e51990d49c072c547014c8584c63212887d10f011a09448c9510f9d4a463c7c786271f91377e78889b31bbd361e6b48d271b0e351c63d4be996aa2dca55bcf11136629bc5f08ebf156e3ee2553cbb701ae28e475f51279836048c71d4b299fee19740a58b2895ab0bfc1c5866d00662f7c6e28bc91c812b5e56b8ad51de534e688e91271a712d2e60e917d07563ec2775cac3158a3a7a6b6cbe3003a31ca88ecb3b19a53b8e5fe8bfb173d357e27984fd196d2aa66698b3b1a7229146d48b9d155235c2669ccd316e5371e3578cd316e546c678889b3236139267888d91200639246e651c195ce35ec519870521a9420e2058dec9e232e547888d0f210647046e38d5f1dc644746b68b571bda309465986e11a5a3bac87386df16e616c45a5918100ea1cc45944ee3972a3c4458c8d0e9adb2e5484d8d6d223a2e547888d0f210647046e38b7316aa0a7473f511da10630941808ccb172a3c4468790831b8e32ca5a5cb951e22343c84191c11b8e38e461a8b72a1072e54841909b09ee363c5a58c7717d644743818ee3223a1d2c3818bc109ee2e5484d8d8f169631dc5f58d5f154e2fa4515910f17ca2edc32b89ed012a3b747178f4b17aa187c71a4ee39a6a33ec7718be513da0254639510f9d2a44744ef8d5f147613dc5ca909b1b1e2d2c63b8beb154e3c446879083221e0fa46768cf10b46353466f8f8919fe195c4f68edb1dba3ddc6bb8d2b1bd63d0c62c91d519d647440ad846100ca103c6a78c4f073644ac78d913516aa30f47fe8efb2262307c6e54f43972a426c27b8d8f169635b47888d0f2106443c1f48ced1e86333c66b9003163e3c0c5f69131196634b4665800b06023ec45c48e809e8736c464184f7172a426c6c78b4b223a277c6b68f111a1e420c88783e919da3d0c60f8b9519fe3e6c78d8b551afd3d0e8018f4319ae44d410b830320553e6e5ca8a8716e52fb688783e919da33c46118c1d17d93c0e5ca90f6a23b357c27b8b952136363c5a5911d18ed2f1e03c8bc6a23b2a9c88e4b4ba21e0fa46768b4b1e06277c8418f9b229e2e547888d0f226246ca8a7cffd1e8644d27cdcb951f36453c88783e919da3e1c7858ceb1e22343c2308d5f14763a54781848f18ce28ac514900923a637ac5de890910e612e4695903f08d601c46da8f2096972e545b94bbb96ae2eea781cf8718ce2e547cd914f1e22343c5ab910f07d233b46af8f0316963c2c74a8ceb1a562c7c6598deb0dc230ec8658b72969730745ca8f9b12123c0c7c38c67229e3c446879083221e0fa46768d5f20063ff467d8cd71d2a33ac6958ccf184637ac6d88095169644d423091d29697420c88783e919da400c66b8d5f11f63d0c8cc8b4aa3a7138458f8b5716d6474c2708b1f191a46e4569907ea3a7174c65f86e10712332c180907f1bda2dec56391d29f0f2e547cd914f1e22343c5ab9083221e0fa46768cf119fe357c7c38aa51e362de48018d9119f6335c74a8ceb23a23de46818ac09ef3443c1f48ced21062de46788d911f36453c38189df1ef2393c61190fc9eb730e46018c2b15fa3f2457d8f5a96f32e5467f8d5f1f0e2a9478d8f111a1e44c48d94f87972a33fc6af8f8716f23c6c6c08f031f36453c88783e919da34ac5e68c1f179634d474a8deb1b4233aa5e6cf871e06357c5ca8cff1a562de478d8c391e22343c6c0913116ae3e6c88783e9179a3bfc6e589431bd63a5469a8ca91ee232a47278cd71b353bfe7cd8d811f0e453c88783e919da33ac69a8ca91dfd368661c8c03172a3c44687913116462d5c61591d11b42250c7c88f8d1f1e37e47e4856b011237b473f84610d4e3e847524bcb9952393c7b8ccd71ee1372e5918f911f1a002c2b58dca979b2e547888d0f229e443c1f48ced23a233ac69a8ca91dff335c6678f711b3636c26c0cf87172a3e6c8a78f111a1e2d5c841910f07d233b46788cff1abe400c6c88cfb19ae3a5467591d11a062de478d8ac19e063e6c88783e91abe34ac6f58c3b1ee2393c0bb88b5128637e419f80dd1c962b4474c4f71921228ac6af8a2920123dc2681cf9b221e0fa467690832006335c6788d911456357c51490091846393c4848f719ef202547b887af1a062d2c7868805207d3e1e7cd9083221e0fa46768cf10e063de47c38c1d1b22308c7274f879f361c0c7bc89df229e43f65ca8f111a1e420c88783e919da33c47858ceb21fa44c48018d911ffa335c7278f43226a085c181902aa1fb2e547888d0f23a22d5c841910f07d233b467885a31a9a337c7c490fd1ffa3e1c77d50fd972a3c4468791d11e163a545ab910f07d2357c56090fc9e87357c51d8a7111f63852560c46100ca44d48708d4e9f0f2c8c7c38d2d1996002c1808ac11f613b8e6548e4f19ae366a7bcc909191d3c2e5ca8f111a1e420c67d913123662dca87ecb951e22343c58f90fc9e233c447cd84fd1e223e6c1f18f0b12ae29cc8228d5e9e233c2c4ab8a731abe2e5484d84f718ee17444ea8c749e17402478584fd07663c42785ca731abe17447859009172a195c7888a291456265478683e31546442430d8f7912da3b8c16f84f72136) (ReplayFast.packedGroup 6 0x3c1c8d0907523a644741f48ced16c62d845b28b3b1a6a33ac32e8177076e397436f80070a3e3d5c6828ce519122b4488e83e91e0e34d474a8bf917f640ac6f58a571e652b4672a8ad109b2391c725902b02b62bf47918c2ca193432463391a120ea44741f48ced1802308c58f88e51f4e399c7c391d3223a0fa46768e6719d63c1c47291a120ea2c7c61190c918ce3e9c6968d9b19960c041858c6f16de2dac73e910a9f0f3dfc5b78b6b1f0e30a45fc91a69f0f3c1c5b58b6f166644ec5dc908e9ccf3c1c47291a120ea2c7c61190c918ce3e9c6cd83891ae631bc5b58b6f166626cc69a8e6719f644f483350c99e0e366c86488e5234241d458f8c2318023e1c63091d3223a0fa46768b6716c23a546758aed0dc234b44068abf17f6395477a8aff1d3d2afe88e83e910e637aa864d0c918de2dac5b78b33136633ec89e8a6f1f7143265f18bdf21913e1e5b58b6f16660e2c7c38b93157e433c7308bdf21933c1c8e9911d07d233b48648f07234241d488e83e919da33c458f8ca31746366c6c850c999d6366c67d4e679746066473350cf98de2dac5b78b3307162f8c89e8e60a3433c1c6678c83234240ac86783032269433e5b58b6f2192433a8d0cb6b16de43247838ccf1906085c8679134a1932dbc5b590c916d62dbc33c909514e6309c54a8c671e0e333c6418b6316c246845b58b6f1666212c82251a1a34244d48278e5d0dbe34b4817504fa3a644741f48ced16d62dbc599865d029634946758deb1a6a413c51a8655202d46867838303042e40aa783d1d3223a0fa46768cd7195234d46758e9519e2168c5b78b6b16c2300461189c31e0e32ec8d08d37212a3eac8018b270ada36d483a85431f4e1b847e88ae117f22fec57b8deb15ae2d647bf8f8717be2dac5b78b330716427463b8c7b131e46726dacb6b16de2ccc6da8c2f154231dc63d867915a930be6da8b6b16de2ccc42590229f572dac5b78b33136644f483351a1a23a0fa46768b6b16de2ccc4d98b1b163e400c83a916d20cd3c1e8e9911d07d233b46548d3519d62c4c651cc23033234ec6518e669a6f270c6118b6316c2197443d8e5d1a6e3e9a8e9c5d311ca474c7838b2723422c4c6118c01223a0fa46768b6716c23eac2b686e1192e3bd45708bf91d422cf456b8f7f16b230bc83a51d396d62dbc59989b323a6419c7909089196a308c1368d331ccd32d688e83e919da33c42d18ba3197634d466b8e951e6637aa699c27d1a5a4552799cb6b16de2ccc6858a391aa53c1e8d08f21223a0fa46768cfb20063ff474a8f7f19ae37ac8aa88e5192e004461790751e0e3ccc89a4f07977a0dfc5b58b6f166628d46858a331e0e277c6cf4e6796ce2d8c33d8e66985f2dac5b789bb2329474e5b78b6b23a6432483a516d96de2dac40e916ca3a731c45b78b6b16c62d8461191551a5a1b7c7c3909503ea38ea790cb6f16d63c8484a83c91f0e2dac5b78f21212a18bc8e94db596de2dac2ed86ab229d474e5b58b6f1e4242545fd91a1223a0fa46768b3307162e4c55f8e6123a63a547bf8db5234244741f48ced16d62dbc790909516660e2c5c98abf1cc2474c7bf919520ea2d646178c53198a34cc5b58b6f1e42425455f8cb5166536d644a80cb1db6060c6ee4d3398b2416485b4edb96c22d9476d8d32957f2dbc5b58abe985f2dac5b78f21212a2ccc1c5911d18ce30bc44a8d2d22a930be6178c6103063e1c5c980cb1bba3a548e98abf1cc130be5fd8c5316c22d9459d8d331cb6135461782051996455255fcbeb20b631da8e9cd351952335c5f18d9b19f53e1e5b78b6b1f0d435e88e83e919da33c42d18b6716c632ec65e90d69e432d84613814b16c6314c5fd8f211b862dac5b78e5d18ce02848ca90749e432d845b28b3b0dbe147c7ab8c891a66396c26a8c2ea3432dac5b791a11e4242528d0cb6b16de2ccc1c590df0c5e31dc63d83c923413c8679088e5184610945b58b6f1666212c88e8b6316ca474c63381f520ea2a8c8648abf1c4229e46da8dcf06a230ec74a8ddd1a6226fc40688f51a5a33d47d58ad31c9930ee8d18cfb226a15b48a94dcfa3a6319c5b58b6f03ea41d48648b331096109465b851901da2a6c7084db598c236d28e9cf2111ca308c8e9842516d62dbc5998935223a0fa45b18b611f4e34b436f8e5d1c763184027814b18e2373c6f58e951a6a32a466b8b2f1a1611ec4fb4db58a3210945b58b6f166603b47144f21884a2dac5b78b33109629ac58f9075154643244dd8e20a3a72dac5b7901d166540264848c7a957f2dac5b78b3310962a8c53b8cd11c422afc8b6c1f3229d44f65b58b6f212a44f48b64e7b8bee39ea785cbc11e221c1489d8ccf14f628e4641913514e23b343e28e6a9f0f24244f6914f98f631da6bfc3e919da400a74fcac5158630a474f4bed97da103a7cdcf11136635c45c68af318f52fb62bf87269e0733c42d1509b96d22dbc63f4a45948a426a8b6d16d213546568ca909aa19f433c84d5095a12a426a851d0a32135421e843909aa193432484d4d4b9a96426a63bcc7721353fc67f8909a9b1f363c84d4aef95de426a5d3cba72135446688c8cfaa2632be4753512b8b7a2c547d84c15982a380a8cecbef233929d65f18a751f7140fe30d903f100a27da8e8cadf1de53d2e7888705199e35ec6418f4aa3ab300458d8ea4a137)) (q (ReplayFast.packedGroup 6 0x168c6a68cdf1eae409c5da8a471af6335c5b58b6f166608d40868b611c6d44de8618f391e0e44741f48b6b16de2ccc09f913714723a546a98dea9e73430c7838f391e0e3bd474a8b67177e3c1c7ab911d07d233b467885a31a9a337c7c48b6b16de2ccc11a8edb218629547ab911d07d233b467885a31a9a337c5b18b67177e44741f48ced2162307488e83e919da2dbc5b58c6112b633ac264867f0582025484a887b193214ec69450b1a1622dac5b78b33046a38da5b1c13f204d3b6e89a8efb16c23b6c783911d07d233b467885a31a9a337c8618a5518fa3d5c7c491351df62d8c87a90130712325c67a8f81160a31844f58ddd15862b143e48ea115fe394276dcceb12b638da77accd714993ce68b2813f226d2d8688e83e919da42c65ee90b121ea33aa5b3cc1d164e30048618a551eae44741f48ced19e2168c6a68cdf16d62dbc599823516ce2d8479c8ef5094a10e476d8c6121ae3e0409f9027176a2f7471b4f81a1863c1c7ab911d07d233b467885a31a9a337c7c48b6b16de2ccc11a913517723bec5ee8e36a1873c1c7ab911d07d233b45b58b6f166608d48618f81234e430c88e83e919da335c80190871f55469e6678d0b2276320c6d88c29176e44d46ef8cfb19d630044ad8e9317ae327457c91a6a10f2dac5b78b331366421c8604faba23a0fa46768cd72186400c7838f5719e2168c6a68cdf1f123bec8008b9f226a2be47d5911d07d233b467885a3180230a466b8b6b16de2ccc4d98b6716c234b47538c2916ce2d845eb8c0122613a9e7538c25182e44f465d81fd1f753eae64e9029182e3eac65d4f81a1863c1c7ab911d07d233b467885a31a9a337c7c48b6b16de2ccc7c08efb1c9e40045cf91351a6a364461490351eae3e047278d351d2a44741f48ced19e2168c6a68cdf1f122e7c7838efb226a2b6c58b90c31b2240045b58b6f16662d8426491570022325c89c916d203a37ac77189531e5140d681a888114de3b8c83a8bd7227230048d3507596d62dbc59989b31f6545b6629911d07d233b45b58b6f166626cc4408a6f1f6a31c489e916d20ea0edc7bd4f81a18644741f48ced19e22dac5b78a451f0236446ef8a2914563c343858bb7144e377c5f08b6b16de2ccc11a8a4323113e068618f811e0e44741f48ced16d62dbc599823516c22d948ac8ca9226a335c58b8d0b22762edc51b8f0722b244d456d8b1716d62dbc59982350992455c0088c9717fa3c1c8ac9135162e34ea5fed177174528de7bf9035147628dc5fe8eb3189e396c44a8d2d1a7634045d14a4396d62dbc59989b31c193e0669a8cfb1952377c7c050c3a186290c8e9911d07d233b47bf8b3b1e0e33c42d18d4d19be30748798b3b1e16335a879cfe70ba644d43da90f296773c1c7ab911d07d233b467885a31a9a337c7c48b3b223a0fa46768bb7218646546754b3b9df62e7c0689134a32b2dac5b78b33046a465466b90b112b63a4a8cacf07199e44ec64180d1226942c688e83e919da33c42d18b6b16de2f945ee9095197642c483a89bb2329430e7838d35234632a489a8cd701a244ea8e9cf57223a0fa46768cf10b46353466f8b6b16de2ccc8e990c323a63c1c7ab911d07d233b467885a31a9a337c7c48b3b16d62dbc5998a571e0e44741f48ced215e33ac59e91a301a244d259dcefb173e034489a50c3a002342c8578cd719d6430a8e9cf07223a0fa46768cf10b46353466f8b6b16de29148e98a431e16335a8e9cfe7145228ac5618ac5226a04fc0688a5894873c1c667913b1906034489a4a3796d62dbc599823518c215dc7498be521293c2e7838f57223a0fa46768cf10b46353466f8f8916d62dbc599823521ea45dc77d8b9f01a244d28bbcbb722ed43d660e911d07d233b467885a31976435c136827d22fb34b48be4f07a23a0fa46768cf10b46353466f8f571e0e43d48008a3316d62dbc599870521a943d687a8a3316d62dbc5998bb91d6543d65198b6b16de2ccc38290d51eae3c1c88e83e919da33c42d18d4d19be28c45198bc116d62dbc59990011ecf29ec53887051c2a39ac75f87c51ece3b32783cc4116d62dbc59987051e0e43d46858a55176a28e475f8baf14e238547b38f0aa1eb29c45198cd7195234d474a911d07d233b45b58b6f166626cc3828b6716c238547358c590f9e24146008b131a9e43d48018b27183a28dc7bf88130d4233ac83a8b590a8641641808ccb14863ce251bcb6b16de2ccc5388705146d3c1e5b58b6f16661c148c24e659cca0e228a1cbbd1466450a7abc8e51eae3c1c6678c8323a644741f48b6b16de2ccc59d8b7321922efc5fc8bfb205644ec69291351b3628d45638a6b22b232a466b8ae722762ee451c8a57155641ac1f48ced16c22e545378a71226a093c249908f1aa63afc7fc85d318c62e4474a8ceb1efe37ac58090f30582302251aca3523424462692cf0721922fe410b902aa34328e45b58b6f166626cc8438ebf1f6e035c08e914ea1932dac5b790c9212a3c1c8e9911d07d2468432e814b1a4a37ac7998b6b16de3c1c6678c8316661c1452a8d0b0606464a799d02b14ae3cca8c9d193226946865b58b6f219242546138f07199e320c59987052342001c6728e5509b240ac6bd8303232644d28d0cb6b16de432484a8c27234241d45b18b611cba02846e14f5796d62dbc8649095184e) (ReplayFast.packedGroup 6 0x2cbe5978f10a133430c84c509da13a3c42695cffd1a553f3e7e78f10a08b29348224d119a223c428dcd0c32371430679c90c09ec32d947b050c7a186431a8eccac723b13e765268f9c95273d5c5495167949a459a52fcf391ce6297a715ce731c5543b686190eca33f467c7884d59a1863562850ca4d2141383679c8e0c9aa7354c788517396de45ca6c6d0c31b19434e73990d2a30b39cc8c2512f9ce644ba896ce951ce644b26bcd0c31af141368268f109fc739cc86950e19ce643828bfd17f1e21436e86d8f109bab39cc6ea4ffba1863fea881d1031e2142be8578f10a213293488450eba18643aa83dd08720f5435673990d49f2f3ce484450cda19a3c4283cce7320f1437e86f8f10a11f423c78850bda17a3c4285bd0b71a6942e673290b89b8b3ce48604c7fa18631fa7f4cb651fd13ace7598f109d7f3afc7884d239a463a526f5cdeb1d2937a679c8de89eff3dfc69a4de19bc234d2756d0c31d593abe8618eae96eb430c5ba4d75a18635d2755d0c31d55362e8618d8a9def430c77b4f5da1863d727a9d0c31ea53b867708f109d933b247884b33966637126a7cd4f1d293a366758d349ae3430c6b85023949a408a81ecb6f207937be7ab8dee9d272dbc7494ed99db23c425c6d0c31719367e7398d9e9d2339cc7484c7396ca31ca6dccb651b7131d65268c749b7729346dd4db3976a36ca6a3ca4d1a8d35be7fe8d6ea29f453c7464cf3a29e33ca5d6cf39175936f679c8fb895773ce47db4e6b9ce639aa730cb651cc13ed679c8fb49f673ce47d94b9b96662e6a5c9cb65172539065b28e409d9b39944fb4da796de369a71bcb6f1c6d38d65b78e349f3339940fc4f6b9cca1522719cffd1c6537c67fe8df09c632d947184e2d9eae38b2714cf571c51389e7ab8e269c4b421c7124e23949a388a710ca4d1c4138567398e1498b72ed42074cb7949a32da707ca4d1c1d37fe8438dfe9a273ce48d190c097db085c8a94e8996b6334a6f3cf3917c629bc7dc4e5fa1862d5477b4eb1a1860a747584ad38a9e2e2a6c4cbb7177236225abc4d911ca3a72831d0c316ae418a68bcc971a2e2b4a643c7b5190d2b4e2708ad29a37346c72f4bf59ffa2ed45de8a3b14522fd450b8aa50972379c3938e8917da24046898f6b18b5356e7fe8bd1179e356a5dfc6af16e144ce5b28bef09120f247185187a30e3c4274ace951a69468e8618ffb0f4e343a67dcc17193944ae861912b19fd34d679c8f111a6a2f0467d8be7234644cc5378e0d177e2cf408e812b1f322ee451c8b2f175a3b3475f8fb9157636f476a8f971fc62a447674bbf962e2f84727821722a52cf679c8fb299f733ec8d1813f01a22cf28d1d1a3226a29ec73991a3226a28cc69a8ca919ae43546854f9991023e625b3cf391f663edc5f183550a7e3fc28d0cce716e52b367888bb714662f047b34a7b9ce63c445dc8a391d662f0453d8ebf14e238545668e6a9deb430c5c68cfe9c233d5c28c8e109567292c5278fe6955b207c5568ab315522d6c5bb8da91dea430c84c8d391ae22aac6388b5506023e0c5ce909b16ee31ec7c582ff16c2375c8d0806520b13bd67c586111b992d865b2862f07922e4a8d0cf1116ca15f417f8cf11716153c3c98ee1120a468454c859d1726375c43989431a1135b65b28beb1ad92b4e65f8ad31bed459658f83590602332c2e98cbea2272dbc5db9112a26f3c44519899517723afa53acf3914e9397e61e8e5e9abb3c446ae8f7ea343421c5c588b91c4947465ac91d0a2832ef48a0518d9a223c42895caaf1ae136565268d94955f426c63d4f77a1862d647bb8e7e9d732abc75c4b6ba186002c5b5818f22563ab28adca7b22b5338e861845516b2338c73f50699ad2353466f906899c71cac3d18eac9bcb1eec6f24baf9e2245647278baf22692d961c58f10949b212c7884e65926a3c428a7c6071e213ff61588f10a10f1e047884bb588ce3c427abc0ed1e213ce64d98f10966719b47884b6f846a3c42739c7051e213aa62648ea899df2c0c7d84f4f9e9e33bc71d8f8d0f4a01e47394ea995ba455a6d6c5d31b592e565c78cff196e212c5ca4fdd9e221c148698baf20012d265a48b9895d32c6c60e8c0115d2430c58d8fdd2186307460086e11a5a002c5b5911d1ae93f7681689f1121a362a574c389205a27c448690c306fa2dac5748c291d562dcc7ae90eb1d5a380c6198af91fba3aa288ecc2915f244725b5c63120d94476696800b0dc230cc89582631fa13c1e5f280951c69430e8618a471e0e44741f48ced19e22dac5b78b33046a3ce47ab8bb5210e400c6c88ffd19ae44d46bd914f18c238dc5eb8bdd193a39945d1514f96d62dbc59990c31eae2ed479c908714723afc631911d07d2453c74a8d531bd63acc6278ced0ba63c1c7fe91350f6a293411a8b6519c60b0458e918c99c7338c675889512b634b471b8bd719393d5e8618f391eae44741f48ced19e2393c5dc8d9114de4682526d0c31e7229328a7cf5716d62dbc59989b31a6a33ec7278be114de2ed46f48a39156e453a526cf57223a0fa46768a4d1efe34d467d90871c9d29365b58b6f165e2cca79cd0c314aa3c1c7ab911d07d233b467885a31a9a337c7c48b6b16de2ccc79c8a4d19ae32a469a8f7f216a3bec813813f22693ce688e83e91e72430c89b91651d2a37ac52a8ced19e2)))) (q (q (q (ReplayFast.packedGroup 6 0x30f470d8b5d194e1b8469691810616387c5c38d4a9b3f333c6418a51226a29ec6858a331b3d47068e08f10988344ec6678c831d5244d47ff8ec51ad20fa48cf8c40975f2edc6228bc1199e320c89a8baf146646147b38d0a99a329cc4ea8cd0a09b46148268d0a9d8b333c6418ec51efe2c4c2e990d509c244dc89a8a47227641e456d8c592372455a83ccec5199e320c7bf9137226a1ed486a84e11476174c5898cf11a1644ec1818adb1b622ccc8dc91571b220fc42308afd171e2a8c83c8c4f001a45dc5d18e7319f6319c370838919963bbc6448e4b18c21ea47988c431b4d392e2298e4b18a21f2483d8d22948f333c52390b51af6085c6d850799546442462d8657225544de51d913711f641e286acf7f1476333c6418e8d1aba10946d890d51626085c8a950d5a26a29ec83cd0791a152f767588e7e9d8b333c6418ec515ce44ec5ee821714f644d25eecae7227633c46678c831b622ccc6c88bdd1d5229ec89a4bdd95ce44ec5dc841f0ba62c4c6678c831d1a256c53d8e371b4e44d45eb8bdd17ca310c1278add193a2e8c77a8389192e2c0c0088fef0d3a37ca762c5d3162633c46678fff1af640ac56f8ec51af62c4c6678c8322a6435489a4ec59b622ccc7a58d91049e1ed47548e8d12b645dc6d38ba3188633ec1c48c971e6200446288c9b1be62a445c7869d07d241ec6a74d239d8a348a754c24f0ba62c4c8dc8ea8a1ab28cc86a4fd5804a43847ea8d4e9667333c6d88b331bbe35ea528cb13042e454a81ecccf1b622edc81e4b33999e36c4573913b177228e45f08a6f156e37a48954e1d8cf6197472a4a919ad22a4456c50df9a1e2e3463f8d2b011237aa63fcd0f171a437c63f4e1f9c3e2da470e4e2b9c5630747274ab597be110c0198b931c622ad45e48b3322553b3e40a851f1c7238ec3d28d50a1072d5418090831f1538ae7158ecf15b138ae56c84f31c5629444ad90b89db735647d64f6b9ed634e2743ca671b723a1a767cd69152326ec2798e73154244ac2be8d5e9ce729cc8848e21218b0ecc8954f6b89e63daa5dacac51586307409f80d1193a34747514a458c6216f45224f6b8c5e428c7b54dbb954629cc6dd8e2122562ed48624dcb96aa372a6b7cbbd1add3d5e6a68cde9adf11346b751478a02334a8d0cac722262b647bb91a0a21f307c2808b59163239fc2808c3518062d6458c86a7053a2aa4615872b221e37b260fc72b0f462aa273dcc2b1d4a09447e64f7796b22c646008a59184a32cc3708ccb192e0c047bb8cd30d4e3ac48c08c2b21ce200c7794e15949e36a47fd9088a34346848898ad9158e3dfc70a8c59102625c46f08b8b1b8e04c41338e7b199640ba70aca3314e238528d0ca7111f628cc70a4b29800e081461a850116aa2ca47c54a4982963fdc6694e2d93aa3342889c6a1146629c470a4acd94663852563cd39158e34e45668c59102623ec4b88b19222623ec4098c710916202413f890913da44ac6b48a81149e2aac7168a4919e2375c6e691a11a11444e8898a751466307c5198d9f23662d6453a8b19149233c45c590590602332c6d64c1f9bae367c52451139bc23dfc8d98b8b0262099c73d8ccb1b592b3669c8acd101224244f6912b217235a2566ca3320f229ec69c8a75159a41945249113183e337c8008a89228d2b1e56c86a12146345e4ea8679196d46868d98b5902b60b0458f91a11a2e22aa716cbbd17de38ca8a3ca59163e35143708cf11a72334c72f8a9d1bae451c6e68d2b1a12432e61e90caa28f184469091471df23e3254ec3c90c5e2d8454e8e2c959b444c53a8c1f1c9d46ce40f8cd2971343b40bf8097148a36a2727ccd316472c8c1ac8b551f5a1b846968ccb1c9e002c1808fb11cfe2e248d98d74983f29ec5199079183a419466f8c232001292688985a31a9a292460f8d911952335c53d8d0a9493168c6a68cdf222629ec685900119ae32a46c88b231492351260fccdf183e29ec8004d4591ca351452cc35919a529265918a2b14522b1456186e11a5a002c7278fb10caa2c0c5248a589c9f05fc04b8d749ffb008c6694c41948e33b46788c412006364466b8d7b1ffa393c5668bae9ffb28cc53884d91faa353c3e78e6a9fbb2ee47598bc11ecd456666991811a7128be52f8a31145e13846eb85a31d1a33b41f48d4d19be3e241278a2b20aa44d48ac8ab31b2235a45378be11bbe3f9c55b8de92255297e2708dd70b46353466f8f8911ca093c5158baf14be13847468ced07d2093c6eb85a31a9a337c7c48a2b1fba3acc5198a3920aa44d481b8ae91a722f9404a8e9294bf364452f8a3314724154647d1351bbe3f9a52fcf8911ca28ac7598bcf176e2ee482a8a5f2001456e7e48eac9fbb13846eb85a31a9a337c7c488e514562edc5dc8fdd20a92f9e5f38d9122b53a56270913e9e8b1d3c7a2503f83e620748954a4d9f12371477d4f079b2235548018dcd1bae32ec03c84432266342269ad06520ce2eaa6aecd5d1a692dbe5b78f06a2ef2dbc8bb4f679ece3c42861d1431e213e6e8618f9a99a329346684e659cca40fa553caa71e213ee679c8fb89e833ce47a04e879d0e3c4285ad0b51e21357e5268d5e95ab2b547884b21949a2c826c3ca4d1b0d419e79c90669927324c74a4ddd9bba3a5256cd0c315b12d965b28c8e95e73ce45794bc59cca2f12844cf392111) (ReplayFast.packedGroup 6 0x461403a8e3898372ce4669508399a638a458f8a59152230d460f9083199640b2714ca910a3234e41e4862f084a38a27daca7317c604447da819f1c1d449e351912718361a5c6038de49523333c6548e2b19a62a445aa8359159a34e46a28c1704da41bc1c48d731ed6333c6698a9106b235148378ccb06020e246b9826d182e2b3469c8b55162638ac5e3913319a62a441ac8d4520de332c5e383891ae609b460b8acd1a7229bc5f1848b22b63d046f58c4b1c622d82899d00319da3424244913305fe38c434b91750f3e2aa463d8c711bea2ac462c8bc51a4d44ce69c8489079244cc5c98bcf18e22e9c73f8da9053a40246b84f6b9efe37346768d911ed629bc5898c4b1fd245d27b5ce3109162d827f4cc711e8138c663680cb1cc622745d24d45999e2b3469c8cd315220d647158d45199638c45e38fe9199e443c899915b0886122c7b54fe99a1233c480185a31c1a32ea718cccf1c5632a46e685a31b22383465d4d45999e38ac6548d45199e38ac5668d39221e0f246698a9106b22c4c3178e3118e23fa48ad8d351726398465d8cdf05fe2fac2d18d55225633c46b690c11ad234245fd90069c63333c5668d390c5e38ac88783c919a62a441ac8b551626314c6548e31159a34e45b48f071c1a122c7cd8bab218236a466f9155200d3c1e6678cd3187238ac5668d39221e2a441ac8b5518a632a48018d551e0e32ec7c784431f9a44cc3108d089c632aa414e8e7f0ad635b46aa8f0719763e342218bd91c6135166e685a31b2246c465d4d6d9c1a35b42458bab173a430466f8d45200d443e6678be317be3dae6aa8cba959b2b34548515b97de12246394a91999e2b645898cd31c5632a4548915b14fe29f48018d911ed6373461289f1221e32ca5eec1f31542383a566ccd3183e451c5aa8b19159a2f748a3902ea0570474895518596322f763708ccb192e439c1808bdc959b2b344f88c25205e333c6318c351c56314c65486e11a5a1b7c8878dcd1b22456c60f8b551c722d3403a8f8ca21f332c18086e1186a2d748878f8d1522313c03c8a811a1214f46f84acd999e27c47158cf120063dfc2d18e0d197641bc6658301221e456e56c91a3137627542798cb696bf110c5c94ea395862b147514f539e063e226f4cbe11bd13c0e7818cde9ebb2c9c8c78f5d1ea63ab45af91d4a31f2d748c78b4722b5320e6aa907c999f335c6674f039e0635326b7c00d1add333e6678c83159a44ec8c28acd205604fc7ff518594f644d2566cccf19062b3452a91851a152b3689a80d11ffd29e653c86a11599316e62c8c630b62316a862c4fd21893ffe7ff8ec519da0fa46b48aa71666333c6d88a991b52320c8d09135216a2c5c5498d911bae37344ad8a910cd6389c5eb8be51dea4264669914716b230d48878e8b0ad63d3c4554a93a16a333c6418ec519da0fa48d09135154e36c454c8fff1ad2334c5498de1194e2e3c53989d51b0e004464b919b205233ec6338ef51746025455a4d879ffe3b1467683e91ad2334c6538b8f15ba2d741278b170f6a333c5538db11be6316434e8c75171644ac6c384fd0f2645647668079021a3422713cbb71c6d2a4e7628ced07d2334c6678c83234244d41278b17154e36c47ff895b15222d5452c919b1996325c180801119862e2c24c859d1526389c6279158a16b3ffc7628ced07d235a46678aa71b6242d46858e651dea320c8d0913522762b6c6148da918022c7466989f11b4640bc5c786e119962d5484c83011de61a9c73f4da38ba229cc4ea8da3154617448844bfb97f630e43108a5b1cb20aec44a81831a352a9e5538ec519da0fa46678c8323420c0c89a4aa79d8a33b41f48ccf190640ac8d0821722692a667628ced07d22a646694da398ea44aa732cf83012a44ac4848e649d03177c230909908aa3a0254cca991b463b1454c8ced07d23ffc6678db1154e3ffc7628ced07d235a454c8b1714aa342c83d91570022325c81e4aa7a27628e46a98aa71a122e7461e89431d123ff4888903c9b47085c6d1503d9ffa466a5cacbb9211d2a667628ced07d2333c64191a1226941ee62c83f108c22e2c5c7907b117229cc54c8b9518ea13f4895515795b6455a6cfd1a122693b166678c831d8a2c4c6cf8f7f207a3a3427091371b62413489a87b5148e2a94011919b1a5a333c64191351ffe35a41f490b51a1644ec56d8afd15f237cc62c83f11a9e0b2c8e08deb021a3e62552cec51b3e3dfc81e8e8d199e320c89b8db1209a44d452387b5176e138451d8b131ffe35a41f48cf11e360e6c55290b517ea342c89d8deb1bbe2b6c57e8af91b2237cc62c83f118b6353c32b82cb017e44fc6338259034e3f3c5ec8f5d234944fe8cd83891a5a1b7c6c5913f18862dbc764896d0fea1ecc0958ff11746440c6128c37192638d27ccc4b91f31470661e89432349291e27085d3162646e289bcccf190644dc89a8303148e44ea81ecccf190642bc6d8903d23820c0c89a503da31a44ea6cfcb131ffe3b146b483e919e2333c6cf8db1176e40f46678d9f1b623aa46208ae71e9540f6746895b207a36445d7824f23021ed412790af12b62edc2e98b1307d229546858e931b4e2f5c621883f1c363774370838915fa3cc46288983086642dc77b8e27189e2e628c0d13b14722a9c7598ebf1aa638dc62786d318c637ac5eb8be51e36)) (q (ReplayFast.packedGroup 6 0x176c56a51b3999e2c6456c91b3154637346548d91154229cc72e8ccf16322b648d98aa31b9a168c6a68cdf1952364455991131a2644d484890069cbb35a481f912b023a2aea8d9cccf16322b646548a91236637847bf8dcd0b4636446a68cdf1cba333c7da8d391a9a337c58c8ad9207e419c65d908921822a5c32e85772002342451c8d52952f2c6456c8fb51a723ff4612906f152e34b436f8cff1ae240fc63c905d19d939766b48ab32226344c89a9091200d2a5e81f8a731c1e067c55d505d96322b6482e89d5152e30d472e90fb05d231ec5d2811d02023b827dacb1915b219e47da51b3a3662c6456c90a3199e334c5898bef16322b646548a91184a30d44f88a651b22375c6c68e490dbe3b728d9cb1915b229cc4ea904496732c6456c867916422ce48954d5797de355c6658b132366307488251b3999e2c6456c8ca914ca36425a5cd5719962d2a716cb1915b219e453985d11c592ce658c916715b12c665488b19167237848d98d7d0602332c6d64d7d999e2ce46e68ca91afa34e466985a31a9a393c6c88cdf152237848d98b551632307c73f8ded053a11847cd8da9091629d45314b399672393e60e8e4e9673333c6be8d3919a62c646548a91167235f469c848b1bcd2ce66c890031bae46cc6d691b316aa1b848658d2b1a11451e24590c09afb334c6678d7d184e451c58c8c1f19522a4459c8c3516aa2ca46ab8ff7183e2d54641914716321b7c28f8cc51bda39fc58f845d17ed3fde7fb8a4918c219747468dd71bc22d3468490b31c06356c6c84d7da28e2c6460f8d7d19a62d546e58de519a60a745548c2b0d4e2d546018c83228e2c6460f8ea51afa334c8a38c1f192e3c62752c8ab18623a926f2ce7f0602332c78c4dcb999e372c6698a87228e307c6548a911bae37946c84c3188c237b2752cc311d4935f659c8cd29b97334c6108b271906451c6378b19183e2ce46018c3516aa372c6be8aa921ce307c7018c911d45439e8598fd121ce234c5ff4ea39d462c5469c85bd1842063c5b58fb11a5a3b6c3674c839906334a7adce151ff643048004c83a28e307c5aa8b19190639fc14e8aa90d4e3d6a641cb19228e0c04665902c9b7f36fc77d8e151905356e0068a2b145242f425c8e1514de356c6f88d6f167a2a0408e8eb8963f334c5aa8c03053a1a9c5548c2b1de53c6678c8c25186a2c7c5aa906f1f4e42cc0c38f8c9e33309461a8b1f16aa38e478c8e8b0dbe17148944de5999e309459f8a911bae37942d1906f1c1a32ea532ca6514d72a8c2e887a7208a2a547104a63956644d2532cccf19a629cc56c8bef14ca298c5358fc906b232a45488a6f1b2236b46eb4fc996aa0d646968ccb192e0c0473f8ce71d6230e47e48f8b189e316a5f7cc1f15b229cc60f8ad918e22fba5cdcb9b21d629146d44bef97de2a548224b9b9a722e6c53e8cf10b46353466f8b7715662a447468f7f23423aa489a4b77999e29f467885a315223a3460f8ad91a7219e46388d6916ee2f2469c4b779efe29b45bb4a7d94fa35a460f8ad91a7219e46388b7714ce2a848958f6106760bfc6a380c3095636e475f8ee1163a33b460f8ad91ad22ddc550912b1ec21aa45d288731a1231846698bc91522375c6e686111ffa345a58ec96d0b46353466f8fe716392dde60f8ad918e2408a536ca6d15422e748958cd316ee2b54308911119752f2660f8ad918e22a8c8114c3d9f363ed4550909a96bf3aa489a4b9b983e2b646388aa3204529f669c8c71183e2b6433c8a7d1a1233b45488a73173635342d18dd716be2a446a685a31bae31c460f8ad90cf229f4684902319a629b461e894322212d7e5d58b5f18c21aa45d28ffd17de37341608d17183e2b6463890229737337c5598b1c9c83110c7208bc91735345e60f8ad90cf231c45368cd31f3a345c8658b8b18b20c4c7224bef954617447105111982e008c589826d222245ba58ecccf234244d458e824f183e2a446548bb50ba6387c1858d2d19f632fc7fe8dd70b4636448d88cba94fb29f45408bef10e638cc5e78e60983f307c69c8b89213241945f18c7114de36f284ccccf2132337c5598a4f14962e246388a911952468489a8b2514b228bc3da919b17da332c64b90010602004404a90c11986326c5e290031b222b4c6e65099999e2e246388a91195236a484c8f831b6636446eb916b199e2a445c48ca918e236a484c8f8316322bcc6d98d911bae37345ac91b3214e15ac8658cd2a2d72aa45bb8b7b19a6207c5ad8dcd0c2234840ad916b0ad641643ad83771a7936ce69c8be314de36f2579cc71171236a484c8f8315e62d6458c8d391ae22a448418cf11bae34248d9815b1b66443c83786e119960c048ec8cd3155a31ea6d9c87317de31ca841cccf195236445f18a6f1b792bce6678d3919523dfc6e68d091b222fbc4398be318e53e0e6678da9213234e46b48b8919523e0c8958af3200636448418a911bae296458c8d391f062e747448dad0dc2432c66950839a5634227a1cc3d1e8542ce2b590b31d9d2a46548908315b236cc6b48e29184a334c4f890c5199e30d45488db31b5235c46b489bb1476146439f8dbb154638ac65b8e2106762a6c53b912b18f63844801909d18c2342487d8a5b0dbd420e7148c1f1c5230948418c1b163e2964629902d1bcb1b8469686df1dee397c61a8f8d169a) (ReplayFast.packedGroup 6 0x343c4ea8bdd1abe3fc26f6cef51e362d747a18d531bd52d565aa8ded1cfe17dc7094e2598a213646c187c91a9e377459788651172153c7818e250f9e44d2622ce8d1efe311451990c3225e3f746f58d4f1dc642fc72a8d0f18c237ba85ecd6920063a6489a8d770b46353466f8f891db54636857918d173d3a665378d770b46353466f8f891b123bec81b8de914722adc7f84d4b9dea3c6c5c684e10c22008c65f86e11996348422983011a9637dc8858d4f1a1e1a345ee4c2789b2309c47291551a5a203436f90a51d3242f47884e999bd6052c74c50a5984e197443d90a4a10b3a346138c451466430c7ee8deb1dc6052c72a4ce199c241f48428edb22692f0651d8bc11aee35a45f3900319da29bc8c391351e06362477d8ab717c237a476b8ed5236242f47f08f9517a9461e51d9187173e2f8486d4edba33e28cc7ee8b9e99df30d45ae8bc71f1a37ac6278f11177a28e47594b718ba63094589887b22de1b846658b711d56291658985d3184a45bc1c4841f1d2a0f347068cba9ad335a46568aef148a2c6c6268cef1a5a3b6c3675045a1464112676cced1ea53c0e6768f03206d437e6cf90de9e2333b47888cf10b46353466f8ae7227640dc66b9135200a450c6754d5d99da3572667cccf1a9634e40f98d7e9bbb2aa46ee5085999e33b4842500399da400c667512d9b3e44b282aca2b20a93f865158fe09bd7367c6f54f7f99da3dfa75eca2b14523af26bbcced19e132b66768cac9a9f367c6a74e8d99da3a3265dccbb199d30de61b8d769ad32ed46768d6918ce33c42d18b151dd62a8468890c71a9a337c5ca903714f244d2550cced1efe2c546b48c67154231c48638c1d19661b846968b6b17b12a866b48cef162a319c0058d2d1f5937de270813109de37da775ceeb1a5a3eb25eccced1b3e3bd46338a8513763c6c7468b5d1e8618446908deb1f1a352c5ec8aa10fbe3b62707c7bb00d6398a6b4cd69176a33b47bf8e0f1a2131360058eeb19df307458d8cee9c1f31c48638aa313aa29cc7074d1199da174c60e8b1519e2168c6888eeb19c234b489a916f14e237547464d69976a34645428d6919da313467885a318e2431c4ea8cb71a9a337c5598ced1b3e174c60e90c718e22c542798f9d1d1a353c8b784e107122bfc6c14d699ad230847678f1a98432a245428d691e3630846878a910ada409a548cced1522313467885a31dfa2c540c78c1d1f6241948514efd9dfa353466f4a9193aa32dc6768b1519e2168c60e8a9119da063c58a8c1d1f62002c6c684f31d192a467758ce11b1a44d41a38e8c9a2333b42e98c1d162a33c42d1818f0ada3ec40058d2d1a9a45bc66f8e8d1f1242bc6888b9e9d9f30745915027a04e3baa610cb15158a2b0c5c68c21186a41944f88c151f6241b4767818f15ed35a66768b15189a33c42d18ef51a9a308466f90651f62063c559ceeb1dfa409e69691549dfb33b46cf8cf10b46338477e9026a0cb2c5400586cf1a5a3b6a676cced1b3f0fa4554caa91b3e419466f8ab31ad22a446548dd719e229645898b191b5a13843708ccb08a60c0460f8ad914e62e748628c590c7e2e2c0988df70c22334a5cecb1915422e746908cd2a18b43147398a951c45367e5488ca91bae29646cf8e0d14a2337c5d5906f19960c0460f8ad9163236448608a2b145234741c4826d19e22aa48d084e11d5244d470a8a7f15063fd433d8d83171618fc37b8dfb1bfe30fc6288e9c9bf7421c6fd4e15a18238545378d69175a3c3475d8dbf1efa19ec6b58d83171618fc37b8c7522560474772908719ed3b963c98ee494a338545488ca91bae2c645288ccb0602364460f8ad9156635a45d68fe723422d7a528ca911952375c52c8b131b592ace5488ca91bae2c647548ab2983f2c6460f910a9b2331c488591a29953333c5548ca91b2229446d48ffb1ad2420c69c85a31a9a337c70a8b13163246847bb8ad9175a3f9c7ad9135042e454a5d6ca6f175a2f4455d90cd2055294666790831a72168c6a68cdf155232a46c88b19156629447bb8d13200d420e6678aa919523644245908294b3333c5548ca91522319c52c8ffd18962b646eb8d390b4636448a38c3d1a9a36a466f900714a22aca6cfcd1916312ace5598d9e95532aa460e8b1b18022b8c5cd8b270dc234b40058b6b176635d47448c33223a2b5a571caa918962c6c8164ad795ae2b8c57b4c4b93e2334a554cc1d1a722aa46698b1b18ce0d6456c8a911ffa375c2d18c4b001634b470d8a5f1462353466f8f8914562b1c82a8be5012a38da625cccf1a722e6c60a8fb11976312c5ef803321463902554cb1919a62d7460e8b1b17362c9c6008aa9183a2c6c0058d2d19652aa67d8906d0756063c5548c5518721b8464b8ae315ae38bc7504b1995222c6456c91b31696375c6f085a31546353466f8b3923662a445a58dd7183a37845cd8b15167e2a1c6694b3f967e334c61a89f1190a355c03480071c7238ec3d28d511766002c3678d2d1db52ce669c8679167235a46688ab3032a2ed489a4b4b96962a1c6694b4ba3662e6c58a8b4b000e01a47168d391842371c6428b3f19a630d471c8e3b0d1235445d98d8d001538b67fe91b3162a36b466791b3183a2c6456c867917362c545938d2d192e002c7168fb120da37340c784f91d5a168c5588e89197a475457d90692256))) (q (q (ReplayFast.packedGroup 6 0x31bc7678d0f1ae231fc5b4905b16c12a8e5518a730e7e261471050239546408a8b7cc1d22dd3fb68018fed18e235dc2d18d4d19da337c6268bb51a5a404c7468bb9195644d45388ba1176a311c7f18d0d0ada40045f2917e9fdb3fb46bb85a31a9a400c6768cdf1de23a345da8c471c6e3bc45dc8e8c9c6f32ac89a8a9d90262a725dccbb9188e38dc53d8c7d976a44d463e856d1df538de5f28e369de3174c58a8f7f158a2b0c27090130dc20e246658eed192a3bc457b8cdd031e107c57f8e951b06362c5968b5d0c22008c7a18d211f7e3abc1088b7f1bb545fe81b917f20013fb66238d770b4635348018ced19be31345da85d31a5a3fb480991551d1a30c4538913520aa36245f28e369863311c6188be520aa29ec5cf4c31988e30c45dc8e3714f64152618d037173e45fe89a8bb722fd38de2098e36988f311c618902d1d321ed42e9824f1ad229348018b8d158a2b0c6388d770b4634648338cbb182e33ec370838919122bdc6b98f2f06820f348508b831cc645247988d0f212a418c5a98fc7180e301487b8b7b1dee1f244be89071cae2d32816cc3118e235a46bb85a31efe40b412787b51ce2400c8338cbb19f634b464b830b0022387a816cd69205a2e348018a6f1b1e319c87b8d0f13aa2f745aa8ff09b1f40b46bb85a318e235a480190671976305c5378d8f0ba62c4c5628ac319661b841c48af71ae60d041e68e6316fa31ec08e8aba9d33174c6b48a4d20062b145618c711aee168c8338e991976308c47291550cf61b841c48d2d15ee35cc797880d083e0d0482591251cc62df45a9905097072df45c18e62949b400c526824f184a2b1456185d320521b841c48af71ae635dc2d18c7120ce32ec1a083cd1cc6428476d8b7d1a1e35c463d811d1e7229bc7db4a4d949a400a850d0a11a9e1ce479881311b2a3a32526cac3158a3094676916f0dc22bdc696880d071235cc2e98c711aee168c52688e509b2461c8338cba949b31c452651878682398c4649124949b35dc2d18d4d19be33b48c38a4c9db71cac3d18d74a2df174c589915522de46347464e1f9936387a816cc711aee35a42d19003205a35346768d5919be1b848aa8edaa05b31c46b48d772006419c5898f7f158a2b0c2d1902d0dc22bdc589902d071235cc66586e1184a32ec1a083cd1c1e3bdc5df8cee9db73b6c526ca4d22692d5608e881d157530c65428c3118ce2b145618b5522a62d546b48b2f16aa1ed46b48ac3158a40a43708af71ce23dfc52b8c791862314c6b4900314de29aa597ce711aba3dfc5618ac520521b8457b8a571aee168c6a68cdf165e085c8005153971a454c8cd86e115ee2bbc12787b518ce3aa46db90bd1d192bbe7bf8ced1ad2400c5778a6f1d7a295c6298a6a9d7b35745978b9e94d72cbc5358ebd1ede38f2738d029192e00445618ac50dc22bdc1c4824f0ba639c25aacc3116aa35a46188ab71efe2b0c5628c67205e1b8457b841f18f2309c5e04b5596263bd478d8b8d18ce2d545898ef51e36300c5c68c6716ba29145ae8b131ad2400c5c68ac5158635dc2d18dad0c221b841c48ccb1f1a2bdc6908d730602302c6038ef92216017c6878ccf20ce32ec1e69148948b3a3485e8a4511ca45548b28c9719ce39fc3538eb1187239ea5aacf7f1d322d542e98b13158a2b0c2708dad0dc20e2457b841f09b238948254b55a2aa3a3466590bd072a0c045aa4e9999da35a48018e99230e44d2522cced1ad2400c74c8edb22692ade5618ac518ce40bc3708af71a5a1b7c6658d770b462adc5df9003148a3aaa55bce8d156e30dc6f58bbd06fe3c4451c8eb2956f400c5378d770b4635346768cef19be3b6c78d91351b123bec81b8a39156e37a489550bd9376343a618cc31217a2aac6568aef083e31e45438b72a17b42f45428ce1204e2a046b484d9083e35dc2d1900319da2c4c2e988e522aa412c5b886e11a5a332c746880d210a44d47818ce31472455466589f1178e354c6f54ce39e3635641808eab19c602e45c78d4f207e1ee437b8cb69503309c7bf4ce19ad235dc2d18ce11ad22a046bb85a3200633b45b88e8d1db644d477d91731e052a065e08f7e98f3174c6128c79150229fc78d8c3513e240bc1c48d2d0dbe38ec71c8c6d0f4a31846ee8cf3229e310c628816d1e6213847464c31986235a46a5902915862b14370821715ed352e8148c9700220e245618ac50dc22bdc12785d31ce23dfc8018d4b15862b1481486e115ee295c6658301162e35dc2d1887b15ba3a047ab8b029a9735746768b2f173d30c65c6915318622a1c5b94c319dea3c6c6b4900319da2e346188ef51e3635a48018a6f0ba62e3458b8d4b194e3a3468789d517ba357c7f84c319efe30c458b80231b5a332c1808adc986335745978b9ea2a72c5c10b91529d032c5c7408e5f18612c0e5978d1320012b7656e8d0f17d230c256eca6f14d539c658b87b51aee168c7388add1be62bfc581869d1fde400c8d88cbaa17b2e3485e8a8716e542f62e98ac3158a42f48aa86e115ee347420f8b5719960c041ca838911ca2c4c5c68ef51e363e2468c8e251d1a365468790f716a93e2677a8f1b1ad2400c53785d315862b1485e91550dc22bdc68e841f16ae314426c8ccb060234b440688e518462c4c6bb85a31a9a337c7c48b8d1efe352c7468c45226a40dc51c8ded06b2) (ReplayFast.packedGroup 5 0x337c83e8c291fda400c8aa8ccb0602300458986e10712174c47290bf1fda400c44091551a5a20342e988e5184629bc5fc8d770b463d147d98d0ea17f42fc5f18b5923a21a9c7cb900318e2329c73f8d59171942fe6148fed200622045378d770b46343c706908923a232ec6388b6709f20d3c33d90bf1fdd41f67f3913520064554696880d0dc2332c4728a6f1aee168c83e8a331cd63fb45198453192a3bb47bf8adf225a35e445a8deb177a3acc6278a891d562d7401188a71bee2cb2735d1b11cd632ec482867b210a2d9a8d1d1a320052f8e80191a31f2d3ece7d98be317b62e3470e8cba9f673ecc8014d0fa006343c3d390889e8b2c4c7a28543197e1b841c48ccb1d560c0469090a716e9467e6bb85a3233e353466f519f94aa35dc2d1907d233e3bec80090d32269467e8018a55233e323a801d003194a3a347f68c1d15d22c545448a8516e62e348b38ef71fda2ba45c69167183a2c547678fad154644145a38b45215e332c86f8fcb18fd44167f68ae9220a437c7e98c7e9f5b3fb47678ae9171a459c60e8b151aee168c83e8f7f1f5a318c5a486e10d9e386c7d88c71153a2f9482a4fb19fda30a456f8b151f6241b427c918e9f5b3fb46148b5d0caa2b7c7678c1d01a2300458a8d770b4641f47d686e11a5a3bcc7a1800b09f237ac7d890c318e244d45f28efa9def3c6c77b8b8f0dc21b3c8768fad215e3ec48368f7f15fa2bec27c8f5c96e73bd45b950afa15e28ec6bb85a320fa386c82a8a7104d63a42631cfed171a318c4a98deb09120dfc8a051678792459c55785db16420bfc6a38e871ec13bd67f68ef507922ba47678d0f13aa428a77acfed183a2ba45428ef51e362c8c68790bd13aa428e27990a3196d3296652900318de2a2480986e11a5a002c5cc8ef71d9e008c60a8c71204631fc5ad90ca982b3fb46148c01183a30548368af91fa230e46ba4b999fda404c3708f7f1dee184457e8b98994b329454490031636150c6d683891d9e362a652cfed200632945398d0f15d22e32652cfed194a400c5748b8d1a1e27548224ca59fda3dfc544900320261b8477b861115fa2e6252aca551fd930a66148fec9e8b150c47e8ca51e893fb66238fec994f00740d08aae990f093c6438ca716ca326a623cc47091629bc6238be31b792abe5578d709fdb400c7f68d770b4635346768cdf158a2b0c5da85d322de1b841c48af70ada463457f8e8d09c2360c6a790e118fa44d45db908f206d3f4e5ad8c391fa52d9677b8a1a97cb2f943178d0f1ae20f245b28c7318f62fac84d5105983a2c6c37086cf2209305660a826d22fa002a865d0cb1a5637aa551cc711546)) (q (ReplayFast.packedGroup 3 0x1ed458b8adb1a26400c7f68a6f1102343c59e908916ce44e463881f515fa2fa48c24d13a00235748dc8df308c2344a696cd2d0dbe0e246b981f51776449c5ba507d94aa400c83e8e0d1d1a29bc68c919f1aee168c6a68cdf22aa375489a8fe71a5a1b7c66586e117c6400c4408a6f211214fc638835516ce44ac6ac8b29186e3c6c5fa8dea9c1b29548cf907d1aee168c6a68cdf22aa34b440686df1c1a400c6bb85a3184646c465d4e0da26a3f9c801888102ee29bc6bb85a31c1a422465d8c7116ce19ec8524ca7994e2e32611cfed22aa34b44068c2302ee2fe433d8e551b3e3f5283eca551efe467c6bb85a31a9a) (q (ReplayFast.packedGroup 2 0x400268ccd191fda29548018d131aee168c6a68cdf049e174c3da8b1715b629bc5f08fed200629bc6bb85a311022f5c64e86e115fa2d9c8d88abb1ab232ec63891a3230a34b472f4be1a0022f846ae91b91be611848d18dbc97af400c5eb8c25194e3ee2689cd191fda29548018d770b46353466f824f0ba6) (ReplayFast.packedGroup 1 0x83e90031fda0c0c83e5003a00629546bb85a30f6a353466f8d191efe321c8d18dc51f2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40100000000040082060000008000040482000000040400800500000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40100000000040082060000008000040482000000040400800500000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  exact peel_all [5,8,32,34,47,58,66,97,103,106,114,135,161,162,169,175,186,224,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b16,b17,b23,b29,b33,b48,b51,b53,b57,b67,b80,b81,b84,b87,b93,b112,b117]) rfl
