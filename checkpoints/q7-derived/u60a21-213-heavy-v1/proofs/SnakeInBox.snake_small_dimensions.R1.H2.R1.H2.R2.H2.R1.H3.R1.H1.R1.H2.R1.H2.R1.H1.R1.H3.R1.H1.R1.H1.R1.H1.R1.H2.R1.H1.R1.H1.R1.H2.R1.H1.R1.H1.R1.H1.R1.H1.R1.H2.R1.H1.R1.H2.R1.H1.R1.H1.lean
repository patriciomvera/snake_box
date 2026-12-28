import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1188499817268455151218130681952)) (leaf 53331750395977)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4407779)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 4374841)) (leaf 134705544077493)) (.fork (leaf 123709085556881) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 66528037642341)) (leaf 140202833862815)) (.fork (leaf 137997233119323) (leaf 53401953))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 18144022454287)) (leaf 125909315919971)) (.fork (leaf 4432411) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 119311441764563)) (leaf 98)) (.fork (leaf 123709622509781) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4374829) (leaf 53025075)) (leaf 4210991)) (.fork (leaf 53959077) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 43435608825863)) (leaf 629)) (.fork (leaf 136905775308983) (leaf 56627600613383))) (.fork (.fork (.fork (leaf 4506083) (leaf 4309321)) (leaf 119311441764553)) (.fork (leaf 56531679) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 39058595863)) (leaf 66528440279095)) (.fork (leaf 51407077454) (leaf 4227441))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 55040553)) (leaf 1054795642494563965795006758954)) (.fork (leaf 4260169) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 107212249784323)) (leaf 46843117578)) (.fork (leaf 112707257344069) (leaf 133))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 62129454243913)) (leaf 56630151028807)) (.fork (leaf 4391263) (leaf 4571553))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4243717)) (leaf 66526426865737)) (.fork (leaf 4571529) (leaf 4440451))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 58039191)) (leaf 1084509830362490931463398277174)) (.fork (leaf 58384761) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 461630923525)) (leaf 1188499817268446144018875940960)) (.fork (leaf 69827109511271) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4424097) (leaf 871577492225609516479219892256)) (leaf 43488321625)) (.fork (leaf 434515632827) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 85214097530899)) (leaf 54494462076)) (.fork (leaf 54663675) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 99509359386645)) (leaf 1109271653573455062324326301760)) (.fork (leaf 713101823203226734181224742928) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 438945358537)) (leaf 136904298930377)) (.fork (leaf 117111747322053) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 54843921)) (leaf 58384669)) (.fork (leaf 473846227747) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 53332690001999)) (leaf 55253571)) (.fork (leaf 44535388905489) (leaf 43085619283))) (.fork (.fork (.fork (leaf 55450203) (leaf 812149115899509319876720754696)) (leaf 74225826193411)) (.fork (leaf 4424129) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 53328528744465)) (leaf 141304224555201)) (.fork (leaf 53823291506) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4407791) (leaf 732911281978543932467369508872)) (leaf 4506063)) (.fork (leaf 58384647) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 451026428647)) (leaf 464718308107)) (.fork (leaf 92918464454791) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 68727732084829)) (leaf 4571537)) (.fork (leaf 53332287348809) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 447939044063)) (leaf 130304007577645)) (.fork (leaf 56187573) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 4571561) (leaf 66528305913909)) (leaf 35736342700049)) (.fork (leaf 57449295) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 57990033)) (leaf 4440573)) (.fork (leaf 575) (leaf 4374825))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 140202699514015)) (leaf 67626341195803)) (.fork (leaf 4473315) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 140204578889967)) (leaf 140204578889919)) (.fork (leaf 120406926319643) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 53565813) (leaf 109410601984131)) (leaf 99513654550581)) (.fork (leaf 68726792233005) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 53331750363153)) (leaf 4301323)) (.fork (.fork (leaf 4374801) (leaf 841863304062557166928214392852)) (leaf 4538835))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 139104664461493)) (leaf 4596271)) (.fork (leaf 118208171548823) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1084509830141125496230477217846)) (leaf 4530727)) (.fork (leaf 58384725) (leaf 4456863))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 29139004465157)) (leaf 54680061)) (.fork (leaf 35738356211759) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 50064736314)) (leaf 124808194449539)) (.fork (leaf 461496689413) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4276583) (leaf 88521357615247)) (leaf 671)) (.fork (leaf 99517816021045) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 625)) (leaf 53330676293649)) (.fork (leaf 4489725) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4325685) (leaf 1105924)) (leaf 673482905652448238364382052360)) (.fork (leaf 4424161) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 466060649233)) (leaf 99509627953173)) (.fork (leaf 42334217707533) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 58384737)) (leaf 4596271)) (.fork (leaf 1188499817268455153417153937504) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 14844950634499)) (leaf 4276521)) (.fork (leaf 141304358969569) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4342099) (leaf 633)) (leaf 866625127531766708720460480542)) (.fork (leaf 970605443289509498214958530568) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 56154801)) (leaf 87420906365063)) (.fork (leaf 136905641205941) (leaf 56711925))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 693292363247137775041065943048)) (leaf 53582199)) (.fork (leaf 95111849844781) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 445120127705)) (leaf 62128917192777)) (.fork (leaf 136904298930329) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 473711993635)) (leaf 136905641074869)) (.fork (leaf 122606352326811) (leaf 4211039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 101717107974297)) (leaf 4505993)) (.fork (leaf 1252872095844639916863203786938) (leaf 5021748))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 56875785)) (leaf 95111044505643)) (.fork (leaf 4227417) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 67626072694811)) (leaf 4292939)) (.fork (leaf 1079557465668652625655670014100) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 4538779) (leaf 58384705)) (leaf 4309293)) (.fork (leaf 66527500755017) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 52642485)) (leaf 52822711)) (.fork (leaf 4473239) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4366867)) (leaf 69827243728959)) (.fork (leaf 935920755438411884356153589818) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 136903762043093)) (leaf 4473241)) (.fork (leaf 31339638497305) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 53332287348761)) (leaf 15976151900248694787)) (.fork (leaf 56631493189671) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 58384753)) (leaf 4210987)) (.fork (leaf 21441483431939) (leaf 4342113))) (.fork (.fork (.fork (leaf 54696447) (leaf 4243781)) (leaf 123709890928845)) (.fork (leaf 16079734143533146123) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 72019286745091)) (leaf 51944013910)) (.fork (leaf 113809185431687) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4571585) (leaf 99517815234611)) (leaf 57269049)) (.fork (leaf 80823433846787) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1257824460501553204927940493436)) (leaf 693292364427837485998026178568)) (.fork (leaf 99515801968661) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 57629541)) (leaf 1129071441495734758279361364040)) (.fork (leaf 138003407855771) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 457335431929)) (leaf 101717107974313)) (.fork (leaf 129207986053219) (leaf 463107498759))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 4489665)) (leaf 1109271653573446052925511303232)) (.fork (leaf 124801482793059) (leaf 138004750229731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 123709085573325)) (leaf 99517413531813)) (.fork (.fork (leaf 130307497500845) (leaf 95115071037483)) (leaf 4571563))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 30239724216359)) (leaf 103915996995637)) (.fork (leaf 1158785629363652716749034520660) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 807196750615330164414538596358)) (leaf 439079592649)) (.fork (leaf 1247920940039705221736103870584) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 120406926254107)) (leaf 792339655980340863884071403552)) (.fork (leaf 871577492225609516479488393248) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 124807791796355)) (leaf 95111849811981)) (.fork (leaf 4473321) (leaf 4522493))) (.fork (.fork (.fork (leaf 4325757) (leaf 4260209)) (leaf 136901614280857)) (.fork (leaf 4211023) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 454113813233)) (leaf 110512261111943)) (.fork (leaf 4235779) (leaf 57826173))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4260113)) (leaf 4506089)) (.fork (leaf 80814775779332) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 78624276406403)) (leaf 57645927)) (.fork (leaf 4473317) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 1247920940039705221737177874552)) (leaf 95115071070253)) (.fork (leaf 53331750035473) (leaf 851768033450251791294456725528)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4211019)) (leaf 4588001)) (.fork (leaf 4374789) (leaf 54483429))) (.fork (.fork (.fork (leaf 450892194535) (leaf 118207768879239)) (leaf 55433817)) (.fork (leaf 35737953558581) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1163730740281207899548793618518)) (leaf 4260193)) (.fork (leaf 55528894341157) (leaf 4473289))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4211031)) (leaf 123710025162911)) (.fork (leaf 4555177) (leaf 4243755)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 140200686117047)) (leaf 114912858317001)) (.fork (leaf 4522497) (leaf 4456873))) (.fork (.fork (.fork (leaf 4440533) (leaf 33538661785629)) (leaf 85221614641283)) (.fork (leaf 114912724033613) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 55974555)) (leaf 668530540958600925356459376646)) (.fork (leaf 4276601) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4563499)) (leaf 990414901474535384244131266576)) (.fork (leaf 68727597867061) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 123705863954585)) (leaf 4325661)) (.fork (leaf 50601672770) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 4571523) (leaf 137997098901595)) (leaf 97318390243373)) (.fork (leaf 61026049810471) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4374837)) (leaf 139103322218701)) (.fork (leaf 141304358985951) (leaf 53746059))) (.fork (.fork (.fork (leaf 42145980485) (leaf 1010224360840251973481320742936)) (leaf 34637770743823)) (.fork (leaf 46734143692805) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 105014032031887)) (leaf 66527500640329)) (.fork (leaf 53332690018337) (leaf 4456897))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 931005867666333557036501762104)) (leaf 476799378221)) (.fork (leaf 138004481663099) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4473337)) (leaf 129208120270947)) (.fork (leaf 53330676293661) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4227393) (leaf 125908377215173)) (leaf 103915996749877)) (.fork (leaf 747768376060085868192602570766) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 123709085556937)) (leaf 1158785629363639204299945443412)) (.fork (leaf 45636067449) (leaf 55990941))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4489631)) (leaf 4391281)) (.fork (leaf 4243763) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4489645)) (leaf 4587989)) (.fork (leaf 4440475) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4587983) (leaf 4440525)) (leaf 136903762026697)) (.fork (leaf 101716973494325) (leaf 65428391780451)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 15971647750865510403)) (leaf 55958169)) (.fork (leaf 29138736029701) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 56924943)) (leaf 4538755)) (.fork (leaf 1010224360840251973481320841240) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 478275953455)) (leaf 4325759)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4473257)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4538837) (leaf 4571571)) (leaf 4571547)) (.fork (leaf 110511187435657) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 140202833862863)) (leaf 106114751766673)) (.fork (leaf 140204578660475) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4374849)) (leaf 4301323)) (.fork (leaf 56628003266567) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 85222151577731)) (leaf 134705812644067)) (.fork (leaf 444985893593) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 62125695688749)) (leaf 140204444672231)) (.fork (leaf 101716972740661) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 92919001325703)) (leaf 122608365592731)) (.fork (leaf 693292364427837485998026178580) (leaf 4587993))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 4407695)) (leaf 4211007)) (.fork (leaf 114912858284177) (leaf 4456895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 881482221023039860632889884708)) (leaf 4587977)) (.fork (leaf 866625127531762202371785605150) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4292893) (leaf 4342101)) (leaf 802244386511814691661852196868)) (.fork (leaf 62127843385361) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 46574649350)) (leaf 4407719)) (.fork (leaf 4407767) (leaf 478410187567))) (.fork (.fork (.fork (leaf 58384741) (leaf 437468783299)) (leaf 110510650499207)) (.fork (leaf 121509793341517) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 62127843434573)) (leaf 58006419)) (.fork (leaf 57662313) (leaf 47245819920))) (.fork (.fork (.fork (leaf 56367819) (leaf 643)) (leaf 470758843163)) (.fork (leaf 4555201) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 58219437)) (leaf 4399639)) (.fork (leaf 4374813) (leaf 470624609051))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 585)) (leaf 68725718491165)) (.fork (leaf 141304358772929) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 441898509007)) (leaf 29140078370853)) (.fork (leaf 4243837) (leaf 53002939))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 46734412161093)) (leaf 1049843277800734667185996464168)) (.fork (leaf 18143888236565) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4374835)) (leaf 45631544647683)) (.fork (leaf 112713566101581) (leaf 56498907))) (.fork (.fork (.fork (leaf 48453926946) (leaf 34637770743847)) (leaf 4325655)) (.fork (leaf 100615985488007) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 112705378295821)) (leaf 57088803)) (.fork (leaf 668530540958528860065840054278) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 113810124972175)) (leaf 455590388467)) (.fork (leaf 4497955) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 53332287299657)) (leaf 673482905652376172523805573128)) (.fork (leaf 439213826761) (leaf 4424081))) (.fork (.fork (.fork (leaf 44964896879) (leaf 136904835899561)) (leaf 55827081)) (.fork (leaf 24740152582149) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4407723)) (leaf 1247920940039705215139034103928)) (.fork (leaf 141304224751841) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 58384681) (leaf 5021876)) (leaf 911196409186092209084383756336)) (.fork (leaf 655) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4440571)) (leaf 87421443301511)) (.fork (leaf 1143928535577249675705230868558) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 49796268086) (leaf 1129071441495734758279226654792)) (leaf 141304224751809)) (.fork (leaf 69826572574767) (leaf 123708011454623))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4522453)) (leaf 639)) (.fork (leaf 990414902064898750246514917392) (leaf 42414448713))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 99509896421429)) (leaf 87421577486363)) (.fork (leaf 37934560485379) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 4571575)) (leaf 53942691)) (.fork (leaf 448207512287) (leaf 1104319288916514748262167855166))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 49259331630)) (leaf 990414902064898750246649135120)) (.fork (leaf 54303183) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 985452865374135659451705769998)) (leaf 135805189939383)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4456849)) (leaf 172))) (.fork (.fork (.fork (leaf 54139323) (leaf 85221748859011)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4588027) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 53286355050)) (leaf 114912455172233)) (.fork (leaf 4243795) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4571543) (leaf 4506057)) (leaf 46440415236)) (.fork (leaf 101716973658265) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 688339999733990172990103502854)) (leaf 4489643)) (.fork (leaf 812149115309177476872504115208) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 35736342732825)) (leaf 56138415)) (.fork (leaf 56628540153895) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4555237)) (leaf 4210999)) (.fork (leaf 58022805) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 4538769) (leaf 56515293)) (leaf 812149115899509319876720771140)) (.fork (leaf 1104319288879598739917588643902) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 762606125262424593148619816980)) (leaf 827006209981051255601953816590)) (.fork (leaf 47834058006599) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 53598585) (leaf 4325715)) (leaf 139105067163771)) (.fork (leaf 4538777) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4243741)) (leaf 4260161)) (.fork (leaf 57105189) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 56630151012359)) (leaf 4506085)) (.fork (leaf 635) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 66526963769429)) (leaf 56171187)) (.fork (leaf 53795217) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4268551)) (leaf 31339772813337)) (.fork (leaf 130) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 673482905652448238364382052364)) (leaf 445254361817)) (.fork (leaf 57613155) (leaf 4522489))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 657)) (leaf 4325689)) (.fork (leaf 35736342732817) (leaf 56629748359175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 16084238292916330507)) (leaf 457066963705)) (.fork (leaf 732911281978543932467369525284) (leaf 452771472107))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 141303956119769)) (leaf 42336097181701)) (.fork (leaf 121509793800269) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4243829)) (leaf 955748349207967563039883952259)) (.fork (leaf 61029808365639) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 737863646672391243276268879882)) (leaf 72018749874179)) (.fork (leaf 1059748007188411278803332268172) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 40266702889)) (leaf 134702322458677)) (.fork (leaf 58203051) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 1208304440598833875863278780520)) (leaf 4440493)) (.fork (leaf 48856629288) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 130306155323469)) (leaf 123709622509769)) (.fork (leaf 1005271995260933923337441165334) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 57056031) (leaf 123709085573321)) (leaf 62128917192781)) (.fork (leaf 72019286728707) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 95110776053797)) (leaf 46732801122309)) (.fork (leaf 53205321) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 48934106112023)) (leaf 452368769771)) (.fork (leaf 140204578824383) (leaf 113810124955783)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4227369)) (leaf 4522491)) (.fork (leaf 4325729) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4292941)) (leaf 121510062301261)) (.fork (leaf 1267728283084202655529647472768) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 76424849481731)) (leaf 61026049810447)) (.fork (leaf 4530727) (leaf 4506023))) (.fork (.fork (.fork (leaf 54352341) (leaf 53762445)) (leaf 1267728283084220674327277207680)) (.fork (leaf 4506001) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4342041)) (leaf 85214231765019)) (.fork (leaf 464449839883) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 921101138278652443468940214356) (leaf 112705378295877)) (leaf 1168690358751333830316596461656)) (.fork (leaf 812149115899509316028228730888) (leaf 648721082183211673325238550535))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 127004935774343)) (leaf 141304358985975)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4555257)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 4506029) (leaf 123708011454617)) (leaf 52231030431771)) (.fork (leaf 631) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 66524279136309)) (leaf 123705863954577)) (.fork (leaf 44) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 53926305) (leaf 47380054034)) (leaf 732911280207620468745741565960)) (.fork (leaf 123710025212113) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4588003)) (leaf 57731273482279)) (.fork (leaf 673482905652448238364382035976) (leaf 4211015))) (.fork (.fork (.fork (leaf 51809779796) (leaf 53332287234073)) (leaf 53331750412365)) (.fork (leaf 583) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 767577834835439091427274276902)) (leaf 822024830477183337389646970892)) (.fork (leaf 4211071) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1188490447982663666200514658400)) (leaf 106115691372703)) (.fork (leaf 54532587) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1109252612881106658073752371264)) (leaf 4497955)) (.fork (leaf 4571573) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 72018481422339)) (leaf 61029942616163)) (.fork (leaf 931005867408065628105368862776) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 127008827564131)) (leaf 114912724066449)) (.fork (leaf 35737416622125) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 110512261243017)) (leaf 41877512257)) (.fork (leaf 437603017411) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 443375084243)) (leaf 443509318355)) (.fork (leaf 106113677861009) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4456857) (leaf 66528037642313)) (leaf 106113677910169)) (.fork (leaf 4243835) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 53331750395921)) (leaf 58383297)) (.fork (leaf 4432411) (leaf 4391245))) (.fork (.fork (.fork (leaf 55614063) (leaf 103916265447477)) (leaf 123705863905425)) (.fork (leaf 66526426767385) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 43891023967)) (leaf 53778831)) (.fork (leaf 4292909) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 42817151055) (leaf 1109271653573455062323789299776)) (leaf 4456953)) (.fork (leaf 76425118900227) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 1267728283084220674327277469824)) (leaf 120407194820635)) (.fork (leaf 53008689) (leaf 4571545))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 141304224768237)) (leaf 4268551)) (.fork (leaf 52883652708) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 911196409186092210183895384112)) (leaf 911196408632676376074215096368)) (.fork (leaf 457201197817) (leaf 4555265))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 69823216607263)) (leaf 57731273269289)) (.fork (leaf 64327403610181) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 16084304263614980227)) (leaf 461765157637)) (.fork (leaf 128106594902153) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 85218258296859)) (leaf 136904835915977)) (.fork (leaf 55401045) (leaf 95118829920301))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 26)) (leaf 48934106603603)) (.fork (leaf 851768033450251791294590943256) (leaf 681))) (.fork (.fork (.fork (leaf 4260137) (leaf 4440501)) (leaf 91819355463811)) (.fork (leaf 136901614297269) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 103915728511021)) (leaf 47833655336967)) (.fork (leaf 443643552467) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4391269) (leaf 51129505521691)) (leaf 39033669476355)) (.fork (leaf 1129071441495703231432567619656) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 61027123585067)) (leaf 62129454227497)) (.fork (leaf 127008828317795) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 476933612333) (leaf 53332555702301)) (leaf 139104127393965)) (.fork (leaf 91818818592899) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 44535522664463)) (leaf 653)) (.fork (leaf 114908697059465) (leaf 4342033))) (.fork (.fork (.fork (leaf 4325683) (leaf 4276581)) (leaf 48185458718)) (.fork (leaf 5014110) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 931005867666333557035696324664)) (leaf 58186665)) (.fork (.fork (leaf 56548065) (leaf 140204577906811)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 827006209981051255601953849414)) (leaf 99513654485013)) (.fork (leaf 52212482138) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 55630449)) (leaf 4342049)) (.fork (leaf 1049843277800734667185862017064) (leaf 4243789))) (.fork (.fork (.fork (leaf 43756789853) (leaf 464584073995)) (leaf 4522465)) (.fork (leaf 665) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 65427989127267)) (leaf 4440531)) (.fork (leaf 1010214688548219814063071363096) (leaf 4235779))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 112707257475149)) (leaf 871577492225609516479488393296)) (.fork (leaf 473577759523) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 42334217674757)) (leaf 436126442177)) (.fork (leaf 53332690018391) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 40132468775) (leaf 140200551833759)) (leaf 56351433)) (.fork (leaf 792339658304644129070137081888) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 51132727140421)) (leaf 68725718556749)) (.fork (leaf 453979579121) (leaf 467805692693))) (.fork (.fork (.fork (leaf 470893077275) (leaf 1049843277800703140339202981928)) (leaf 4325755)) (.fork (leaf 35738356228129) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 87421577420827)) (leaf 448073278175)) (.fork (leaf 66526426865689) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4374827) (leaf 135802505322663)) (leaf 24740957888517)) (.fork (leaf 123710025162959) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 136904835670185)) (leaf 45501833335)) (.fork (leaf 4587981) (leaf 4391243))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4555261)) (leaf 970605442699177659059233914888)) (.fork (leaf 140204713140347) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 985462537371051437238592258062)) (leaf 931005867666333555936184696888)) (.fork (leaf 99509359501333) (leaf 58384765))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 53975463)) (leaf 69826975162423)) (.fork (leaf 4309361) (leaf 100615985504407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4260111)) (leaf 645)) (.fork (leaf 58384665) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4522395)) (leaf 55056939)) (.fork (leaf 4407711) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 97318390276241)) (leaf 136904835801289)) (.fork (leaf 51132995575877) (leaf 4276553))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 836910939368709853920291733522)) (leaf 4407803)) (.fork (leaf 4424149) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 139103322218709)) (leaf 965653078595662189055595044870)) (.fork (leaf 4276505) (leaf 4424141))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 106115557138605)) (leaf 4473301)) (.fork (leaf 55073325) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 62126769446957)) (leaf 138004616012003)) (.fork (leaf 641) (leaf 4243813))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 7129)) (leaf 4325657)) (.fork (leaf 940910596906454227163330347068) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1049828770395719859609753681960)) (leaf 54876693)) (.fork (leaf 4358513) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4563499) (leaf 65427854876743)) (leaf 599)) (.fork (leaf 85214097530891) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4325753)) (leaf 4358525)) (.fork (leaf 69823216672815) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4276569)) (leaf 122606218076311)) (.fork (leaf 123709622493385) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 846815668756377456688769843222)) (leaf 69827243532351)) (.fork (leaf 464852542219) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 69827109511223)) (leaf 4227357)) (.fork (leaf 593) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 48933166964805)) (leaf 4210959)) (.fork (leaf 4325697) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 57465681) (leaf 47832447000599)) (leaf 4489627)) (.fork (leaf 139100905971885) (leaf 4227401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 48934106603545)) (leaf 62129453998121)) (.fork (leaf 4489697) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 577)) (leaf 56892171)) (.fork (leaf 437334549187) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 970595771292620742025836265480)) (leaf 53332555767885)) (.fork (leaf 4522451) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 125909316690019)) (leaf 1044890913106887354728030945318)) (.fork (leaf 141302345244833) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 134702859460661)) (leaf 98416693764227)) (.fork (leaf 4489679) (leaf 55777923))) (.fork (.fork (.fork (leaf 4588005) (leaf 4473303)) (leaf 473980461859)) (.fork (leaf 56908557) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 53221707)) (leaf 39035280089091)) (.fork (leaf 127007083520135) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 54499815)) (leaf 54335955)) (.fork (leaf 1044890913106887354177939357734) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 91, 115, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 990405230067978467210733617168)) (leaf 1015176725534081272640691126410)) (.fork (leaf 623) (leaf 4456919))) (.fork (.fork (.fork (leaf 4243787) (leaf 97318389293101)) (leaf 4555235)) (.fork (leaf 58399683) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4538849)) (leaf 58384685)) (.fork (leaf 68727060930605) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 122) (leaf 112713163448397)) (leaf 435857973953)) (.fork (leaf 68727329169461) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 140204444672215)) (leaf 4555181)) (.fork (leaf 68725718556701) (leaf 4358465))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 66524279119897)) (leaf 106114751766697)) (.fork (leaf 55530505150469) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 53332287348821)) (leaf 66526426882133)) (.fork (leaf 4456905) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 138003542139035)) (leaf 38655893521)) (.fork (leaf 35737416605737) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 62129856716879)) (leaf 4506061)) (.fork (leaf 4276503) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 990414902064898750246649167888)) (leaf 250)) (.fork (leaf 69826572574823) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 119311307448473)) (leaf 4407743)) (.fork (leaf 911196409186092210184164016208) (leaf 4227345))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 1158785629363652716749034913876)) (leaf 4211047)) (.fork (leaf 455456154355) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 57072417)) (leaf 4309253)) (.fork (leaf 647) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 57285435) (leaf 443777786579)) (leaf 25839664226311)) (.fork (leaf 4424105) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4424089)) (leaf 4358463)) (.fork (leaf 123709890896077) (leaf 451160662759))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 106115288703129)) (leaf 4555191)) (.fork (leaf 615) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 139105067032699)) (leaf 58384717)) (.fork (leaf 62125695672361) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4505991)) (leaf 53332287332425)) (.fork (leaf 112711552868493) (leaf 4325719)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4358445)) (leaf 454248047345)) (.fork (leaf 44535523123217) (leaf 442032743119))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 62129856897071)) (leaf 35737416605713)) (.fork (leaf 4391241) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 127007486189767)) (leaf 35737953542169)) (.fork (leaf 4292907) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4465183)) (leaf 463241732871)) (.fork (leaf 48934106505241) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 649)) (leaf 56628003282983)) (.fork (leaf 4358441) (leaf 792339658304644129070137147424))) (.fork (.fork (.fork (leaf 107211712913411) (leaf 55531042086981)) (leaf 55024167)) (.fork (leaf 4407759) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a445cd4c0d97361af41454c0b92de2e6a604c6531735301e16c8b9a980b1ee45cd4c0388fe2e6a600c11d17352ffe4458b9a97fb158c5cd4bfb83da2e6a5fcc3a517352fde5cc86cb17352fd65cc834d17352fce4118b9a97e32e6c2838b9897df2e6c0c98b9897db2e6c4888b9897d72e6c2f88b9897d32e6c3ac8b9897cf2e642148b9a97cb2e6c05a8b9897c72e6c4be8b9897c32e6c32e8b9897bf2e6c1738b9897bb2e6c4dc8b9897b72e6c132828a97b32e6c3a6828a94c329845cd4bd7973609e45cc4bd588662e6a5e9c0bf17352f464c48b9a979f19ac5cd4bcd85ea2e6a5e5c7cb17352f2635081d4978f25b432880c8978b193c27a85430e5e0924434814b102a227c209807297472e8c0914bc38f620a525e0c015176f0d7426c4b919722153c1684b9d97362a445468b9c977f2d4444186690a1e2ef42b68425177e2e445a58bb5060e10c4168834f0a9e09b4093815f176d2efe161839105a12ede3138bb6977b2d2c2dc8bb89777097c3a58b39167a21925dcc78b176f2a6c1cd4bb5971a275c5618ac104a605ec3568b92976725cc2b489ac9763243c2f7827c972f25045cb8a0f142222b4250807908b12e5e5c5885901da1e1403c88ad142a12825d4cba9148a290432a84fd12e615a440e8b96975f19545d4c1f1175b1fbc119894117562eb45088a1517512eb65d6829b0e321fbc1878233131601e456e84a0975b03b422c88591716283c4568ad715b212844c5861d061e1c625d5ca13142e2ea64e48b8b115a2e9e3c28858974b0b0c1c884249747106c1a081030e6a273c2c480c31242038c4244ba1948217ea5cfc3e109412e5e2fd8b97160a26b4250823300f12e7611a805e973324f45cc4b9b8c322e6639883fa972f29042fd8b031486262a5cac411157e1d125c9c41116d21d125c8c961171f23b45c6c9d7065d2e2e350858297131ac428f4b878666147a5c2c4f10a3d2e0e0bf851e970323c428f4b7f84aa147a5bec40b0a3d2dee01c851e96f3266c28f4b778cea147a5bac2190a3d2dce28f83d5035d2dc628f828d035d2dbe28f8771035d2db628f883f035d2dae28f8523035d2da628f8367035d2d9e2bd860296cb08143014b638dee180a5b0c76b0d32147a5afc76b0ff2147a5aec76b09ae147a5adc7e50ed52d663bc876a96af11343b54b5581be1daa5a9c6db0ed52d463b581a108812d3e3b5827b08812d363b5843508812d2e3b5898f08812d263b582f908812d1e3b587d108812d1628f81cb019d2d0e28f8379019d2d0628f801d019d2cfe28f89ef019d2cf63b5877306c52cee3b5844906c52ce63b580db06c52cde3b5884506c52cd64ab8602966712343014b31912e180a597c56f0c052cb61c986029657180c01b828a9653180c3ed828a964f180c258828a964b180c09f828a9647180c45d828a9643180c2ca828a963f13340674b1d82ba033a58dc8d5019d2c662db80ce962f1c7c0674b1587d2033a589c081019d2c464a480ce961f18940674b0d885e033a585c0cf130a20ea584c0cf05e220ea583c0cf093620ea582c0cf114e20ea581c0cf0afa20ea580c0cf0ef60d8a57fc0cf089e0d8a57ec0cf01c20d8a57dc0cf109a0d8a57cc33f0c052bde1b18189019d2bd61b18903019d2bce1b185e5019d2bc6075836295df14ec1b14aed839a0d8a575c37b06c52ba600f836295cf27c41b14ae58d9e0d8a571c82506c52b861b188a100012b7e1b181ff00012b761b183b900012b6e1b1805300012b661b1869100012b5e1b1831b00012b5623b81ae95a7043c0d74ad18ab206ba567c1e7035d2b3649881ae9597182c0d74ac9835e281c28f4ac7835e1b8428f4ac586b206ba561c1af0502147a560c1af132a147a55fc1af0fae147a55ec3f105152aee045828a957318c41454ab7855e0a2a55ac79705152ace1ec8440956301c42204aaf926e1102556c60f08812aae149844095531dd42204aa788961102552c0dd08812a8e4238440954314ac2204a9f888222ac3b54a9d888216043b54a9b88820fe43b54a99835e04a441d4a97835e226441d4a95835e15c441d4a93835e07e441d4a9193ca0a2a547c16505152a3646b828a951716fc1454a89847e0a2a543c72705152a161f7828a950725341454a818c5a0a2a53fc2ab051529f63c8828a94f70a2c036860294f30a2c497860294ef181c1454a75851611143014a73851603543014a71851614943014a6f851606d43014a6d85160da43014a6b851600243014a69851628143014a67851620cc3014a65851614643014a63851603143014a61883a0a2a52fc50b107529760cb883a94b702e441d4a59930220ea52bc663107529564dd883a94a71a4c41d4a51863a20ea527c83b0e52033a526c83b0112033a525c83b0f2a033a524c83b01f2033a523c83b13b6033a522c83b066e033a521c83b1022033a520c83b09e6033a51fc83b093a000251ec83b0262000251dc83b1152000251cc153051528de463828a946b169c1454a3384520a2a518c713051528be1ee828a945b000430a883a9457133c0004a2982c20002513c5bb0001289611c800094471c8c0004a2186fa000250fc00110e60d8a50ec0010aa20d8a50dc1e30001286600087d906c5285e00088b906c52856000859306c5284e00083d306c52846000806b06c5283e000892b06c5) (q (ReplayFast.packedGroup 6 0x36ae21b84a69b5311ac64c85fa9b4f009c30689bc9ab72a6c6ad4d8198ea2cd426884551b0135d66ba8abf193d35e60c08d789a1b2dcc441856d1a1a1092695c4371a560d4a6d2c381014d34365b88d0c9b47309444f86349a1b343455f874505a2326c6d0c39104a60b0a6cfc89f1a31367660c8a089b3711b420385d5101a2e526ccc8950f8225526cbc72f01f53656162800b1589364e42f850e9b232cd463a856b1055363e59b8b390de135d66b88425076215b44bc88831aea0b42676c60d19d936366428a089b1714240dc4d89897e1dda6c3cbbd0a1d361633c8ce49a47348c14a4d838b8e1e641104d379a6e220a6c0c4e1199e17e26bfc8490efa145a6bec0a308222e343204d7b80c20e3c4e54ced98b61acc6764d79859e01526bbc55706ba02ba6bac9e916de35ce2368745101a101a6b8c4eb04a60b0c1c882d09ab7117465385b907362d246ad4d55993e16e422e834f0cd210c4287830710be35543904cff8a6633fa67ec1a519f933ee4588cfa97232e440114baf849a2eba692cd2504ed329e65386269adf19941ae820e9a9f353c4384d6d92f227a41684d579aae26f26b5c00309121b8a6b4c2951acf15743884d6598ae2d9c630887919aa0b241ae85569ac712240014d1b8d6a124468d4d61991e1ae26afca631482318c5088a0f082a264c40b859b0ec935761ff83810791356e1688883072234da6accb011a31355e2168cf3124d35565b68b7308220b4444185d50dda11b44f489789a470f046914d53902a104a6a8c4db0f31353e3a2880d0e79353605d8d4b826e0d92580cc83160135261ae8664972711b420385d5101a2e4a6a3c2730c8933b66148cec98fb31f437a4d4586ba253a64fcc9f05a1350e15d86be9a1b34341684d4189b6118a69fc7a70e0134f635a8d1a9a7709cc4c14d398dda1c8269bc4250ad9335e66b89209a6b315c43c4bab984e2eaa699c3c91a630e041564d2f857604e4696c0630b9d34ae09c8d2980c623a2693c987138534964fa8b918546329e0af8ca7172209b268cc0a5102a34644344d238b8e045c2318d218d6a1d1a688cd110b9d347e35a83c11a3b171c2314bb9977220a401e4d1b84b601ca5c7c391171e028a68cc5c711c2118c0a586b51a2a096c14880729a2f142434d4d15933e2e6c33b4d138ec61f4a688c063109204e43be8517086d343e21b813900c534365b68b7308222e964418b8d174a15b2580cb01167a2d0c0db4d0b99121c92684c0f11231341e4908d058e6a030c2c489ce9a071e2c2874ca783ee049c653842499db01d44de8ced0e1d34065a58295033a15743888cde99ff17fc67ec991042233ee35283fd175d33e64e488ac99ef052c03988e1082633d6434881499e714240d84cf193a22a9c2c54cef98de13fc600858a99db1e9c1774ceb984e06aa674c849037a1df44184cdf99be283c4568459175211ac39a89cf0b12030c49080e31091339e56383d699cb216c538829e99c730a45a583510daa0bac4bf87c30aa630745798af716592b9628e8ae5050d33860b78a590495337e5c5885901da2ea42358735139e1624061892101c6212266ecca91315336e39a8849139e038c2c489210185336656b84a099af038c4244cb19962283266acc850522227c612814299a70d9466581a299a324543a74ccf86da04dc4574bab98a220da5cfca19173e2eaa666cadb15be2e5a665c9150385332657c8b6708aa0c043dd4cbb99761eea663cbd114d628e4548859100d203f41008789179133161ae8a0c99871e9c4ba4cc18dba32fe1c083fe997b24541b64cbb92ea1e9c5014cb98a1214c265bc2ef196b1e9c0f24cb38cca32c61ae8014995f0dcc244800c995b28341ae89f89767290452185fb13161afc5d94cab92e615a2654c9ad04652ebe0ce886b03162eba5dcc5b91771329e4418b6b16de329c64d8745157e3292653c25305860e441684ca588220b445c68ca385860e42650cc9b0e89327e12982c3072210941d8856d12f2220c4f48b6b193b11b42ea84109937275c3564b8d971a05ea5c7cb8f0131326640e8bae975b22445d64c978c760ad264ac79b08cd324e2a481dc99230e1c0174c8f93c61aea646c33d1035322e27d8186991323fc2f04c8784be1d2a642c4170155320e4b6865099030b5c3db4c7f88fa046a63ec3a3008131ee4d4867c98f30c2c3f54c778982055263ac8c90b5531ce117871498e30f7c03b4c6f81d2214a636c537038d31ae1bb801898d327b43644c6786962082632c90f0bdd318e1388756973314045cc4c61831e2e6262fc909173131762f48b9898b709a45cc4c598ea62e6262bcb9907ee180a59acb35173131562a28b9898a7076c5cc4c5187062e62627c02b173131364ef8b9898971adc5cc4c4986762e62623c8191731311627c8b98988706145cc4c4185322e625cdcb990efe2e6a61fcb9908a62e6a61ecb9901ca2e6a61dcb99109e2e6a61ccb990a6a2e6a61bcb99038a2e6a61acb9906ea2e6a619cb99002e2e6a618cb9913d62e6a617cb990d8e2e6a616cb9906922e6a615cb990a0a2e6a614cb990e76180a613cb99080a180a612c6111731308e350888e98431a842b34c1f8d420ea260ec6a109260d8a60dc6e9173530661d78b9a982f011c5cd4c1593622e6a609c6851735304618a8b9a981f2e6c018828a9523) (ReplayFast.packedGroup 6 0x21da777cc870f493bb664280049dd7323c0304ee9991e0ca263fcc7f05793b9e63f879c9dcb31a44b44ee398d61b0a770cc650a293b7e632891e9dbb31942fe4edb98ca20ba76ccc910c653b5e5fa80ac9dab31ac1884ed3991208ea768cc8902c531c663881189d9f29343f84ecd98ca1ff2765cc6b0a053b2663888889d8f31c42b04ec598d21eaa761cc9709cd3b0664284b49d7f325c3b44ebd990a1f7a75dcc8502853ae664283049d6f323c3514eb5991e2002759cc6907e93ac6634808e9d5f323c2704ead991e272a755cc8701ed3aa663d83ba9d4f31ec4de4ea598f6080a751cc7b00a93a8663486349d3f31ec2bc4a1d943a115a74ecc9713a93a6e54f870c9d33325c3004e97992e032a74acc890be53a4e64789e09d2331a40884e8f98d20b32746cc8f0a8d3a2e64783849d1332140d94e87992e0caa742cc970d513a0e63d808c9d0331ec1f94e7f98f6254273ecc7b048539ee63f84229cf3323c35c4e77991e00b273acc65049539ce63d85c29ce331ec3954e6f953a20b2736cc6511c539ae50e87f29cd3319426e4e6798ca1722732cc6502dd398e56487a89cc331fc4834e5f98fe1d4272ecc2900e9396e63d86f09cb331940d14d2f981a34ba72bcaf518c6200a713cb351c4d387e63a8e1e99372ccc64d4e55950e33c2729ca91040138066378e009b2331346c84d8f98f6363a6dfcc7b1b7d370663a8dc09b0b0c7c6c24bab98de2eaa5cecc75173934566428d149bb3325c6ec4e5198d230d25e4cbd91791339e6078ce6972b325c5ca4dfb98d237ea6f6ca7d09fe37b26edcb311bb538d671a83c49c9f2cd46268e26987f334461f8dbc9c9b298460389d099a3315c5a88adf16762cdc5b38cc906022be422a826719a214a453186050a41351e0a588e110d136f65638b3b166e33246de8d47083d392e24485d09c93321448e8461141134be63a805e9c4b30947124bb398e21ed26b3cd070e2221240f5855d0b4a359c3be82330a2e2ecc21b8d2f0339391e1ae87489c8b12e443486f90e5d336636e8a0307021e9c41e8553165a2bdc531852099f331fc0824a1595ee14826fcc61d053611646fc8a15142233e26fcccd91bf136de3b187d3079636da71ec02905622e360b68d5b840e349669280bd069e356c1618b8d08ba38f42dc4cff99fe2122721c34f0861341e4248d071741390634e8e3f81222f0e2a18de189ea193c5c5cb8b07b637825dec1511c7738ec5de8df7178538f66fb83069c7734345de4b8b807e1c441cf8b8a99bf337c388855d15c20a525d4c19d15b22ea266fc19d15b2337a5c5cde30529359e6668294943f287c6b38b8a943f2b7c14a4ca9833a2b5c5d4cdf908d62ea25c5c19d15ae337a5d3cba7171538e671c8ca9143e284471b4e39943238d44c54e3793922e5a71ace351c6e033c46d83629c6f38dc41d8813019d38de00088f506c538d671a8e37000217641b14e3790760ce40674e35819e05a41b14e3398e20adc4654e3194fa31bc530890517f6162a717cc9705092e7e666823315c22b7c34089ad119e2e7c4c54e2d95b637e45d4846b033938ae60a82a709cd38a664889529c4f31d42fc4e25990a2cf459b812b18ba1f7a6eecc6f184e31946ee882e9c47184c1ab4df795862b046fb4e2198d2091a708ca9d17b22fa47084e1f981a03fc53f820c9c3b325c2738aa30d5132660ce846b193229042fd4ba1833a2c1c2358c991741386e1de845a9c3329fc60683bd0f0e08346d8cdb107cd33f60718cfc9c2f325c5f88be713a9375e4d08dd6986b1cb461a89549c2b2a645498ab90a26132a709c9ad0b5d37ae45a8deb0e1e1e9c30682ef15cd38464168be703762f2427682a49c1f258c3858a769c1b12a420487cf14a6017a705c07d1c1316342544e07912a1f9c1fa4e058f92270a701c72f10d138065308212971f2e3c1684cf5814a1cbc67a4dff96e2287414a819d19be1c442ae80a5102a21a439789c3130e291c1834dfd98fe2ce459d82bc9bf711e45f386489bb731bc6ed4cd1965a1eec668846e977b16e422e834f017a081c0b682b10052177444387b10e8e0a5435a8bbd08c6143c2e38669078137e6076845910b222b45078b8a9bef327c6facdb5194137ce2ae82269be3273c39a4def953a31bc5ec89d10276258c43086d717922fc44164d0f9a1e173a573cc7b137a2b9c2bc4cf198de29846784ded98de29840f48c09042537ae614860d00e937a655b80ee9bcf2cd463a882a99472cec59b8b670c361eea5dacbb519460b426f2c1eb0b49378e56d8cdf0339326e59a8c75024a246a5d9cb09160e2eca5cac06517d2201a5c6cb7116da094c5c68c9b1729341e0718d069bc333fc4244ddf89120dca6eeccb1106d376e3f68baa9bb310f461b89249baf1ce422d4dd5984e20dc6e9ccb1176137466df8cb31761332e1b68ccb1761373e63481109b9b321459e8b371a2a272c69fcd3f03c9372e63683ce9b933194540855f02dd371e46287769b8b094c3204dc38302202c4934dc1966a17e4099882a9b7f2cdc59c82029b7b315c22a8b6710f136ee1758a0116a536e659a83ed0ffe066a6dbc17312bd347e1ae883497870c1c692820702da0ac401485dd110e2f0c3a38bbf1a3d36d65b48b6f174b10445d282d09b67284463e4db18e3a0bda6d7c2911b4626f46d6cd3b0ff5))) (q (q (ReplayFast.packedGroup 6 0x37aa642c05d094222b44c583ab19092e9e02e84a1115a19b40218ba69c0f31a46238e06a063303463a83890b09375e55c8dd69af3131463d8d789cdf2f6c38e800f1cdd40be5ed858d13f639ba69acac7026e259c69a502d96c212243b68a1497bb2f74060889d0d1940ae53180c1034e264a814c529121a02ca813cb61070220f450a502597ba191c027868ca047298c3238439132540865ed859b0dae39ba80fcbdd0b360ed4346501d958e1e9c2388d34a0372d843d380d1142940665ed81ad1cdd405e5ee81fb0d194056531827f1325404e56382c91a694046563809d1a69403e56386451a6940365b08443142930d60fa8c690e2e12f461a4e2b981638aa70ac739146e3852669cb3118de314c57c8c2718ca19fc255886719a60a1a6e1cc2718de13146e14db998ea1ef46dc4cef94c22a146774d65958e186c6b24c6795fa319c169500b95fa319c326500994c231bc382500794c231bc4e84a2d945a318c12e500598f2221254ccc770a5931f654c8c7ca007323454a85a8a00331cc04a4a3b98ce28ec4214fff981a31d437f4ffd981a31d402f4ffb981a31d41e34ff994c231bc4e84ff794c231bc2c54ff5981a31d41064ff3981a31d42c24b5f99262d7c0104ff198ea2cd42884fef98ea2cd448d4fed98e60f0a7f5cc730df93fa663a8b3503353f9e6318af511cd3f966138c6f106d33ae6378cea9fc7309c637892695cb31bc6138ae49fc331bc6138286947f31bc613851c9907320c51f89969fbf017425088ad0d0232125e3ca3f178d36ce54c8db29fbb2fdc2cd889303e5397654e8137118639727edca9d0912168c72e4fd9953a0d741128e5c975f2a743d3870f1cb93bce54e814f1cb92ef642481bd177a184c36f4cfd909233f40de4e2390922ef47114d2993fa0d4c7798d289b5727f41a98dab175d34b64fe8ef31a5937c64fe8dab1be133ee4fe80c319f5344e1a98d130796138a7ebc353175e030c2c44d43833a350c2fd4da99b5206726dbcdb703393f560ce82bb06813f4e0ce846b09f936866d082d09be70b441a382e2994f0e6c01e878b1051390e1cd8307194e390a6cbc39b007a329c3684d039a060e6a684cd09073538fe18384b91c7e261c02c4b91860e00f45c884309aa30c1c22e8e429a4f349c1834e419c820bcc1834d5b829608846ad8d5097872f0c124814a9a83052c6ad8d40971b2e3431b82209bc308846cb8de09c7b0a540398e3d11f2045a67fc2950eee37cc67f4d21852a348408b4fd1806617ea6a7cd4f082137166e280a29a4b34942bf84b89f9f1be425c4d5380e6354c5c54d399a72220a7e6c8830092020a7e5c03d08ba1b4271dc03d10be20a26c4ce3b1b1129de38e859914ed2f2638e845f17913f2638e83e69f8f1c744e04fc58e3a1f5274dc58d02923a6a50dc58d0136286a7e1c58d01e62f227e0c58d04293efe2c689b69f7b163434b4fbb8b1a095a7dcc58d043d2dd609b87dd16e92d4e09b852f16a52cb609b846f16593ede09b865a9f6b04dc5054fb3826e177a7d8c48903822d4a7d7c48902162cb250ec489127e287260ec4890eb630727d6c4890b893eae24486729f5312243814fa7891210627d2c489083d3e8e1ae837116a53e861ae80b718393e7e1ae82449f3b0d7412c4ed78182240476b4bf3818221545f94f9b8182050453b4e5381820bb47294f9981820a945e44f97818226327cac0c10ce13e4e06082089f23256445f8a7699cf256425b8ce69f1f256411b4f8d92b219ba7c5c95905fd3106294822b18813e2629487a316592c36294850d16193e1e294819518393e1629487a09f0714a40c14f818a5209827bfc52911f93df61c0859716e93dee1c083171d9d3de61c0875f16193dde1c0878314393dd61c081d09ee70e0406b4f718702127a7b7c38109593db61c089cc9cc7191c1658e629ed7191c2cf8e9a9ed3191c3f44f678c8e25927b2c64706893d8e32388a49ec3191c3254f5f8c8e17327aec64709ed3d6e32387669eb3191c2614f578c8e1502562c59b06d62b127aac59b00362fca7a9c59b043a339a7a8c59b1146394a7a7c59b10c22f227a6c59b0edd3d2e2cd82829e93166c3434f478b3604ba7a2c59b12713d0e3b0826305b93d063b0841b09092eb63b08973175937e64c5866d07560562709c98b0cda384c6fc4f3f8f4e22f45ba4f3d8f4e004c5a94f3b8f4e24ec6204f398f4e154c5964f378f4e09d45864f358f4e198460e4f338f4e111a798c40d1cc53cbe3f08ce69e5b05146734f2b8dce339a794c0d915893c9e2938ac49e4b178c76b4f2383922fca790c21b14ed3c7e2578a769e3b04b47294f1b892a394a78cc7c51ca53c5e2bb8e529e2b16447294e6b87a239aa789c78d17913c460348bc89e1f0c0c5ba4f0d89662dd2785c84b16a53c2643a8b2c9e0f26d47674f0583322c32781c5f716193c0648b8b0c9dff17d460e4efd83a6246277dc81501493be622883569def040c1a04ef58836048a779c76305f92ebe4e78bae974f131c5d34c85919e2e9e1f08ba69c2331943e3866505d610ac3af80150a2a122c5864dd198f637426f7ce111bdd36066478d809c9b31bc7264dcd991e37326d3cc7b1b4d36666348d989c9330547244ced98f62a745b28cec9c57325c7154ce198ca33826bdcc8f1af5368e6348da29b3b32146ce4ef1990e) (ReplayFast.packedGroup 6 0x36dc5cf90ed207a43a46868b511a6e3aac6528da11b6a32848658d0f1afe16940f58efb177e0f046b88929133234c46a380d31cee2b545468ffaa1e34224092826b0322434485780f51a62351a877cab908b534c657c8efb1c062efc1e08d1d19122b8459e8adf166e186c68a887d08ea0e5c7d28b0d1a62328c5878b1509562eec69e83311f9d43b65a88d371ae226646018a8d1a5d432e5a88d371ae2266486d8ee3091604948658c03151a34ba865cbcb1bc636246e381eb1df6380c86c90cd215d3aae5a890e91a6e36846b88d0d1bee2afc65090c11d56343c7548ee29d57388c6db8bbf078232245cf8ae115be35fc84485a5024a09ac0c881eb1e0a434477d8fb51c06349c85780f513b202146a38fcf171e31744378c4f0c5638ba860ca8d16a234dc7118db71ae226645cf90c11d5635c44cc8ffd17ce4332755d0af0bd6122c8688c031ff943065a88d371ae226646868df7173e349c7018efb03d616946bf8d0f1faa436c0fa8f4118063ff2754c5ed21c140f685790eb8bd6122c8684ee3973e3f5486d81f51e8143a68529049173e361c6b690e91b0e3b8c59f90eb1dc6322c59f8de3173e2c3c0fa8b15024a40f46c390a52092349c54a8b93125239da81ece031df607ac2d28dc7207a3bec0f585a5148e42948248d6d1b0e32247168c0312962764042907f1c7e2eec0438d3b1d5232448608efb03d6169471689991d5619fc8654eab96722cdc2558ea4a18313ac6e28d7f21823aac69582f7150a3f1472650eb948e436c6938d0f1c063bec0f585a51afd43a682585eb0322122c52390db1a1e388c8448db721a235fc60185a503d63bec7018d2716da2dc46cd8999151a3ff2873c42721cb306479550e398062a3469750e1979628e478a500b97ce3c52755ce2d2182432e7fe8a851afe34aa771cd871dc607ac77d8e0321962c1c5238d26a1973b8c0f58efb1c06361c85290491ada291c6938b6d16e2432c6cd4f839c06361c33483c1148e349c7118db716da2d0485290491ada32245cf8b3d166e2b6c86880f513b202146a38fcf1afa345423a83971f0634c47558bbb0582402a865cee303d63bec7018d87148e349c7118db721b242948248d6d173e432c6c4826b21a22f2c86650cb93322dc45b690caa1bf2dc45b690dd1b413b8e6c385a521b2380c77d85a51df236dc6c38c89173e2b8459e8adf166e359c771812504d6434407a90ab1a2a2c3423a4ee38b4a361c5cf8ee3161e07d458a90c520793b8e6b38d87148e323c6448b3915c22cf456f8b371e023de469d81e1072e3b8c68a8121215614fc83f84ab1d4943768698ca4a1b72e7c86b8caaa1b343645838a471a4d43665cf8cab1afe343c86bca411a8543566be8dc521a72afc65050d19e82433e5208fd0a19b28e44bd8f14a197432c7fd8fff14de2f9c4bd8f14a19724a44cc8a3912f63c5473b8bf117ce2b547fe8ca114e2423c64e50c999423272863cab90a7940f681e8f40a18b291c6b38c89167a2cdc07a89d9215638fc68a90c3977634c41cb4ea996722cdc75484831d3d430659c8b370cfe219c75450bf9c121f3c7fe50bd996e3a926a6cd4d1fc142ee2d28d2719eb33d40f550b99a1e3f5285bcae1199a2b6c5d3cdf91426285c50c8ba6a16b004482950b3916a42b2858cfd51afe343a857cb4b20a142b669d8fa716722cdc56d8dbf18473a7c16d8c229bcb343c77d8de51afd42ae5e190a9948e349a825c5b9214a2d2c82550a79512103c29e50a5948e390250acf8914c62d8429486051429428e2898f10a0932d445a59048a1432a6c681509f96ca01bc7ed4eab967a2ce4755509d8a722014775509b960a2c0c79a50999b6a16e284bcdf70b7142565448a8d211234aa849c31307ca3baa848c9c900ba38d47c3508f8cb23caa846cd6919ad411e5419046a1170e247fa50899b1235fa5d4cb071ef932a67168ca917523cd2742cc151d09421e7e98943175942163348a9b1c86340c68685b8a1070b846504cbb98a208c4598830115f22dcc6668dd51762202c5758a03002a3cf46628cbb16b23f8265dcc65168a2cfc5b28af9060232ec4175081846223347a08e12a0ff354c70186691a4e0f046b38d1d1a793b4e6c68eed1da610ec18c8f5b19053b4e6c68eed08763b4a658ccb11fc133de29c88b505223a9468a87ad16012e2e5c580110a2633da5e2cbc5171541f66b68d38a0f7380c6f081131aa5413e60c904ea0f31f040fe90779a8e354a83acc031d2141ce0c68ff6a0e3408c03f8e0ea0df2ae478f506d8022351a835cc5315c941a65208da8a0cf417c5d650659dea29047e850639426285c830c9c91fbd417e5208d429c8338147208e0320bb3bec6b3505b9102406282cc9bf0cf21e1a82bc5ed19cd415660d9018a0a728dc5ea8f109b3713ac6cd50519536365a827ceed1b3a10ec641504d99ae3412825ca9b194d412669c8a9b1a112e4e5c98d6ca08f26fc6eb5045973201bc29c8ebaa0872e7c79e504195f62bf4710503f95862b0456ecdc51afa2da46504e139c262b74336868102b12b7656c8add172d40f66888fd4a0772d245b28cd8a0731b7400a8f6f176e372c3f38e20a06f11a425e8edb1782388281acc4b1fc92e4e5618ac109d62e4a819caf90d4e2ec26d7cc7b113e36ba6abcc7b184e355a6eacb3118de37526f5cb65153a)) (q (ReplayFast.packedGroup 6 0x430e0c8848b2112343c86d50c1948e43a486090c3215a343c8718d0f1482290c8628ae1199a3f4477a8df921f607ac2d28d7ea15b43a47ea8ef52159438e5838ef99a4e35fc880ce032202169287dcefb1c0643c4475904aa15b290c6668ae102ee37e2861d0c1214a41246b68de51482290c52390e9190232248628de3173e2b8459e8b37199a430c86d8fd11a1e3bd48658df9146242b477d90fb1c06362486c50ad83d6359c6e38d27121643445e58f151916094483f90ad10fa34543aa8bc2a1872c1c3de8cf59a4e33d46e351019df607aa860cde51482290c8748c81191243144f38ae116a22cf459b8ccd1b0e343469b8bbf1ae20f0468e90c11b0e34346f28a4121d243148808d0f1afe42242d287bd03d63f448618ef8a20337945218de315c233347ea90db1dea1ef46fc8dc7220207aa860d0af11ba02a48608d0f1afe42242d281eb1df634f470190e3161e2c542b590ad10fa021c5dd8fcf0d5e23bc4ec8b8f1a8e3d0c62e8df91d7a28c45eb8f14a1c743145708ccd1fa23bd44758df8a18343a45218ae1199a3f5477a88eb1bf13be677a90b69bcb37940f585a51df2291c8608d671a4e43a487190ed2096440c85290491ada32042a58de11a8a343c8658999219a2f9c7fe8a7f1a5935166448b391676436c7718b0f162a2c444ec8ee71c7e093c6a28bba9bcb291c86090e321da412c85290491ada3bec7018d2716da2dc46cd8999219a2f9c5468ffca1db430488190f121da380c6f28ee2a1c7440c85290491ada122c87590db1a1e432c4cc90e2a183440c8608d86a1d743148758b9ea207290c8748ae1199a440c81e910703d6169485c8df92216291c88190e9220e359c69381eb0b4a42e4884907f148633345708df9190232240838de11f02436c6bf8d0ea21723ac8254f8196722cec59b8adb162a2c447c05109948643a45708ccd04a237e285ccef51afe42e2883d0a5209235b45208a43148e43145708ccd1df6380c6938b0716da2dc47e88d9b1dea37e4882c1cf201540f68818a43148e43a46408c8916722b845a88b3b199a34dc8788d711c061c2409e8efb03d616946bf8d0f1faa436c77a90fd162a2c446fc8a8b1462094483f90f90f8e32fc7738de111f63b3287cce2d16722cdc7528e9f1356324487c510396a2361c69b8d7121d2440c85780a9201642dc77a90f51fa943ce69e81eaa01726645458a3120163ff2881cd872206361c6868bbf078234745a88d371ae229048748c81191243144f38b3d166e3bec70190f31a1a2efc1e08d1d16a234dc6b8813d1c46290452190e9190232248628b3915c22b7c59b8ccd112a436c7e88f011dea34ec6fc8a8b04a234f47528e9f1356324481e50f3a1fa3f445878b1521e62c4458a8b0f1df6380c6c38d0d177e0f048748c81191243144f38b391676441412890e8a20b42dc7a1837f1f9e2eec0438e4b1dce077c6c150f39a7a42b443e808717763f3c88090b71e86203c8798d46a20707ac2d28d7f1a1e3f5486d889521f944066c38d0d177e0f048748c89184543fe64585391e2a2f4c6a350fd96a234dc6b8899914862e7c5708ccd1dea3d046fc8c0315163ff281ed03d1a2535de6bb8d14a1f73bec7018c8112160e3c5238d27167e2d047758587215a094483f50c3977e0f0468e8c8119122b8456f87bd12163c0485682511a79308e5888b151df634746408b3916762cdc56d825111d6041c69e90af1b063e0644a8ee702ea093c7c08d4918463a9287ccd2b207b30047fc50e9a1d240f487b8a41218a3bd47ea8fd11a1e2c1c6bf8bbf0b4a0f040f58d1d1df6380c87c8b51218a290477a8fd1160e291c77d8e031a4e361c69b8bbf07822c5458789e71912430c77d8e03218a290477a8fd1160e2efc1e090a5209235b47ea8d0f21962c5458789e719122cf459b88951e861e3c1bf8d471f9e2eec3178cb521e5430e857894b0a7e0cc43148f431a8e3f3c5c790c31c4943e669e90f921d243145208ef51fa22c1c85290491ada3f5468790cb042e2efc58a8b0f13ce40f464488951e862f2c6018ee512663f3c5dd90b3010d43e68628a411dea3f445838a471a4e3f5481e90f5215d43de85290491ada2e7c5a890b7151628c475587090df627146b890cb1f1a34dc6878fd521b643dc7a0889520963ff45f3897b1ea143de7c68c031ff943d685290491ada343c8658999173a42948248d6d1a1e432c5f390cca1e7345464590e09a632e6c74b50f19bee343469350c59c4636da81ed03d218a343c0f585a51afd40f681e90c51a1e422487490a5209235b468790cb21e242dc71187091d562a04696503d948e3bec70190c51a4e2c1c7118db7214a41248748d6d1a1e432c3848a411fa23bd485b8eab150234b2878ce231b6e279c77a8a411fa215ac3de8f43215e2f2c8664e698de603ba733ce6714de39a2865d0a520922d446b88b931a6e35fc6c385a503d63bec7018d2716da2dc46cd50c5a1d2378c5cf8b51148e3f5486d8ef5160e2c3c58a90b7146243148748fd51dea42dc3848a8f1d5543166b88d371b0e349c7018efb03d6371c2b587bd1e82412c5e590c519163d444e28a8f1d5728c473a50e9a1d22d4469b8e231b6e34345df83c11bee2e7c7558ca52196343c6bf85a503d63bec7018d2721e243a46fb8d0d2196343c6bf85a503d63bec7018d271c46) (ReplayFast.packedGroup 6 0x373c6968fd4a1db2ae42f68d3f98223caa83cd10f1b0e2d448578d0d177e0f0469b8da11ae237945cf8b3b166e441483c8e67207a2ccc7c08b8f189e1bbc1748e271a8e003477d8fa503d633242d28ca51afe3aa4886cd0f21ed443e716910f215e44341808d8716a234dc6d08d711bca378c5cf8d3f1df607ac2d28d7f1a1e3f5486d8e671b8e2ccc61f8ca5157e3aa46508f41090243b2887cd3f1df607ac2d28d7f1be1399e51c8a8313323ff47fd8be701fe3c547338ca0a21b361c5a88d371ae21c2469f91099df607ac2d290b91d5742dc54781771d5534fe5a88d871a6e35c48828a39215e34345df83c11bca2b8459e8adf166e34fc87f8d4711a6345423a810d196a2c343808eb709022dd4885cc611a6941e65a88d871a6e35c488290af0e1234345df83c1173e41e464490af1b0e34345df83c11a3a2d4469b8d71042e1c2486289e70dde07f41db8b8f1b9e3f546878d7f0b4a07ac69e910b1e862f2c6058e90a0f3351c77d81eb0b4a42e46bf91032216343c0e790791faa43847a0510ba16e09448814dcf973e3d045e58dcea1db43b47274d3f96a234dc6b89105147234345df83c11bca2cf459b90ff1a7e351a883c2a9047a437281ecc89215e361c6868bbf07822d4469b8d71042e378c5cf90891b8e343c0f58fd51df6351c37781fd171e3d046058bcb1d2134fe7578d3f1a2935167578d35115d441651c9104a20742dc5408eab216d43065a88d871a6e35c44cc8da114fe43047fd8b8f01fe0aa465050ed999e3ad27c0cab916a2361c69b8d7110722a0c82c4e8b8e723a2a765cc151572109c7954f85923a3672511c91d1cfd331e5c18eb49beb1f041868dd0a1d736841f684d121b9373e6058e90952b28cc1288e749d1f42cc2c38eae9d172d446c38d371ae220e40778aa10a7934c66988ea09fff34ec7524f83823e3b9a861ca8d218133d66258e269dc735fc2d281eb1df6380c6938b6d16e243226f2cde51dc62f2c67a90a5209235b48658217218643a47c190cd2096064483a90d899eb3b8c8618f83148e37946f18b511a1e436c2458cf51ffe291c8618d0f21b63b8c6f18f8319ea2f2c6f2821720e93ffe6b88d372096300c5e58a4112f628e478c8e531ea23e347ff895909bd3ffe04983a10e822c3c7ff8e791d163a3c56a854b152a27dc8004a95991a2a541164ee3a1863e0c7718d0f1b9e436485290491ada43ac874904b2196266471190cd17ce3ff453f8d2ca0bb42a46c1905ca187430c5a88d871a6e35c46fa8bcb219937d68618d8716a234dc6b889291b423e0c6f28ee31a1e373c844897b1d1629c64cc90cd17e22f9c7fe8fff14e22b54847d08f1be9373e8628b9f024a09ac86850c39b0e2d4469b8d71042e3e0c6f290af21d6430c5e58c031b9d399e2f68db4a1bf437c77c50f79faa3d02854d0a91bc12c3e53f8c031ff93e0e7c18b9f16a2291c5878b071a4e380c77d81eb0b4a42e46bf90b71a1e3f5487b87bd0ad63d0473388eb209634dc6b881cf21c1399e5238f83161e2c1c6938e031df607ac2d290b9216e2e7c6bf8d0f1faa43dc2b58f4117961ef451c8de51c5a2d447338d711a6e412c4bd8f51138a3aac5408df09ccf29145218709042e3aac7338dfb198e288a87bcb0f148e3e0c5838d271c063bec0f585a51afe343c7ea90b9216e2c4458a8a391bca2e7c59c8b3b21b243dc5458c8111d6041c1288de120fe3b9c0ba824f1f0a35247658e031df607ac2d28d7f14722d4444a904b1a6e35c409e90f9220a2f12765cecb1e823e045e58c03076e3a445e187410eaa3d42882cbd30eaa3c52587ca411f0643148529049173e32ac7e88d431dea343c85b8d6d21d2432c5878a41173e32ac6a190c51fa23bd485b90f71a1e42948248d6d220a432a587d0d9161e23ac825890b21a2073c8704b0f94822e7c6558d431a1e42948248d6d21961c245478eaa9447288c1054c2398ba04347da8e96a1f7123c6c650d99bc636246e381eb1df6436470150e9a1e244046bf4f839f0643a46c38b511a6e35c48628b9f21f642dc47590af18461ef448590d1039e4382611cf8321d243ec85b88eb215e09446c38d0d177e0f0468e8b511a6e35c46f18b9f1b8e42240f58d0f1df634f47ea90db184622541db8f411a8e1d5487050fb94822d446c38d371ae243144f38ef521723f446c487bd0ad642bc7a190ad979643327c1cf831b0e2d4469b8d710e122a3c7554f83948243a46c390c513ce42dc77a90b91fa236243de856b215e3d0c5a88d371ae22f2c8664d4d9a9a363a87ecbcd21eb28dc85150e99b0e2d4469b8d7121d242bc4bd900b216e3bd487a8fd4a1d343a46c38b511a6e35c44cc8de5218a279c44a90fd1faa343c6bf85a503d63e0c7a190f7216e2a2c8608b8f1b0e34345df83c11a3a42b27c1cd8716a234dc6b88217179641d2856cc2304a2346a874cd871a1a2efc1e08b511a6e35c44cc90c5173e32ac5708adf14823f446a18f791dea43f46878397216e35fc5458a310b4a43040f58b8f1df638946a38bd30eaa3c52860cc051ff937966f18a471bca43048748cf5215a43046f290c2a15b42948248d6d21b6343c86590ad21d243046f28a47218a2e7c77d8e0321b2349c8788d89167e412c1358f831d524342856c1eb0b4a35fa67acb07024a33d2874d0c11bca43a486185d3215d)))) (q (q (q (ReplayFast.packedGroup 6 0x320488a8739221e21b482e8b4f189619fc7138dc11762374436e8101197e3dd45af8dfca27b344c6038a8919e144ee18687c115f23742665cb331c9e0c346655133a14a41246b691332196343c86d513991e63e3c0774cc78cb230447a94e2f9b7e331c7175137981e3c7a89acc071512103c7fc51339072436c7118d2d157244b2898ca8901423fe2897c67f1b1d44b654189bf01dd2ff66388bfd1779447e4468fe6a20730243a18ff89bc744548678de3220623ac85b50cf9dea433c7ea8a4721c6343a85dc0851d21440e88a9103160e42ec85b8de3214a41246b68e2d1466447c384869f0df627145c990cb1f1e25ec7a88bf11be22a0455c8f8d2259447e88a91031df238b4687911f1be144b67a98d94a2572f44289912997923c6a847d08f171d440e85290491ada436c8818e231a59417633483c120b9440e86d8d0f21961c248814f8d877a03ba6f1d1151bc63e3458390bb02ee42da7c6d0cf216e05dc6f14dbf96722d3c59b8b4b1a763eb474f8dbf05b63b6259ec4d11e7d378e6f190a5209235b48928b51167a3e346f14b3d9ae234dc8258b3d22170fb46e7c4d11b352f4e6488d4c9bc742948248d6d1bc6432c68790da991b291c8714b3da22a2c1c85d90b72196343c5188fd509d6379459e8b37191a271402d8bd322423eec8558dcf1a2a043465a87011d5e3adc46984812216366a646d0cb1a1e38b488f8df09b9f322437781fd1b9e37127c6d1151df21c247168d0f223e37c2525ca4b21c5378e38490cf216e2a3c5198e74a19f43148678ef4a23b44746a35103a18a29046f191029d7b30647a950e59ae243946524bd3a22a322c29c8f5117a642aa87cc7ed1bb9399e59f8b411dd1449688a90d9214a41247168d6d224a399c892911521b226645468ffd17ce4332733c4eb1726432c68790db12f62c1c7338c810802443c6f88a391a1e3f5485290491ada44545cf8b3d166e29fc85482f709463e5c7e28f5117e22f5c5e98bcb224e42ac7a08c9d18c2227c87c8cb71d79399e4bd90a5209235b48658d0f1faa2e4c2758e2d1cce2c1c4bd8a39222a2e7c59e8b3709463e347cb8f510c722fc45eb8bd3179639dc73c90ab1e8232341638c891c7e0c248938bbb193a18bc6308cb51d79399e8548df09dc7394c04950a9947229fc7fe8ffb17d22f9c07f8e531e2e3654893cabd1e5d292652490e2a24b42948248d6d222a436459c8b511676449464091271ae2432c69b8d0f20963f5486d8ef5160e21b40bb90a9216e257408f8ee702ea1cdc65c8cc3222a1ce488790cb1a1e3f5477a8177216e2ae451c84eb190237945cf8b3b166e073c57c8cc91dc2327418690571e8244645e58eab9f1a3c62893d127222a43645468ab9133242948248d6d1d56343c5238ffd1ff6415c07f8ee29d5744548928739221e21b486c8a8d0e1232045a88fd521b63aac5838ef9215225747339105222a2c1c855813d1bca2e7c59c8b3b023e0edc7738dcd049e322c6a490e121f23d02733d04b1a6e399c6d05127a24e388c6965127a22a38b486d8ef91be1449685290491ada445486c8e2d224a20e488a90d9151a2ae40778aa10a7944968658df1147242948248d6d151a2ae4891912505ee3f244df80eea24b28e42758a8d22323fec5f380ff1e3235cc2f68b691939415e2f68a3917d22f9c82b8f18a2472a346068f8d1f1e44647fd80ef17ca21ec7c84ef9960e3be2890c75517a63d4277cca471df1359659c8b371ac942ee85c8a472175447e7ea8ef5220544761db8dcca23712ac6a65119951a3ff288bc67f1ba129c659c8b37116a35963e08ea4a21f291c83f50c3950a3004697511596a2361c69b9115218643745c7910f1ae220e46d085d3218236d46c28ca0a1bb368431585bd21b9423e8608ca4a187443c2e9910f207a430a88ad10f0ba644547118d2d16a2361c69b9115211e2e3c7168d6503d616946bf8df0a11f423c5388b33222a388c6f28c4f1c4e1b5465a8d2d221e2d446c38d371ae234345df83c1173e38b47ea897b220a43847a08e251a8e3bec0f585a51afe37c2538d115221e2d446c38d371b4235c47168df114e24222861ce2d218642246f8508fa22a2d446c38d371ae21c247118d2d1d573f5477a8eaaa1872ae46c3910f16a234dc6d08d711072266454690c31ffa03bc5f48ad3211d35965a88d871a6e35c488790c1194a3bec6868bbf078234744948b9f1faa43344bd9105179639e46a38f410c52359469e4a71925225ec5388e76a2132e7c4a5853f22123d0288ad03d221d444e6308ca30c363e94807511198b24072884ce251a8d41e67258dfca07b2d446c38d371ae220e42e98a83157226fc07750ff9aca351a861cb511b0e34dc6b889991ff5378e7e88ef4a183196455e90c0a21f2d446c38d371ae2266471690af221e43ac6f19107171e430c8448df0a20f441c6d050c198223caa6f1cb511b0e34dc857910f21d6378c8608dc703d63bec6868bbf078235c459e8b37147244147c090ff207a351c5c78d15055208f45ba810ca21f42bc6c38d0d177e0f045a88d371ae238b48879079220a44248888b511b0e34dc6b886ef171e43b46528c611b7944466a38efb03d616946bf8df0a213361c5a88d371ae21c248848b511b0e34dc6b89079220a443c64490af042e34345df83c11c46351c37781fd171e) (ReplayFast.packedGroup 6 0x465c8d18d9b1ad2291466b8d051fa632ac5d690631c6e2e5c87e917520fe384c57c85ad0956469423490e11fae2cc46698e5921aa00546058cc51b3620e44cc8ab9150643b464e8ca1077a1e1c70f8c91233633fa8d2ce031df645328d1cd6d0761468667f90871d5236d28cfcb31024a312c6e0519d8d8a34da8cdcc4b15c943866b48af9179a28dc09e8e311e2233f43c490e118d6250c7708cff03862ccc62185cb197a379a8ccce031df645328bacbcd0e1228cc5409174a32f37dc6868d271c063bec6b48cd71a0a3f4c8cb8baca2eb3c444f9861f1ce9465e6fb8d0d1a4e380c77d8a1f19be35a466b8d051fa632ac8318b971c6e29145b38ac718ae2dac8cb8a83146e05dc8ba87090c3e39d28cbce1315f245d487e907f0b5a12ac8a68469232e2f6455c8a3715062a4478f8839027a2f346038ff71e220e544f980eea32f3f5c6138b3119b239628c9cd9b107213a48c9519590121c6c5188e74a32726fc672518d97f646328c8c18d0ab640228c7c455222146364828e00a18b2a048625125950232042729124a31713fc2ad9008a313302c772ce9112663b928c3cb7116da366c8c2ce051c762dcc6b68d38a3070e247fa5181997a37028bfc669078234745238d2716122c2c71b906322fa34842d25063a0c6286466e517d9956291c5208d7f1a4e343c5838d42a2f713146d38d79208545e65b38f08a2ef291c6938cdb174145be625916ea2cf04948b34cb395f212ac2d687ad1dbe32cc752517589d6327a8b9c9dd15ca33cc7794d7589d635d2839ca7d180e41ca8b7d16f206945c67f2916f85b628fa8b6c4ab189619fc6ea516b978633de1db8cf6a2d32d9c44d4a3b9d223b944998a3aa2cf312c6ee51659d7621047605163827a3fe28aec26b22ba3b6a8b0caf9060217ac5d8515f95f209ac8ac915d9bbe31348adc00d1bcd45662558bb0a2af2d943068e5ca2ab35a4826d04d175945365208d692299454e27f803b2011451e5ea9146a2a332ac826d04d1fa5453e4668baaa29b336c6d4514b97aa0d547884b6196c22d7479c514993923212750cc2503fa3a828a3c3551e9d43163d990c4a0632fe48185145827a3c447fc8c7719223a9a89fcbd5227d450e75a82df1d6d45066b882891b1a30545c7513f86aa3d3c09d8cf0a1f3314487c5063a0c633725e0c1f50e2e30d45e08edaa14b35a45228e131956335c6828fd29c27418c7094fd19ad2335a862c2bf1cc940e681c9115218a29047e88ef520db187c85b4a238f1e288a81cd039219e42dc5cf8cab20da40e486790b71466429482490db1a1e35b48658a8f02ee1c24670506d9a862ae40bb8d0f214a41246b690cb10722a3c0778aa10a79414e0089052961b1b946268d0f214a41246b690cb107214f464889a10076443c68989ab1fc140e681c8a3316a2361c69b8d710e1234345df83c11c4644548628b9f19562b8456f8177161a40e46c38b5102ee2a3c5198d371ae21c246704b0d9fa2350c7a08d0f1afe16940f58efb161a290c5228a5108ea34b47c08dc9171e082c712906d1e2140e685b8ef5218a29047e84de59cca1ecc82e51259b0640ce3d98e6496bf30245c74dfd935635326c7c91d0a7e39fa6f1c7af22672aec80c5115a22a44cc77c8de31c5a34ac01d8e2d1bc634ac5cf8d0f1b1e3f547a08bcb147237c45418a4715723934459813b1f2a3d442da85ed039e37f26f1cde315f244545af910f206644cc583912516662cd46f28b51184e312c33f903917612d7e89991151df21ce46c78ab9173e38b46878a471faa3d0451c8bcb1be22a0c5af8de315f240cc8998b07224a2ccc59a8de516a2309c625913f1c5a37c45418de315f22e7c8998d0f1b1e3f547a08bcb14721ce455c9033160e449459990a5209235b488a8de512ba2c6c82e8de70de600347d291411c5a37c454188391bad450627589a108b625148908f51215617b46518c9ca27f40e476f4b5f9a5644d420788b302763e547a885b50bda37f670d8d94a073280c0e18cd9197a2d9c6e08f3e9b1f40cc89991251bc62ccc88a8de5169e2b6c5a58c4d15f2363c89991151df237948928de3226640cc57c8c4d160e2ccc85290491ada44547168df1150628e481c8d2b1bfa20e44a2807d09d6448470490ab220630946e2812b1c4a21f423a8ddf1a2e2d7c76f4dfd9c5a40e469587391572429a6c7d10f061a37445d8865f0dba00540e18f6f1a923e7c65e8d8f1bce3b642e58dcb1ba92d7e58b8eb2a07337948928de3226640cc57c8c4d160e2ccc85290491ada2cd488a8b51184e1fb481c8bb1184a070c66c90ab197a2d9c8828dc11b3540e65a78adb207140b67d78a63205940e63f68dd520722ec2819cde3222a40cc255910ea06744548198ef9226540ce7168df1206625ec51c8a47157232046f191150d4e41743798b5f0c4225147c78fc91ea218e473b8bf10f023cb46ca4b5f9506375a819ce2d1be2378c88a8b5115060c04353904b20ba34dc3798d711072375a7bac7ed1fc144ee6c59010a0ab2aec82a5133a22a44cc86d8d0f21d244ec2e9904aa27b345c6d1513ba14a41246b690db1a1e432c09e91151c4644cc64091251bc62ccc6f290c5173e1ce4887913b21a244f488a913310da417439c910f224a378c5998de50cfe3dd40068ddf20653dd66f18af91bca378c8928b332266)) (q (ReplayFast.packedGroup 6 0x2d1459f8a37166a2ccc8e38a0323b2330c6958a7d14f633643dd8ab9185231dc8eb8d089d93371c4a18d4ea377380c77d914c9f7338247dd8fb9141e301c8dd4caf995e379a6a7ca7f15722c3c17b84a31f923d442f681cf1f1a353a853cab90e72429a8afcab91512103c8538e0b1ff12ba638b87c11d5a161c2528ddf1a2e3b8457491c0a3c72be48f150e195f22ccc6268b3516e62db438b90e122be12ac8ac8ccb187a30b436e81c3197240ec6d28f711f6e3c2c7f68067113619ec3cf8ec8a37b46f471851e59f2a16d407751e3a18a47645758edaa38708c42d68d2b238634f25cdcb9b2021470e2898bcd146e29f46038f4f238547865238d2716122c2c8efd063172d477672c91b3802a32e46628ceb030246ca89fcbcd146e44fa6bccc8913b235e43d68fcea3b7309c6938b45167e38145018015198633148ed903b16ca30c43dd8b5915c9476e5e68a371a120dbc5e451d998962cd461386dd002a40ec6628dbb10163f9253dca3714f62d94684836f23af11ec6f74e959cb63a5271dcc03150a3fda83ed07d1c7547566628015238d474e1898ea4a3a32ae42e980eea39f473c50151af989646ba8e7cb6119b140363728cc5201a3ce26aecb491771471e57c8bb0a2e305e46229170a18b312c6138b33206a375466288d323423c228e6c2f71f8a33c28e5cb330b5a312c8b6915902f21b740e18f71197a3fb46f351c9a39219a41e08d1d1a4245348e58a451df6380c33483c11a3a34842d2917d1c2647145408bd11472473412885131e9e3f0c4e289b30932431473a8db314aa2ae426551cd9502291c77d8e031a4e2c2c58486690782347469085a522fa418c5cb8b4516862d0459f917717a228e469e8157239a31ac1f1871b1b8e461c62681770f82471c4e290331cca360c631811313a63b9c6ae8eaca39b2a0489451cb8b4a35fc5208df11b5147268a68efb22fe380a8e3d1ab238e351c89ed13d08e9471e8d58f4f1a8e31dc44f8d14a38b291470186690782347469085a522fa384c6bf8d0f20ce2a0430f9128a38704ec67851c182ae1f04728512997a228e48948e75138a3d3c3c48f50a37f04ec8c551bd9e9e04ea894cbd11472073c4f99128947740c451d51bb9c6228ea8dcc8b50f82242c75651b78f823ab26cfcefb1a8e34746cf8d3ca36b301c6784d79885a3a8c6bc91b3804e3c2a8d8cd631b862b940138fb0a35f379c00689f91ac6370c57280271f4529de09a82f7204629da8d6ccd719f546ae51b801117aa3d3a819ca81020e40ca6d6cdad1d4946a65728027177136be6b49150a27f144c5e451a79ad245428d1cf392343298c80651978e1228e478a88271ce9327e6fb8d0d1a4e380c77d8d6919ae33ec64f91971bee34346938e031df646846b48cd71a0a3f4c6558a4519be418c6ba91a31c2607d450f8b9708d21c5c57c8b6f234e327c8cb8df71a1a349c7018efb234235a466b8d051fa632ac5228cdf20c635d48d18e1303ea287c5cb87171c6e2a4441c8999027a28dc5ec8b6f16d231a453e8d37227e2ccc67f8c0115723c7c6da85ed21da3fd48728b8f133a21ec5e18c551c0203bc648840f190236bc83f513f83ea380c77d8a1f19be35a466b8d051fa632ac8318b9708d21c5c57c8e3717a235d41448b6f178232246da85ed227e34dc62a90ed171d44fe81b8c25178600446ce51a79fae309c6288b3121f240dc76d880b1872469636e903b1b75468e6fb8d0d1a4e380c77d8a1f172e12f48d18cfa993f37dc6868d271c063bec8a6519d989a37028d0cdf71a1a349c7018efb1ad2335c67d8df71a1a349c7018efb143e337c6b48cd71a0a3f4c65590631c6e28dc5ec8b97148a35d48cb91a1097a468c7098af90e2e11a40fa919d14f22cc45998fd719fe300464f8c2520a62f0a64fca911aea20e44cc8e1f1fea32841c48c9f19fa2af46238f1f1c4221ec3fd80ef1bbe3204770519da342465c6fb8d0d1a4e380c77d8d6919ae34147e98cab148a35d466f9063143e2e5c25e91a31c2607d4234871715f238dc5e8883905123b6c5e08a03002a32245db8cc5233a37dc6868d271c063bec50f8cdf1ad2335c6828fd31956418c5cb91a1148a465c6ba84bd2346384c23481f50e2e2be476d81c3197a00545db8bc11912280c71b8bd1146e29f48d291a719122f4451b8df71a1a349c59a8c4d1c4230f489f51a799fe469c6ba8999188e33f41c48ff4a34f388461e8c39227d46767eb8c2718a23dd47108c91187230945b08bc3233a34dc66c8755002229ec5b38d9d228232746698a83194241fc39c8e1aa33735d44cc8e1f194144fe6128b61178634dc3aa913f0022450432f907ea34b35a45fd8c0119fa33fc2e58d90a34737dc6868d271c063bec50f8e3717a228dc5cb87091502414c78890a3178a31dc3c489f320fe3c54732815718d61ecc7288de120f63ffe3fd84e51ffd46866fb8d0d1a4e380c77d914ca1c3313438b915f22b21b7400a8f71176e3fb433d8e20a32f465c6fb8d0d1a4e380c77d8d6919ae33ea8cccbcd146e187c78887891e29465e6fb8d0d1a4e380c77d8cdf143e465c5b78d69148a335c6828fd319562eb48318e37172e34dc6b890fd22ea41fc7098af90b5a12ac8cc846921c23f5c5988e59038632f48cf91a0a33337dc6868d272331465e6fb8d0d1a4e380c77d8cdf143e) (ReplayFast.packedGroup 6 0xbdc51d4fff80f625ec78e507b95f22cd409291cf1db545ae289801122d641fa66dd17d160a2c0c8d39063172e35a48d68cdb0e1242945408d6922ee291c51b8bd119ae3c448519053206634148cb8c6b1b5e0f8c67f8c4d20f545ee3fd816b1a7645ea83dcde1178641fc5e2907b02ae368c1488ffea3c32f347884cdb9ad245f45818b0519b647848524cdb972e418c6558cdb1fa536ce51b91ab1e9e2f0c2898c25178a3aca559cab31ce147868be91e1150235a48bb8e03146e327c5e8912914aa36cc540912907c633fc626871b18d635a466b84bd148e39045838157202e055c63d8a8122520f8c67f8c4d0e3631ac5e88a91097a13ac6b48a471c8228dc6378bc90ff605ac1918fab1a763eb465e8b3d19fa38c48de8f8b13e61bec8198e65153e41ec6318a1ca02f3f5c59790171b222c7c79188b50f8247043fd8d171ac634ec252916f23722bc48e94f23965e313471391a91aba3c8c3724db39aa609442898f991f861bac333805b206636cc55c84ca9d9328dc2898a811e263e2c8c5501782ae12f400689f91ac62edc6cc91a8967b32d4799815718f6313451b8b070b963fa459e8b49169a357445a87c119ee1a2c5e18ed923563a8c4e2903320f52cf659e8f23996a2a0483e8f3f1ae62ddc5bd8ab902ee0ef466a80ef178646ac4a24a1d943a31b42c74bc9946e2f645098d991b4639446ae8bc30cbe41f40088dc5237a2f246048c15202e3c8a8f0ca811ad244a46d78cd71a0936be7e9861f175945f68be917f1c063bec50f8cdf1c6e36bc831503194fe40c28c3c99d1c0146be59791ae995f2ccc6218caf176145f68be91870cd20f0468e8d2123c1477625591dca3c316945238d27174235fc6f8517d8cd20f0468e8d210b4a461c8be91e115b2418c7648d9f239630ac5768ba11a0a2dcc5a18b3f0e2e45dc2d28efd133232ec8f18dc714fe460c6288b31184e05e46ed86e506be33cc6628d631b4a3dc421686cd0ff646828c1cce917f2460a576ca471a4d30ae76491cb18a2367c5988c27230e19a41e08d1d1a4216948be91e122ee3bf44cc8c6b04d617ac5238dc71a4e29fc8188b3f16862dcc5d08d0519d205e46ed86e506be33cc6628d631b4a3dc421686cd0ff646827f5d0d5180a3ff28d0c015196a19ec38b8af923423fac5d98ec7185e30ac6168f391d62234c5b286831cb23cf47608aed16b61e7c2018e94a397461c33483c11a3a34842d291771ad228dc77e813d2396327c77e86690782347469091871d92367c78d85a522fa478438b91771ad2381457c84ab148e349c59f8b4116da2e845748d7f21c234ac6e3913d046a461425587171bda435432f8ced177144f653e86690782291c6938ba11a0a2d0c59f8999206233a462391052279472e69e8a471a4e2e846bf8d2b14fa428c5f38cf09bdb04f46f64f1ba2ee16944cc8c6b04d6291c6e38d27174235fc8618d2a9b3f461c8bb8d690cd20f0468e8a371dfa367c33483c11a3a34842d2918722fa3b248bb8d6923c23bf40ab8a471a4e2cfc5a18ba11a0a35fc78d8d2b18a2472c8c38669078234745088d210b4a45f47098c6b2375472e829913c9b3f34f42898bd11e2144f663d8efb1a8e44f46cf51bb950244a278dc15718f63bec09e8e3120a633a46a38d9f188e19ec612889f238b11d468b8eb09d93461c7648efd230e47148bb8d691df619a41e08d1d1a4216948be91e116da2e846bf8d0f20ce43f469e8f1b18d646ec2558af90b5a2f346bf8d05146e04f459991cb22b234ac00a81c314fa301c7188d49197a3edc8298ce9228a351c62183b70aea226c7134f1b8cd20f0468e918722ee35a477e90fd1a7a12ac69085a522fa47842d68d7f17422dcc5a18b3f13323c6c68e90fd1a7a2f3451b821714fa301c8298e911912346465b91449e3734ac8e18dc7180629fc6974ec9948e349a8e1cc2709562be42d68b351666476472c8aed15d640d41af8cf3198a10b48d08f0916ca1a0c6dd81811cb539a655c8a831cd13f361e68ee6a37f15d462e8eb8a377250c6e351c5a2ee35a48e28efaa30f380c77d914c9dfb3bf433483c11a3a34842d29187237629046d486690782347469085a51afe37c28c3d14d1df6380c8be91e09dfb45fc7018efb143e337c6d791c9a0c638da8ddd1bb15b229046d48d05148e2f4433483c11a3a34842d28a37239245346bf8cd71df6380c8be8d2720c62cfc5a08af91dfa461c65d830115d234ac83f8a7d0a2646fa8c3d1c9146e19a41e08d1d1a422f448dd8a411b52341466b914d1df6380c77e8a471a4e16946bf918712f63f345b98717146e438483f851323c634ac53e91bf9e9e46fa8f1cb33166a478a6f9ca8322a53bf65238d270bd63bf48c34fcd9b8e08d47a884a321513bf64bd8a4718d609ac7a88dc7094642a28ddc6690782347469085a5148236a48e491bb229a35fc68790671be2291c6938b731c823bf47e68df316da366c6b68d390cd20f0468e8d210b4a35fc8bb8bd1146e470c7648af90cd20f0468e8a471a4e34842d28d7f23862dcc5b68d9b1ada34e477d917717a2290451b807b12f63c7478d8f511f7244fc25184651a5634f45878b310956371c8ed8e5915d60ae481a8d8319e6152c6bc8e789d93461c7648b73148e390477e8fcd1be62db45e88a3718d606446a78dc69d933b241808af916e6))) (q (q (ReplayFast.packedGroup 6 0x46de5a08b3f236d439e55e90e696530ba47574ee39b8a305464e8427224d358660c912697972f2c51c8401129625ec7718d609937077c4608e8294532be424583011dbd37ee200894b1bf628a47414b1195722a3439c911905ee3f2429e4e5989562be48ac8b111cb145b657c812522d93e265468ffc965b1ce48af517d95f204945998b35160e45f47d78b2d1f1200340e18edf1636326c1f684d11e1d45f60928b67008a366c3ff83ed090245f464d508b97f2422a8b3c9af1e71293654391b49b5b30147fe4dff951628dc5e883e31bfd45f66678ee89bff465c7884cdb99b62dc46ff8a471a4d46ce57c84ab1dc1469659891a522b22bac8d94ba3a05a00326ffccdb1bfe380c77d8cdf1746380c77d8d6922fa46b25d1cd69139229145218ba3190945f67018efb143e337c66d91a720c62e5c8be8a111b5a384c6b48a37149a459c7018efb143e337c8d39063172e1c5c2348b330ffe45745958b2920f5459e67f90431b462f448b3871703ea11a463d8af909563b8400a8bb7186a2f148d5813b19dd459e6a985131e9e04ec6774a4d9c063bec50f8cdf19b6469c8318b9722fa28446d68e1308d235a45238a4d16de41345e6916719fe29fc66b8d051fa628ec83f91cd23ba368a821c71703ea11a45b78c271662314457c8ddd1db640dc4058a03187240ec82151dd966216b457c84ab23ba469472c880b1876280c0e19043004e455a8e6ca7f2399459e7018efb234e28446d68e13143e337c8318b971ad245f48b38cdb1c0645f477d91a7142236b470981250ffe287c66f9063172e35a45b78c9f0b7246bc6d18c070b5a04945998b35179a11a45238e41146e2dc457c84ab1ffe456465786dd140600540e18cfd1ee632d46a48cbd237a37041b7916b186640ec65351679aa6459c53e9168a2cf459c6d14dad9c063bec5408dad19b6380c77d91a71ad2332c6d1913f22fa287c66f9063172e3f4482684bd16de1ffc2b58b2f235e46746a9800d06a245fc6b18f7b15d62eaa6d6cdad19fd332e7018efb1502332c89f917d1c063bec50f8cdf19b6469c8318b971ad2327c7e8904d1d9231342b587ff097a2a047018efb1ad2291c7208a3715222f44894871b17920c8c5db8fb3197a3fa45bf8b7d1e0e1ccc5758de11d8e40cc67e8bfb19652f2663d8c4d0ad639445e48bc520a613aa764cd5317a23b22665cdad19fd47665db8f06a27f380c77d8d691fa2413450f8cdf234e418c5cb88cd1b46380c77d8d691fa2413450f8cdf234e418c5cb81571aa62f447644dad87c644a26d1ccd71fad45fe2898a3712e2378481989c517a23d3a7e8ca811c063bec63491291b5e3f44682504f884e413a8d2c4ab1662309c8ee8e59101646928bece031df6453266dccdb22fa3bec8bf8e02a2fb45f45818b0519b638dc8318d6922a1336e8be8cdb1df6380c5838a471a4d45ee8e088b50f8245ea892c157146e1c248299033224a351c6c1889f0522368c0898daca2ef414c6a34cb38df63e2c6784fc398be2eba66dcd6919b646b27ffcbd1146e3ffc03d8fbb1f863a447728c77191232cc71f4cdba2fa35a466b8cdb160a2c0c8d39063172e45dc53f8a7d19fe459c7eb517799b62be48be8d6919ae34147e98bd1160a2c0c8d39063172e11a48bb8e03149a327c89f8cdb22fa35a466b8d051fa62f445828b03234e418c5cb91771c06291c51b8a4d193e476466d917d1ad22c1458191a720c62e5c5238c9f22d241fc0928b3315f2335c6828fd308d245dc52385ad0956456436e8a03002a070c7b98bb71a923edc6578cfd199632d45e884691c8228dc71891bd1c1245ac7ff8b33146e2c1c2dc8d5d1e7e2d9c83d8c29194e2aec1b7847b1bdd332e6658baca3b333fc8e68bad23b207d425e8c0115f22f442348e410b7231ec2d684ab1dc200540e18bb7186a47046448bc500221d547dc813d051244146c6823517ee306c6538b650c1a397427f8f1c9f731d542d68af9095611a40fa8ee1002a2edc61a865f097a47046008bd11c8228dc7dc8b6b20fa08d47a884a3173941f62758c0120fa35cc6e28ab9014203fc70c4fb99c82366c7dc82351ea2128c86151d99aa6144c7898f8b231544fe7eb8c27166208c489f8b051606469c8318b9704622cc46138af91ad2335c6828bd108d2291c7208a370956396436e8a03002a473c7b98cb5176e33146a4917119fa476467f8bf9071238ec67b8bc30eaa3fcc84384bd18a2366289fcd5322ce33fc89f848b1db600546628f9f147643e46288bc1206e3dd440582e9187240ec714513f84622cc46138af919ae34147e98bd108d2291c7208a37227e07d487c8c51206e309476d817918722f0c81d8cfd0eaa2ee45fc8389046a3fca89fcbad210e300c89f82f71a5d28ee5078bad210e300c51d516784622cc46138af908d204948b3907b1db6202c5ae8b651f4600527f9ceab1fe538ee71d9087046a31448d44e3b9fe626642518d9b1ea225ec7dc51d988d22cc41188af9095639645018c27166a2d848ec4f1d992238027dccd5d20f9473e62b8b67239d30f60fa8c33187a40da8e6cc0117a22a4451b8bd9128647347dc8ff31e3a251c3c48f211e2626747c58e3aa2d32f4451b85131e263e2c8c54ccb897a31345e08ccb238240dc32f8c3d22d241ea657c1250b9632ba80bc6b31d2d28ee89f859d0bae) (ReplayFast.packedGroup 6 0x41246448d6d03d2420a7d0cd13233a384c8ee8fa11f962fc460a8d4121060e6471e889f0b82419c69288d11dc93e866448fd106c238728c9c9c91c6e418c5d3919d1a262a1c6aecc091fa204f4678514b945e34847e887c103fa38f48a58d4097572a045178fd10e1239d28eecd211fa247747e88b0721fa414c83381fd1a81477671e83b7198742d46a050839fa20d845b88b6d21052d667ff8fd1027a2e846878d2b233a302472a8e12a10738745ca8c1121053a4e585919d142e2c2466e8e3719123f4410b8d0d0b722c1c248865f1f96419c5e68c0700f63a427ffcfff1fa220e455c8e93150626fc3c34e939d2637c45d04fff9d26343466d85b91ffe41245b88b6d1ada19e486a8e931a1e2d6424886ef05d2330a7ffcfcb17422db46f88ab90ba63ffa78ec1911c4d3a4e6bf85a51a422d646448fd1107203347498f1d1a8247745d58e3d1aba35fc2d28bab0e7238f26aecce5155624747394b4585c22e525d5d04923ba336c68685b91536340c5b28e931afe16946908d1d16b232246b68fd106c22dc45b6860d175602bc5a290d51aba3f2c26991931a492d1624b8c5b1fb147768248cdb1a1a16e454d8d0316ca3a4c6bf85a51ada2dc45b68c910cf2268486a8e3d18b618348ee5019822a4062749cd0d19b635fc2d28d211fa220e42dc86a7060212ac5c68fcb1c7a41f64d0913e9e3b41246868cdb1afe16946908d1d16b232246b68fd106c216e45b88b6d1e3a41246b68b7116da41f466d8e931afe16946908d1d16b232247e880cd16162c242ba88d91c7a34942748b451f4227244d0814d0a2639ca5a2cfd11072033468685b9168a2d04057824f17562d94681819f022a33947398c9318f2088c63f8b8ca0fb357486a4f1d9f961bbc1db824121aa38f4692896b232702c45ca4d5da09235746b64e93a092343466d8d7f0b4a348468e8b59191235b47e889290b722dc45b68c7700de051c6818e3d156a416c08a90d520321bbc09588d9182e3f2c6928c9d09d2328407391931d2547768ee8baa9f7300546628f7499872c2c8ce8a171612337471b8fd11ace2c1c833905321fa2f266a08d3c96ff31447f050fb97aa004460a886321f52d665ac8d0d19b616e457c8a9b1a062dfc5e48d4119862d645e48d411fa2414c4e44cc3a0922d946b68fd110722dc45b68b45167e2c2c5848b971f42418c057919d0f76439c687860d193a35fc65085a5063e38f44d0873919c932ce544803b0f0d2f266b38bc919b634342dc8a9b1a062d645bf8b0b1a4216946bf8d0f233a285c5848cdd172e32cc69e8739157234842d28d7f17422db47ff8df0996716b46764f07992226846f58d3c96ff41246868cdb1ada3f4441c85b91ace3bec5b88b6d19020c0425586a71f962dfc69e89a1227e33946ad831f21ce43225bfcfd110722e3489f89a11c7a16946bf8fd110722e847348df0979341245b88b6d19b635b486a8b5916162c245e4904915f22dc45b68d0d19b635b486a8b591fa216e45d08b45167e2dfc4e48fd106de416a5bfcd0316ca2dfc783904916e22db46868d6d21aa3f4441c85b91966330c380874f1f6e2dc45b68b41167e3bac6bd8572996732cc7e54f078f76183455c8f071f722ae47838fd110722e846c287391c7a16946bf8df09f73328464e8ecb1a8234842d28d7f1be12f2679a8b970e02418c8ce8d0f1afe16946908d41209236dc6868d6d1fa20d842dc8b070cf238ac6ae90d11f9617ac5e44def877a1e1a6aecfd110722dc45b68cb38ba643046c290c89e0f19e47e88839137e2a0c3c34b7fa09234346b68fd1107216e45b88b6d19020c046c28fcb1942430464e4fb396622b928c9d0491c4635b45b88b6d160e01ec8338d0f1afe169471e8115232634b2571cedf15c62ec25e4cb41167e0c047564ec9a1fa419a6bbca891ff12d6654d8b58a267067c8994b599a1a336c2dc8d0316b22d0c59f806f16ca35dc5d54b5999b634342dc8b591f96340c5cc8c291fa220e45d08d0516862cfc6408af900de2d943538d1510fa11d484f8c91157244fc29e8b8d14f22a347648b3514293b265a591cca107420c64e4b598602336c68685b91a062d640378b9916862cfc68a909f10f92d6666d8d0d0b72340c5a18b3f16aa2d6468a887d1f4a2eae5a28b3f15f21eea8bfcfd1133230047c4519d99562c1c86b4fd1a0922dc45b68d9b1ad9416e55a8c1320b542f682483611072359c77d8b7316e22db45a18b3f1a2a42f443e8113059e1eb469d8fb115ce32443598d6d21aa44fc6c18d250d5e02c45ca513f8c7e332e34a8ce49cd321b473450bd96862cfc85e8d14a2d3313c3458e26994f2a0c82c4c3398b61bbc84f916b8dc63a5a709ce391c2546f665591cd1a0a3f4a85cd0b9216d3ffe8248a8316e226fc6b68d9b107203ba8d7cd511a6e16e269cca1f19be2e5c8318d6922a1364e857904b1bee364c39c907e9b2743a468790cf21b632048b68177216d45b688a8c6b169e2b6c597867f15f245b4657cbb1195e1b747b78dcaa0930ec42dc8a9b1c82412466d8d931692340a6c9ce412092336c69c8d9294332c1c6db90649fbf279c6dbce231b6d39065238e40942f285c50989c914323f7a64fca1f19be472261dcbaf0a3547767ec80aea39b335c6908dc6947728e45e890a299df2c5c7284bc58902450a710cc391c41)) (q (ReplayFast.packedGroup 6 0x420c7e54c419732427a80bcdb71a1a34847e88fff232a3e848298d41146e2c2c50c8b09142637e45cb8e131aba336c2dc8b7316862cfc5838c53202e31046db8c53146e309c7e88b43167e2c2458390fd214643445eb8bdf119a04ac8a78eb8988338f42ba88671882219c2ba84c518a62d0c59f8c25238a46fc577902910f931068688bcd1e2231dc1b78d151a0621f48d88b271fb540a66b18fe2a29f21f423a8d631a2e3ac4577867b229e40a45918c409fd7358c8b5517398a6316c8b95193945e0cb473a5195951e3f4441c81771572477455080eea3bb3f4441c8ab90a7935767118fff19b62e846ae8d2b1a2635fc8ce85a51c262a3c8ee91951c463574689919d1616285c5848cdd1c6e28ec7e851959c7a3204585919d142e2c2466e8e37145e3f443848d0d0b7239d438d88b51f9547767118b0b1aba344c8ce8a171612337471b8fff1c2628bc5d08d2b1afe16947e891dd1c462e846ae8d2b1afe16946908d1d07822c2c689919d142e2c2466e8e371ffe384c5178fd1149e42148ca8c77126a3c445ea8d40a32b388c8248b7116da35b48ca90d5174235746958d7f0b4a348468e83c1149e464c689919d210a1acc5858a171612337471b8b971fa22d0c59f8ae705de32d468a8feaa3bb38f48ee8bd11e213fae8298d40a32b388c8248d5d1a2646747ff8e131ada46546408b0b233a285c5848cdd1c6e28bc7e888390e122dc45b68a8f1b0a39d46508c9d14aa34fe55b8d3ea32b388c66d8d0d0b722a6c6818ba11aba34ac6bf85a5232a38f47f58fcb1af62c2c689919d142e2c2466e8e371ffe384c5178b971a42464c7e88217160e3c4463b90bd1616467450b8b0919ba38dc8298fd0a17b350485e815720ce302c46890ba9af7388c5858d5d1a26467450b8b0919ba38dc5cb8ba11a5635fc2d28d2123263f445838bcd17aa419c6a08157126a42f27f5d0491c462e846ae8d2b192e3ffc689919d1c26464c6b68feb1af62c2c8ce8a17161233745e88e369af7388c5858d5d1a26467450b8b0919ba38dc7ff8e13145e3f447888c771c462c2c6ae8d13233a285c5848cdd1c6e2e846958d7f0b4a34848c98fd116862cfc3808cb51a2a414c6a04feb9fa226645b88b6d16822cfc6bd8feaa32b388c5858d5d1a26467450b8b0919ba38dc7ff8e13145e3f448ee8bd11e21420e1cc8629210547767118b0b1aba344c8ce8a17161233742898e369fd73ab48448c6b15163faa6aed0491ada2dc45b68d5d1fa204f48ee8a89232a3f447498839155a0a846595195807640228eecdb723263ffc7e8813d16162c245838e371f42418c8ee8b09161638dc831919d1a1e35fc2d28d0d13923cd43808fff1f422a1c66d8fd1027a1c242dc8b41167e46547118b09161638dc831919d1a1e272462a8cdb1ffe3e84863914b177a3f4409e8e311a59465671e855b232a3fe47e58c0121121a2c75b51dd949a43426aed0d51c463ffc6ae8a8714fa384c696919c9d2728dc7498fd117ce3c42749ca891fa204f467851c598aa2d0c59f8c25238a46fa8c6ca7d23193b265a18b3f17ae2f5475c8d40a02f3f4468685b918ba316c6a08d0317aa06fc7884c3b98763a5a8bfd009155a375a75bc90b1d6d431e8ce8d0f150e34342dc803b218e3f2c345908907c645fa863cfd110721aac863514b96162c2479a851b1dfe2dcc8a58b5318b6405a8a5c79f0bb637628c9d0491ada2dc45b6919321aa452c7648db717ce3ffc66d8fd10e1234342dc8b07180e3a4c6878d7f0b4a34848ee90d105d204ac32f8fcb1a8238f463c8fa1150e46528eecd211ffe3f445858b09142e33747098e37145e3c448ee8d410aea144c71e4e939ffe336c7e88d6716162c24583919d1d26419c50b8cdd1c2604ac71b8a2f20a6428c5e44ec9a092388c5b88b6d1ada464c86a8ba11a56344c6bf85a51616467450b8b0919ba38dc6908fd1160e3b248338ee51616467450b8b0919ba38dc85a8fd09dcb35042ba90fd1c793b26585919d142e2c2466e8e371a423f4409590531a8131e68298fd0a3bb414c7e8514ba0922dc45b68d6d232643548a591dd1b6e3ffc63c8fa11d9246746878d7f0b4a34847e88b0720a635042ba812b1c7a43f486851dda092388c8a58b7116da343466d8d6d232643546448fff1fa203342dc8ba116162c246958d131afe46742d28a1719ba384c6908e3723ba3f2c4758ee51c7a15d46614c799fa204f45438ff89d933f4409e8e13150e3fe2772c5131cfd452e7118fff229641245b88b6d1a1a336c6b6919321aa16e47728fcb09223ffc2ad8e3d0b4a35fc687919d1d92384a8a5cd13233a3b247094ee5a092388c6db8b7116da35b48c990d51ffe3f4410b8b071dca3b247118fd1027a344c5438cf09dcb384c8ce8d0f1a2635fc2d28d211a3a3e842ad8e3d0aea197c3478d4121a234945ea807b1dc93e8650c8b0b161227245accba71c6d3b268248b0b233a285c5848cdd1c6e2dc45b68d6d232643547e88ba1160e3b247e8813d1ca93b266958d7f0b4a34848298d410aea04ac7648e3ca327388c7ff8a1916162c248c98e231ffe336c7e882891a1a16e45838b591afe16946908fa117ce30246058d1320ce46747098a2f22963f2c87d8d41113e428c71e4fa1a092388c6868c8916b235fc2d28d211a3a3ffc66d8d6d1fa2085c2dc8b071f42) (ReplayFast.packedGroup 6 0x2a146784e8b95723a2a60fce4121be0c346c38ef921b2443c6008b2c9c83437c1868a471c823ffc86f830d177e0f0468e8e2d16a235d469b883906c2307c6958ef91afe43ac86e85a5215e2e3c0f58d3d09d225ac3148ce515522e52720cd871df2443c886d10d157e2adc7208839214d39068248e411512156c6b68b4b09d635cc1f6862b1772371427491031c1614f2886d049151235b48868ac916da41246b685bd1b3620e48534b6da14e20e403e84eb1c12440c6e2510da0923ffc6b68b511b2a22cc8818add0c5616f40b85131981244c260fcb511a6e43745af50dfa09236dc5cf90df1666307c8868ef916da343c6b690e9219604f45b88c07160d2db6824910d1df2437c5cf8b511faa3d046038a4f16da43748964b6d9a6e2dc48258d6d027a442a60fd0491ffe44546358b9f15b641fc713800d1f4e307c5b6813d197a22bc0068ddf1b7e3e745448cf11ffe301c52390b1180e3edc88a8c6b09223ad47178b1d145138be6db90d1173d3ede8578e23173e3d047ea903d1a5942c66938e031df607ac2d290b09f3b388c10b8cbd115e27e468f8f9d1c8e003488a8c6b1c5a2e7c56d8d2b1a263be47ea8f411afe293c2d290af03d6124477d8eb51f6e38bc2408b89170607bc7628c2f18ce2ff2762cfff1c06445463584911d6a2efc1e08b9f195638bc24081ef18ba350c7e78d4714ae203c5e78ec49f6f3ffc0068fa50daa2d4459d8b3719923cfa6dfcfff1c4604f47d28bbf07822e7c7168b5116762cdc6df8fb71a56344c77c8fd51b0e3d0469b8d7f149e2e3c2d290af03d60edc77d8d4719923b2c6524b6d89d635d46c38d6d1df2432c01d8d0f1faa3d046038a4f16e2412c7e288b716da12441db8dc51c5642aa5b6d0491aea35b48658d0f149e412c88a8c6b1c4e32f4457800d1bbe3ad486d8d75149e412c58e8a28a21b388c86f8b9f16a2361c6ba8d37027a43ac86e90af1f6e344c87b50df9c4638b45cf90df20922e7c544910d1e823f546878d6d219604f48448c0119e1437e6958d131faa3d046869088a36b41246b690cb027a43648748c0116e14436544910d027a46d2886cd751b0e343486c50f7949e43da858cb9f21623d027dbd0491ada2e7c5a88b5f1a6e2dc47db8c0722192d7e5af912c9f6f3ffc6c38b71181240fc6938e031df607ac2d28d7ea0ff388c8248b9f16a22fd4627907f20923ffc6278bf5186e44546358e2d16a23edc8248c43189e2fd461b911516a235b4865813d16e234dc5c78bbd21be36d455b8c1116d9437e7ff90491ada432c1b08bbf078244545da90df1b422e3c6bf8ca10b4a2afc4bb81eb194a3bec57c8dbd16ce42bc889809f1d0a351a7dbcd2b148e293c544912d1a6e361c5b8803b209635b4693813d027638247e284eb00fa22dc6e28fb7156e30447158ec30a7a1e1c7a990ab1912075c40f8c8b1b9a38fc1d38de09f6f41246b68dbd193941fe7a08fd51a1e344c8968d6d1a6e432c09e8b709fa32ae43c3512d9ae204f48988b8e96db29547954b719b0e3be401d8d76949f01ec88a4d0d9286445277cce231c5a34ac6898ef921b52c1e64690d09fff388c7ff911518d62c1c86d8d0d1b0e40e459c8b37149e2dc45b6912d19023f4464887390ba600ec83f904b1a2619fc72d8b311a9a02ec69d8c5318963edc2c385731ccd3f467118db7160e3ffc5cf8fd121a240e486d8e4d1a262cc48968c81222a31ac6868d87149e1ce42e9907f20962be46fa4fd1a092388c5838fff2072436c7268d13166244b46408d0d1b0e19a41e08d6d222a31ac7e883611ace3bec5278b7116da2d0459f807b209646dc86c8c4b0e7241fc33f8d4d10ce4354715911ca36f3ffc4a191149c9b36dc7ff8b9f1fa204f45838e4d225a32046868fff222a31ac6c38b072072293c39c85d320fe412c18691b71ade29c2726d0d11512393282ac9ff20a944b67118ab9160e3ffc86d8fd1107244b46964fff9ffe46542d28d7f1a1e46747098d071aba371c54583e31616285c5848cdd225238da5d0ca8b145e1c248f089f31ce935767ff91950b4a35fc687919d1c262c2c50b8b0919ba38dc7e88b071aba46648334d5d9aba2c2c8ca85a51afe343c8ce8a17161233745cb88cd165e3ffc7098d0d19b616e45d091950b4a35fc687919d1ffe05dc7094ba1974231ac38d8fcb151e405c0068d6316fe32448ee4ba1961646542d28d7f1a1e467450b8b0919ba38dc7ff8e1317422eac6f85017a0923ffc8ca85a51afe343c8ce8e13151e35745978d6d16e22db48b490d50cf2477250cc90b22d13e863068baea32b41246db8fff232a3e8451b8b0b14322c245098df9172e384c6868d211aba309c66d8d6d1fa216e45b88b6d160e414c6a0901721aa2f5c8248db716e22db46868cdb1ada405c86a8d211fa23ffc8ca8fa120a635047098d1d042e16e45838b43076e227c2e08fcb21a2349403d8bcd23112d0e6db8d5d161628645848fff232a3e845098df9172e34847e890531a8228dc7098b43167e2c1c5ef8d0d19b634847e88fff232a3e848298d411aba16e45a18b3f18ee0dbc68a8d0310fa009c5cc909e97bf3c445e690d118a22f7c6ae8b731ac6370c7d8802718812f7e43e82911a292f5e71e851321fa428c8688bf117ae2f7c5f38c51119a420c6f18d031732453c7645083a09234346b685b903fa))))) (q (q (q (ReplayFast.packedGroup 6 0x44547a18bb38e3642da636cbc51e1d30b66168eb29bcb2ce459b8e9f190213946f24c2d985a31b45d94e0b9c16361c8478301215e12ac61f86a71aea20e46408bbf078238b455c853d151234ac6bf85a503d63bec89f8d829c17382c8478c811df246d45f48c09180e457c6ba813d10722a242558c3f20122ae4556845aa2bf457c2ad84ab221d457e86c915f1902307a8afd15f1ada2ccc88a8c6b173e13ac82490cb1b8a343c7ea8f410956443c8868e4f0daa32d471290ab1572234c2d98d8f091e444402b8ce71939457e180904aa36b423c8da8ef9211e32048af51b58956443a705d08f1aa238b486f8d2b150a3004705908f1c5a437c6958fd118023204063915f221d437e6a88dd1060242ba686cb9f1faa34347a05163a21e35b42ad91632195382e8258d75027a33c2847d08f1c163be486f8b9f15f246d47ea8d511a1a3d0486d8cef027a38246ba807d20963594853910e99df382c77c803b211e382c77c8a8518023fe26b2d11518d62b8456f8d650f823844677842c9ba3291c6938e031df607ac2d28d7ea36b423c7058ef918ea46d46874e0b973e423c7e88d131a1a3f547a08c751c1642bc86f911518d62ce45708adf166e2be46e88c91187e396c3e08b2c9ba3423c6c38a8d1fa238b46ba883915721e1c4df8d289fa3361c5a88d371b422a346ba8839027a300401d8e011fa236d455b8aad0f0d3f465468d7513323fd441c8ca115a63f42847ce2d211e34ac8448b3316a23be46c38d371c5a437c88a8c6b1a522be47c0903d17622e3c85781c3197a45a2596c42d1c22436c677cd1719dd423e5448e2d211e35d409e8b2d166642248a98df0965b3744596508f965a361c86c8b331ba3437c88a8c6b16722d3c59b8b4b15f245646e880151a923e7c72d84971db12cb661f8b2d15722a246ba813d201220e48478739155a116a596cd87221e43645968739183d2cb659990df222a31ac824910d165a41fc713800d1bbe2be45d84b2d9b0e2a245968e40983f2a2409e900910722ae4556845aa11f2efc1e08d1d1a7a07ac84750df98ca445471690df18d20c3460f8b3317723b5486f830d187e442439c8e6b1802457a884cbbf07823474716910f1a7a361c0f58d750b4a04f46bf91089dab3b546c484871afe3e2c61f8e6b143637c2735ce2d1cd634a2884d1031a5530fe5df83c11a3a38b44d08d3d03d616946bf803b1a552ee67058bb9080230fc600915e97732efc1e08d1d173e443c69e8d8703d635d409e91511772371a61fce2d21b236246bf903d1be1382e7168d2b1aa2422260fcc1f21be0c345df83c11a3a44546358e2d16a2382c6958d131df23f546c38d751a6e35fc06685a503d63bec69e8e03187e44246c38d75019a18a41cc8401194544265c78c551aa2422472786d513f20d4465a8d1f221238946a38401123a414c6c78e7d162e324425d8fcf00a2376474b886f235d30fe7058ef91b0e2d4469b8c1f187e382c5df83c11a3a437c1868e2d1a5635fc2d281eb1a7a26846948bbf078238b46958ef91b0e35fc2d281eb1df6437c60f8d13215e462c6a382e91c0634741868d3d1aea033488a8c6b173e32ac48e9053162e0e343f18a571d02350c0be8fcf061215945dd8eb4987f2e3c8578b511b0e34dc6ba9115187e29546998ca4a35f31647be4d8f8802363a6a8c235222934ce6088abd1e552eee6998bbaa3170ba462a911518d630947128475196a345c3808eb31d6a2c6486d4e6b9df2437c5df83c11a3a0c347168d2b1b0e35fc2d281eb1a7a35d441c8a83137e375a611cc551846389252bca5914ae39aa705cc1f21be0c345df83c11a3a382c6c3918b1a7a07ac01d908f8b4a35fc6ba813d1c5a286c6f84c9b9512174c55c853c943729f427f9008a31738b48c5855b1b0e35d409e91031436326c6f84ca39d0639fc3f18513162d326e57c8d871aea03345df83c1222a31ac5a88b3b166e35fc84485a51c9e07ac00686d506a232f477d8ddf1f4a32d44578edf1936361c6ba80cd16a234dc5df83c10802363c6a38ca31c4a423a64dd0af19923df486d848112ba28ec8a18d83162e322464d4a1b9a5a462e6c38d75027a29f48c54b17948a290c1054c6d98da4022705d0df061a443c60f8a891c162cb47204ed594823b52596cb2d1ada432c68790491a4e44546358e4f001a27e46ef8bb715721ce46268a43148a156c88a8c6b15f23b7c86d8b1712ba294482e86f308b6251403e8db31c12464450d4b2d965a4362720cd6d1c16432c7204b2d98022cb27ffcfff1aa246bc84c91371ae141967ff91ae9b6f36dc8324e239c462c3284bcb65210942ae7ff90aaa1a336dc8684b919ffe19a45c890971f95390e7ff8e42a0932e4c8244f439fbe3d0a780cfff1e013de67ff8f789a27388c6894f039ffe3c0a5bacfff16e93c367ff8f0c9e1f3ffc7874f7d9ffe3df279fcfff1e7d3c167ff8f049e6f3ffc79b4b6d9ffe3542694ce231a5134b67118d2c9adb35b48244d279ffe349a708cfff1c212efe7ff8bbe9c172a242ad813d201220e45568dd6a14728dc851510398022a147fc4e419be238b260fcfff183e390486f830d177e0f0468e8e2d212a440c7ff8b9f22a235d441c899916a234dc5df83c11a3a429c8878d3d03d62d7c6e3910718022e7485751039a563be46bf85a503d63a2c69e4bb99802) (q (ReplayFast.packedGroup 6 0x36f645780451dd134d688a8c6b16ce316422a8d351b7a22bc594906c9dbf292c88a8c6b16722cec4468edf1496314c5df83c11a3a44546358587094a083c7258d8b1a3e39245c08b871bb23fa424890f29dbf3ba48a183ad05d2436c8368b3112ba3b7c6608ee6a1e743cc6e34df7973e454477d8d5303d637dc6e34e4996722cec7244db59aea268455c8839137e116a7dccd931c5a2f4c6f890df16a234dc6d08d751072292c88a8c6b21b22cbc8758cf51bee00348878e4b0e723ee2724c88d18fd3ee655c8b39167639a4077905d19260ef463f888d1941364e7168bd31be23f5486f8ab91aea20e4525911518d62e7c81e90d9165e312c6c98bb3149e174c57c8f410a7a1fb46488fb91761364e86f8e2d17a637c481e90d9157235d441c8a4b1b2639245258c4b165e38b45e98df115722d4469b8da11aea20e486d916d20da26ac6a68c9110ce386c5c78ca121da36d2724d10f134226fc22d503da07a42ba5e9cfd521be2ae45cf8d751072292c5df83c11a3a37446bf90890b4a2cbc62581eb1f4a42bc5d98a4f0ba63d04745853d0fda2f4c69e4fa59df6292c5978b3516a234dc6138bbf0782347488a8c6b16762cdc56d90eb19ea003436a8cbd1b16377c7d28fa9115e37dc69e8e4915f23b7c664902d1e7e01147748b1d223d39266ba828916a234dc5df83c1222a40e48368a4903fa0ba45288a551a8e39245c74df7949644546358b2f19ea362c86d916d1b0241b286fca4b177e0f0468e911518d638b454690df1bee0f8c88a4df796a234dc6d08a8d157235d441c82891bee2efc1e08d1d1cd226fc07791d10f0e32040e789f30e7232448cd8d7513322d4469b8a4b177e0f0468e8b691b6a43947958be917ee30447fa8b8f0712314c6e98d0f21d235fc5de90af0b4a042488381eb1d323bec69e8fb51b06351c24888af2139466e650919b157e2fa45fa8be7180630146528dd31da62e3c62c8d0f21d235fc85785a5220e36f40f590b71df634f487f8f42a1bf34b46f88d51236a343486f8dd11afe2cc457c8e8b215e16946fa90f2a13b223484e4dd39496445463591b51a1a2cc457c8f750fda374a538ca4b135629c288bca4b166244546359116a20340fc6bf8d272201292e5258d871df2382c86790b7150e2ae40bb803b21e220e422d8f8b155a4022878cf8b1496361c77c803b21e2382c86790b7150e457c8878d6d207244546358e2d1a0a13ac82490cb1b8a349c6878e03176646d48368efb2096436462a865f03d61a2c2d28b7117f633a42e591629f17382c5258d87219e42dc0bb8ab91df200ec5438a611f1622cc09d8e0900fa016c22d8a451522383c7328473204543c65258d871df2382c86790b7150e07a48788e0900fa2ae40bb853ca1e3292c6c38ef903d2302470590cf216e2a1c7fc4a4ba2be382c81c8e2d1a0a2d446fb8d751a6e04f452590f11c163f448578bb31496326c68950f1a19e3be488790f121c642dc7018d0f150e3bec8da906d03d643642d28ff918122fec67485cb189a44546358b8f21ba197c8b1cc4713f23fa285cc07b222936262478e8c993735d441c8c9a9fa3292c6ba883916a234dc7058e2d1fa243ac6c490b9157242548594fd19fa22d4469b8da1149635d441c8e0b20722efc1e08e2d22c63f445258d7506c22d4469b8bbf078230fc6bf85a503d63bec7018e9f191212441db84d3171e351c7e78c09182a02c47434e9f9d3e3f447058e8ea2c734ac6898d7f1faa46d483685a51dea42240f590b7189a458c77d8a81157205dc70d845b1942324c37984811b72360c00689d320f142ce0bb853c9d1f40e488a8c6b16a222d474790b308aa161c5e28f0c9d3f30fc7e887c116a234dc6d08a4b1aea04f470590391d3e1f0445a8a491b16440c8448c4d1b713a7e6508abf1d3e3292623cc47185930fe5258e2d187e37c274fc8b5222a31ac59c8b4f166e2d2c5b384551d5e161c3808d3b1f5a444476c8e9e949344546358b51094a3ad4757848108aa3c3a7e8ca4b22be2efc1e08d1d1c5a34f40f585a51afe34ac61f8df09497457c5df83c11a3a292c7e88efb03d616946bf8e2d007634aa525cd3d03d616946bf8a4a9fa337dc7058e031a4e3f445258d7f1b1242bc5d9803b1a253f467e88df71c06349c7058a491bee380c693919119222d4469b8d75177e0f043e0803b22c62c5c7c08b8f184645da524d0af176600ec6894fd19c1641b401d8d129b132d4469b8e0b21d636248da8fd11a25292e716803b1a552ace11a9114a32335d43848f8b1c1600ec6898fd51dea42dc0bb8dc922c734a47164f8b94a644528afd1151c1629448af8ef9219e42dc54382511466156c7c5915f1df2382c86790b722c6156c5488a45150e09445198a61232222cc09d8e091f2a016c1df8e651b92289c8118e710542383a8c8ce2d232237c27c5cb170a263c4c7a78f8b06422acc8045163a2be3be470590cf216e2a1c1288a3318f640e48b18a4b149235b45f390cb0ab6428c384813d2012082c5128e64a0db44545cf8fd51dea41b47a0515f9d16382c716915f1faa3bd485b8a81150e34a28afcd1314fa34b28dad1151faa3bd41f190b698db0ba48a18b191ca136062528c4d222a31ac5a888b50f8236046364c3f9b0e35d409e8a1a985b391c5db8c2c976744547ea8ef5176530b63f38c2ca11f) (ReplayFast.packedGroup 6 0x437c6c38e2d21b6291c6878d271c063bec0f585a51afd38b686f8d871c5a2a0c55c8caf209635b45258c27222a31ac59c86dd06a21f1c8678b3115f20c04668912f14522ec44ae87ed20ba21b43798ab308b6343c41c8d0d1b36467c86c50cf96721f1c86f8d871c5a2ae4657904b219e42dc547817720da29c488789a115c2201482e90af0de6374437d4ae1a1be361c5218a45219e42dc657904b167205dc51986571ada292c5708b3b166e2b6c87b8b25164e2cbc3dd90d90a7246d48558d0f1a5a432c3848dc920a6321287bca4b20da314486f8d87219e42dc59c8351195e412c6b6911518d643dc41c83e31b9e436287bd0df20da2ce41af90f71f3d37467c7845a9c5b38b46e88df09b9f33d46e08dcea0db437c6c3906d191a343a59cd0df195e412c6c390cf1ada2ce459d8cbf1ede2d2c5a889a1221e22d48ac90b720da2a3c51981771a1e34b486587091cca40cc6318f8320b92d4681390df1b0e3dbc5a58cbf195e412c8678d6d1496309c88a8c6b15c22d446668adb22fa3dbc86f8d8718ca41b46468d0ea2fb2e9c57c830119a22ea4240917d21be361c59c8b3b0e7221b4887905d12ba3f328bed17d107237d455c8a8d1a1a116c69690df195e412c6c38c930de6392482e4df5a1b22cd46fa8cf5001a32f46de8faea2b3437c657904b1b0e268488788b5149644546358af9225e19fc2168cb922b145f61808a4b184e2d44865917d1a1e2eca813ca63204d2d2e8678a4b222a2cc459790b707c643627b7ccbf1ede2ae486f8caf2096361c8678d6d14962ce459d8b4b14f22cc459790b721b205dc8da8d0f1a5a432c384883918fe28cc5258c5121be32bc8258d8718de2d3c59b8adb1922268488788b50f8226ac6f28d57085a372c68b87e71b3131fe22d8c930de631fc82e4b4b9ede437c6c38a43195e412c8678d6d169642dc0bb8dfd219e3dbc5a590b71496445463583e321b237d467a800d13f232f46c58d631f5a2edc4578a491b0231b40ec8a451466292c62890cf222a31ac7168ae115b620e44a285b52092432c7c98d271be229446e48db3190937f67cf8c911342443c45a8dfc9f3f437c6c390cf216e05dc5478ab90a7931fe402811f18fd37d65a884d107da2ea25a5ca4b18a244546358b4f15b62d2c57c83010fda37d48b08dd5002a377c6e58bb7198a3e7c2c387e716fe31b472889131c5137f65258c511bf92ace6b690cb107203ba897cd87149632444d0912f221d43de6c38a4b1922268487b8b7e9767343486c4caf9ada32bc5d98d0f219620e452590df1b0e2acc86c8c4b165e2cd488a90cf216e0c9454790b9211e2ae47118d2d1736361c5258c271922268488789ab1a9a2dfc0ad88d3198a468a87bc9ab221d32be65790f7195e437c6c38d5121b2431469690daa1ef34b487b4cafa1be361c65790df1b0e2e7c6b690cb21be446c6c3910f10722a0c4df8dd6973f32345cf4caf9a1e436c87b8d51218a436258dc2b31d19431659a8a4b0fda31445988c27222a31ac57c90c511a62c6c83d50c5a22a31ac59a8a4b218a2cc45a78adb195d2c6e8168b1b22b5446e86f911b14961fb46288af91ada432c1b08b311b0e44546358ae115be12ac8ac8d4d222e280c4338c89113e44048558c151d86301486c916d1e6d446e52587ed18a22cc46c38c911342446c8874b9b937e116a524c4a51496314488a8c6b16a2450c524848116320e2c4698f0f17363aca636ca4b222a31ac5a78b4b16fe31b47144b9fa22a2e7c03d90d0a1ef43dc5cf4f81980a3fd2874c2e91d692f4e4d58b7ea1bf2d4469b8a4b184e445463590df17a6343c69690e921123e0481e8b35165e43ac67a8b8f001a1b541a88cbd115e40e4525911518d6437c5e98d0f21122cbc69690e9207a2d4469b90eb19ea32f44578d7f0b4a07ac77d8d8b1f022e3c5418bbf078234744698b67008a3ba47578f0f111a12446c18d3d10da36d281cd02d15f20eb40ad903922223ba42408ba897a7437c5a88d371496309c88a8c6b1c5a2f4c0ad88d31f4a3a2c7ea8ef517a63e9418090b7100a22d483e88d302b6320486f8b9f22a235d43848b511a6e292c6138bbf0782347488a8c6b215e3e045c791071b6a34f40f58dc7166a2cbc5d14e8b9be2422459a8b2f21d62e8e5d18cf4a15f28cc819905c9f4b41f45e988d302b6320486f8ab916a234dc6d08d751072292c613911518d638b47d2907d17a62efc1e08d1d1ba235fc85785a5176607ac2558e8a9f4b37c481e90d9166a2cbc625902d001a37047c68ca09d173a2c69e507d97a63f5477a8d7510722efc1e08d1d1c5a2b846668adb151e2a0c5d38df1060212ac3538dd11afe42bc2d281eb1df634f483e8d8297a73f5477a90df173e292c613911518d638b45708b51199a2b6c5e98a79151e2a0c5d38df115f237446bf90890b4a312c0f58fa5215e293c7a087ed17621b740e191cf23023df25e9cfd51dea437c5a88d371b422e7c8a88a4b184e2efc1e08d1d222a31ac7168ae1199a2b6c5e98df11b263ee47c08b8f220e34d46528abf19422ca40bb886d0e722e9c6fb8b3115f2360c76f888d10ce34f40f58dc7166a45a40068cbd1b7a40b2594cb511a6e36846c98e2d17a637c47dc8f81171e441c69a8ca5157e328486f8ab9173e45446ba8839177e0f047458e690a7a37dc6c18c911dbd))) (q (q (ReplayFast.packedGroup 6 0x384a6eec8b30276418e8118e0e949b242c50890db149a419a852c11f1d69417e7ea8f41175a472482f4d23948e436c8328d230b492b462c387011bbe471a7e2d0df2399471e86f909b0b5a11a47708b25238d44662459068a0a3414466d4bb5976a2a6c7214a11a1ae384a53bcb031a23344486b4c9fa1be35a48a88c9ea143428466d4ac99592366c6b64f919ff62b4c6068f9105ee128c5228fc9157203bc0e7885d14ee2fb47a84f9195a630346978a451f21405669590db1fa62c145818cab23bd3c5e5828b0323bd2afe55f8b6b19493e4655c8be714723e448118621202a3c5a7c8ca3915722f9c5f28f911f363c642da9015839e03ba529cc0d027638243e78a4514a640545088a8d157244645f28a391c1d325e4bd8f18942328446488e09192e01f45468ab9063e1e1a508d0df19b604f48258d711a6e08d47e589431c12291452990151ada325c5648d9b209241941e08d1d1a4216946bf8a111f8a22dc3e784eb027630346938dc5180a28e45468ab91fea383c5688bef0cf23a726a2ce9d172a2fdc6448d449a4f349c62c8b67047a1154888851b1d2e0ba45d68df11fa547568ea8ae494a704f42758d6d192e38243e78d871b8a03fc53f807d1c3e422c7fd8bf51806294c64883bd15721e1a529d0df19b604f46b88d6d192e2b246cd904b1a6e08d47e5823d07c6294c5218c6b18b2412483283c11a3a34842d28d7f1a1e3f545088feb160a2c0c8528f41210e384c8318d051a562cc45cb8ce921022b9423481790dca358c6628ddd0dc600545958e97238e18f480e50a5a1be2c0c582813d1ae2412482590650782347409d82e91d2e1b8c0038c1d1a2e272425e8c3523823acc8528d3d184a3bec8a38d469fd7436c86b90671c260ba47f58f74992f04f482488b31b2a17b464b4f699afe34146958ce91eea04246b186e31bb136b67e98a179956384a64bc13d209222cc6ca8c971b5a285a64bce090f9e3e5455b8cb32231285e70487cf027a41244598d95142e29fc51e8f95224d28f65f48ff49b5b336c86f813d1ae235b46b98dad209634dc11a8fcb0552294c5288a41142228f482490650782347469085a51afe349c64b8a1714fe22cc6ca8fc50096382403e8f691ece3d6c09d8c0d064e0e248128f2117de2fdc60b8acb1832340c7078bc710f639a43c38dd7200632445518aa51a1630cc7778d4717863bec6a987f51bd63402790cf951e4204ea6d6ca1714fe04f482488b31b2a35b470487cf09d63e5409d8c0d1b8a422c6028c111b5a40945288a551e433d545398f2e942f28f409e9049116636546b68fcf1f8a22dc704807d09d63e5450b8f211b8a3b8c6028c11217e449c64581cf1c3a358426a8e9d155233926b0ccdb027a35c4824904b20ca0f0477d8d471a6e38746b08d1d1f8a22dc0258d3d1da20a4464386431d3a32444408d0316ca2e6472e8609021a356270ecfc5116e38726b0cfc5116e322470e4f21a1be04f46b89049209641941e08d1d1a4216946bf8f21195637c47e94f21a1be04f46b89049209641941e08d1d1a4216946bf8f21146e37c453a4f219e42284451e8d271ac132ce5f48f2e9ac3336c50b8efb027a35c482488b31b2a2af47048a45202a35b46b9904b1a6e41941e08f95027630345468e0f1ac22fbc5ed8d47217e340c7e589dd055230ca790ca111b5529d68e490689a4f31546298bad1a563f4a50bd0df1ad246b251ec9431c121f3c6019118a17f2af47ca86591e5d28465228cdb027a35c48258d37180238243e78a11217e3f2c51e8e1f1f9d42fe6008a85046a42fa51eca3d142e04f46938a1118022a145308e0900fa1f3c09d8c0d18ea3ff47fa8a752116294480f8f5515963c8443d8cb2a3932c1458191c8947b336c86f813d1ae22a6c693904b1422412483283c11a3a34842d28d7f1a1e3f5469b8d03147a27246008a851c121f3c65591511ad23bec5208d43160a2c0c60e887d1ffa29444a18f41148638243e7908b1802298409e8d712092412c83283c11ada13ac09d8c0d203e3d546088c191b8a351c1748c252089412e6b68b6b16de366a508ca851c12405409d8c0d14c22ae451c8e0e947b28f45088a8514c238246069015146e2ae47904a3d827a28f47e784eb1ada32746008a8514c2382403e87cf0276303463a8ab71fea29d4707887b1965428669b90a09f9f2da46b98d6c947b300470487cf1c3d30f656090c11ae241925a3cac11586432281fcb8f207e41925a6ccdb169a2d1c6818e43176a34da706c60d1fb529d653a8a6f1c1940de0fa8717206d386663a8e18a09f2b04827503b985240ea70dca831c352c8638b8b2118793dd66288b311ee9452671a9148a037298c80d5025947a4092641ca9719052f1e54b8bc69a6f34dc2dc4bc39f9e2f0a83dcb3320f537765988ddc978311a45e0515d96664572895ca3722553e365418f8ca0b32a0c82c4f1d96663c725a2c679168932be2078d76a3272a3c8c94ba18b622e828a9ca8322a5415e55e9056a0170f8c8055061980e33c2845ca7f211535862138d6099eb2cbc67a51e1945e4782890ca39224140d659790349c7338e48304e038e363c5286bd0d719552e965b690850b722d245d24d2789d632746b650db948235fc6958da8994f2adc6534cdba1be336a716c9f91a3e3a5a6c3cc051c3d3e162138f84a1bf) (ReplayFast.packedGroup 6 0x25ec51c8a411522174c55c83bd0f0e01f47e086211eca3d844a28fd31b5232ac8e48a0f17a22ce47a882e1168a0b5431486af1cc615544ce8f4f1d361d7472f9004959f385c5288acf1ced386e5f782e11d392dee6b88fcf157238641de8f6707823474690904b1a6e2dec70d8e33047a1e1c8e68dc7237a3f2c7c78d05209a29d45e68a3700f6325a70dcd0d1f9e2ae470c8d8916f631647b383c11a3a34842d28d7f1a1e3f5477a8a451c3634347e78ab91c3236245bd8c59225e334478983bd1572412c6b88d371912124458d8fcb1df6174c89c8d69193e4134510807b1d213c4e60d8e9699a344bc62c8ab91ae23f3c8258d3719a2314c60d8e9709222c6c7e58efb0ba63e346b48c9f128a413451b8bcd1e9d33468978c591f9e3d9c1e08d1d1fae335c8e68d69189e3bec6688b631636183461d4cd19ae2412c8504e1ba11a2f848488e971d3232243c9912b193e290c77d8d3d2292391439c84bb1c363344741512b98b22f848488e9719123f3c8958f131f9e2ae47b383c11a3a34f439c85131c3601f47de8e7e9e2733fc5978ae51ac6003467a8ff116264532895cab91ece0f0468e8acb1a7a1ce42898e1b00fa3ef473f509197c23f3c7b383c11a3a42448958f131596144c69e4f1395723f3c7b383c11a3a28dc8958acb1a7a3b8c39c8bcd1e2542460038d8b0dc63e9c6b1851b157235c47b383c11a3a34842d28d7f1a1e412c69b89c9193e417c8488ca91a7a341439c91cd1c362cbc67a807d1fc231ac7dd8fbd184237ec78e8fcaa2571b8c6b1851b17c231647b383c11a3a2b945938b2f1662407467f91cd237a384c6458d3d1a0a36bc895508d95723d9c1e08d1d1a4216946bf90151a563f5c4e48fd319ae28dc5d68d69179a34f439c85131e27386c7c78f129b133d9c1e08d1d189e314c8e68fd6983744bc6b8904b0a363e848504cdb8a3644bc8258d711f42428258dcab91ece0f048258d711a6e322424885750d1e3f2c6a38e450ba63e3424780e71f922c6a897d04b1ae244ba5bdcd711f9e2ae470c8d0d1ece0f0468e904b16f641b466d8be11fae47348978e4e99b734345bd906d18aa31647e78ab91c323d9c1e08d1d19b6315462c865f1d2e146c7e18d712096428266dccdb157235c47e78f67078234748258d3719ae35a477d8d3d0e72386c4a28fc90566306c64482e900a204ac7e58e451a8e039c6c44cdb9a0a3f5c7e98cab14ea340c67f8d3d0e72386c03e85b51f7a464c7098f751ac61b8c66d8e969c9f3d9c1e08d1d1a4216946bf8d2b19323f5c66b8d691fa632ac80a89c9157234f439c8e1b00fa16d47de91931c262ccc72789f9176e42347b383c11a3a34f439c8cdaa11b30d486d4cdb9912336a8c9cf93146e464c5288f989a072cbc64c8e4f001a1b546b18ae5195132662b58c9899b73d9c1e08d1d1cfe34f260dd06d18aa31647b383c1209635c469b8e970a362d9c82e83130c3630ec6a3902f1836408270cc0ff1c3141b662a8c591ae23d9c1e08d1d1a4216946bf904b18ee41b466d90df18ee315462c8f67078234746b8904b1a6e0dbc2898d0316c62e2c61d8be10d663f5c69e908ca0db272464f90151df62f848368c7718aa31647b383c1209635c469b819f123a40bc6a38b63216d41b669e865f13563a5c3718d6316fe2c9c61d90a0a16f04ac61d514da1be453269cd0df1a71469686f91a4a37b437c8de51cda1be47328d3d0df234d470e86f91c2a363437c8d8519fa1be45328aad0df22a9426e86f909aa123437c8484d979b2e336a7e5cfcb19b5348686f8d209e17437c7854dbba1be36ea79ed0df1e792d4e86f8b529dff437c77f502f9a06336a60ed0df183938f686f8e3c9e6b437c79a4d69a1be35a267fd0df19fd2e2e7b383c10cbe04ac5c54b7ba1be34347e783bd15723d9c1e08d1d1c662dec3c3894500fa16d47cb8e1f19fe47348de8efb1a0a3f5c53a8cdb146e2f8462c8f670782412c6b88d372356351c09590d91a060dbc8178bf11f3143666128c4100de21f475d4d0d9a1a01f47048ff89a1b3f3c1de8ab90f0d2ace6828f1720d141765b3901ca217442c6b64a4b8ab6292a897c6b3214136c660286791fea36c43c35115a1be3d9c1e08d1d1a4216946bf8d2b222a292a668cf8f00ad3f0e5b3860d1f85433e66d8d711f9e3d9c1e0904b1a6e433c5fb8c151826351c681893516c62eba867cf551d3a25dc8124b3997b2251451a8e0e9cc31e047305115a1be3d9c1e08d1d1a4216946bf8d051a56335c2ad8d3d1ad1292e5298c011ff1411611e91109ab312f48e04e5d8cf23712643cf1720d135866038a7d1ff13876704807d0f0d3cee6148f3a9c6735b431585bd1b353e865b28c5b1f412f868258d7113ba428279dc6d519c62bfe57d8aff1e753d667ac8bff209200d42108e9d17c230447198d94a17f2ad460987871d3a3f0403e4a3187c629fc7c98a311cd93b8e86f8f670782347469085a51afe343c7ea90671e823c5a680d0df1f0e3d9c1e08d1d1a4216946bf8d0f14213bbe8258d711a17009c85050038abe45226ebd0df1ece0f0468e8d210b4a35fc6878fd51dea384c5088a77174f2c145d38b969597437c50f8cdf234e477a790c9bf19c93e1e86f8b0516063e1a881ca5322053d9e8258f669eb72f4411a90cc9ecf35c48249064a28f3f4c6558bad2332)) (q (ReplayFast.packedGroup 6 0x32c67b383c11a3a314c6b78d3d1aa635a456591a71b06335c70982b91a0a08c488c8b3119623b726b7cc531d9e124466d8e969d473b3c7b383c11a3a34842d28d7f1a563f5c80a8fd319ae32ac6b48e131df634f42d691191b061244089888d1d4635bc75a5127957229fc4df87869d9f35b4154823d1b354556174904b1ae23a5c62d90a0a22b3d9c1e08d1d05d2124488a8d3d22a93dee4a284a314fe294c6b88f670782347469085a51afe343c8258d371ada13ac84590a91f96386c4a183e31ef63fd470f8c731f9e35cc64e8ecf1ef6294452a83e31286290c53f8c0d1ece0f0468e8d210b4a35fc6878d6d09d647646e28c11224e2f745f98bd914c2272482f909b1bae40545018b310fda4582767d0691422419c6538dc505520ba47678f670782347469085a518de2f847b44ecf99e2436a8ecc48114a229541f189431ece0f0468e8d210b4a47646828cd719d235a47678c4917c23bec08482a9157a3d9c1e08d1d1a4216946bf8d0f1efe3a646ec8bf718ba0ba42488ce71a8e417c69e81a9125a2b3a8eccc6b1fa6421c65582e91c263c5c25e91d89d9f0aa424083e3128631ac63a8f670782347469085a51afe343c7ea81091d9e34146958cd71ad22c6c7b383c11a3a0ba43f38f871bae292c69e912f1ab22aec6ec4b1ba22a3d0469e8e130922031c5688eb49d9f31ac7e9908719560ba43f38e1323b23c5a7c3d1d91f0e426c252816b1d9e3ad417d8e509d9f1a2476751d988d2476461a4f7b94a229541f1894318d629047b383c11a3a34842d28d6d09d62fa45fa8c05180237147bd84eb1ada30146e28c0117ea0f8c4a18c6b14fe3d9c1e08d1d1a4216946bf8d0f1f9e316411e8ab91cd2433c1de878701de32446408feb1c32341466b8d691df634f46c18b1b023e3a5c7da8eb49ef7366c64e8abd19ce06a44968ec71fa636a48438cab09020ba47098f1708d230d482184bd11be3f5c7bd89c719d13b1e1548f670782347469085a51afe343c6828d2b19ae33a45f08d6902123b1c3718d631efe28447ba90669d8f3bec7b383c11a3a34842d28d7f1a1e3a646ec8c5d05d212446a3905f159e34f27bfc9c716062c143718007183a3dfc0bc8ec6959f0d548274ec7873a3b1a7dacfb5115d38662758d6d180a37145fa8fd3210e32ac1748e131e2e3a5c61a8abb9a2e001a6d6cd2b1b59386e53f8d6d09d63ff47fd905701fe3f3c64e50a9a09225ec11a90a8a19f1ce44d08f209d0726840a68e829f8f26847e38e829ce7268455c814d1ada13ac750802501623f3c64e8c11172a22dc3838fc71ea61e247394aab8a260e647e48fc71ce20e645558ce49d433a845a28739116e3f246c24ea18e720e641708d8500fa16d47e08e171d42272451b85131f313a8639c8d8500fa3f047048a451826188481185b5128a412c6b88d370c523f2c55c8ac907323d9c1e08d1d1a4216946bf8acb1df63a8480a90cf156630346028a8d1c3628e47cd4e079ece0f0468e8d211b8e46b2750c399151230248034c1395920e648258d711a6e2ae46f7894500fa304c7e0902f168a2d8c7504def950637ba750d04b1ae234dc3148fcb08c23224564839918f63d9c1e08d1d1a4216946bf8a831a1a30246028bff1d4234ac7eb908d19ae33a48e68d692216381c77d4c139576304a559cf67078234748e691bd1565381e1e08d4718c230940b58e0720d1445663d8f67078234746908bad209a3f4c88a8dc698c3318442b901ca3273d9c1e08d1d1a4216946bf8d0f232534366b88fcf18ae3d9c1e08d1d1a4216946bf904b1a6e35b42758ab9077a343470c8b7b1b8a1e1c4a2807d0b6a3f048e48fcb159e28546b88fcf09d635b45bd8dc5159e412c69b91c91f962ae470c8d0d188635c47e784eb1ada2dec6e2904b1a6e47247e58ab9077a1e1c03e8fc11c1238646868f670782347469085a51afe343c52082e1217e2e5474e902f19122fdc60a8b631a8e215c49a8deb239a442c6a2901303221ef47ec8eef1499351688588b51a8937ae6828fd71fa636a47778cab1bd63c5a621cefb1ad22b2c67f8cfd1b46442c6218b2f2362003467a87bd229928565a28ea11a563f5c7e98cd7239a32ac6b4910b1df634f42308c131c72351c8178e1316ce2be430d8c6118522ccc50a90109d432ae47e783bd0f0e16d47b383c11a3a34847a88ea115723f3c1de87870b6a3e4c4a28f67078234748678d3d1ad2469c5658cfd22162b5c56c81791ef2272451b910b1ece0f0411891ab1c26351c0bb8e7518c2215c6358cf520ba1b527bcd03506be358c0068cf50f7a3de2750ccff239a371c8de8d3d1a0a33f471c83eb08c23114709904d1a8e17ac3f68ea10ff605ac6b18ca902f2376a867d10b1ae23d9c1e08d1d1a4216946bf8d0f209634dc1f584611a8e318442b8c13205e2d8c80e86d519ea464e48587bd20cd304e609819f204138e639c8f931466372471c851323253d4677d8d531ad2327c8d38acb19fe33f4289919302f2442c6258e131e3a08c40068d6320692b3e55c83bd0f0e01f47e08f590c4147262e98fcf09d635b45bd8dc515720ef43c3807d1f82386c7e482b3128a188470c8d0d1ece0f0468e8d210b4a35fc5488a3912f647246828d2b19ae47346b48b2f18963bec5678f5118d60b845a282d50c52398c69e8c731dde433c36a8de6a393) (ReplayFast.packedGroup 6 0x464c7138b27964e463a52fcf670782347452f507789221bbc83b4d5398b6354c8b54f8598b63d9c1e08d1d1a4216946bf8c770a2627247c2901517c230ea78cc97b0ba62ae48248f19158a3e347e482b30b6a13ac6b68c9d1e923d1c7a28a83148a2a6c51c9121209228e454885d315723c645628f8d0b6a13ac6b68c9d15063dec635807b0e362f945228a4320922964528871b00f628e45488a9b0ba62ae478c8ac51f1a3f243108f5d1eae2a0c1de91e50b6a13ac6b68c9d1e923d1c7bd8a67156239845528aaf1ec22abc7b28a431ece0f0468e8d210b4a35fc6878fd51dea29143c089a31cc645242aa8e5f0eba3e627b0cc7d099640247b08ad5066a289c5164f6185663d847a28e8d203e23dc3578863200a283c54c4e61948a412403d85d315723c645628f8d1f9218847b28a83077a47942da84eb1ada32747a38f7b1cc231f43c08e7b0aaa3cc417085e7154634346f98ed69cc313ac6b68f19193a4124562807b1562299c2e98ab91f1a18847b283bd1cc22ae42e98f491486412452c8a390996294438d807b18d62a4454d8f19158a3e343108f5d1eae2a0c1de91e51f9216d42758d6d193a3dec7b58a831ef60b842f38aa31a1a454c76b4f6b9ed600ec33c8dc5195a407c5078ad5145a0cd25f2cb391f3629845f28cad1cba4722890d1211ca639dc5f38bd10f02472463e89a11532132a558c5d315723e3403e8fc11f9216d41de8a831ef613fc5588035154e26746868f311dae0b545a2501f85663a3473182b7203e3c945f9835b1fb929662e98ab920923c645628f8d1f920acc3108f57077a2a0c4ad86171e622ac452c4f1995062ae47a98be9182e174c4df91e51e32174c55c8a831ea6305c4df80ef1f920acc7c784eb1ada30446e28c1917ee2fc45638f7b192200ec4d08b8a9e3342a40778fc905663e3c2da84eb1ada30446e28c1917ee2fc45638f7b1ece0f0468e8a391e3231ac03d871b195a297451c85131f3129765c58a5fa25e2f8469e8fd71ad2335a656cf670782347469085a51afe343c4e4905f156640546eb8e3317c233d46568f7494b3296473b8a5f14ba0cd252cca5914b60cd2854c4ff1c01354e5b28c411fb6351c3068d52971736248258d711a6e40bc6b68d9b1e8e3d9c1e08a4514723c64635807b0e362e2c63e90a907823224746885117861a3c46c9076a1533afc3718c411a8e336c6a94b8ba09635c469b902f1e923d147b383c11a3a34842d28d7f1a1e3f542658b6518ee2a647ed800d0dc63afc5c5904d1e82371c7098e3316f92f0e5e18e450aea354a5becb331c4d3afe74b8b7d1d7d3dee53f8f7b21520bdc7e489bf23a142a68548f7ba09635c469b8f7b1f953d2e7a58f4d1ece0f046b684eb18ba31646a38c9d00222f548274f85993e3bec7b383c11a3a34842d28d7f1a1e322417486ef20be351c5e78f849ddb3d2c7a68d8d09de320c7764f7b9ef635b482484eb1572433c2da8fc91f2e36c453f8a531ece0f0468e8d210b4a35fc7b491231ed2433c2da8f9715723dec53f8c0d1ece0f0468e8d210b4a35fc5ec8a371c1e386c53f8a53180200ec8c38ff49c37405486785b51f2e386c7bd904912862f4453f8bd91572303451b8e0f1ed218846b8908b204a294c63a8f670782347469085a5209634dc6b68f5514aa2f4451b8ecf15723d9c1e08d1d1a4216946bf8d6d09d62fa46008f531a563274843906d1f313d567fa8e1f1eaa31cc4ce8d73158a2fdc60b91d9205e467c86d91151e0e3802891c9c9224640526d8cdc51b0e2b1460885ed1e593da686785b51f2e386c86785b51ed227246d88bd917c2314c6378f9721162ae47bd8bd114623d9c1e08d1d1a4216946bf8d0f1faa27245098943210229545f08c5318de3b3c6b684eb17d23d4c64e8c591fd638646828ce902f23f8c5ee86e49463250c76786210b6a3e5c84590251ef629fc6068f670782347469085a51afe343c6b690491fea387c7aa8c731ae62b145fb91d91fd52f7622a905c9b6329fc7bd8bd91572303451b8e0f02ee0f8c7cb8f9314fe36c47364f69a19e16d47cb8ab91ef629fc6068f6917b228dc7078bdd02ee0f8c6d88a3097bb28dc5658efb17c23d9c1e08d1d17ba34f428991271dc62f347cc4f6995963bec5f08c531d9e2ae47bd8a7f1ece0f0468e8d210b4a35fc6878d6d09d63da45ee8d3d134234045658f67078234747bd8ab91df62f847b48bdd1a7a26846298c6f219e16d47cb908b1e963d3453f8d6d158e366c2f68f5317d22fc451e8b1118e6250c8ec8ec720d1340664e8b7b1806340482f4db18aaa3fea893cbe118a63b3c680d1550dc6001c6b18f751a01433e8678e69157229fc6b88f670782347469085a51afe35b42759127159203fc1de8db10f0e03bc6e28c91007632040bb8ecf18b232c46958fd71fa6335c6558d691c263bec69e91191b06124483490a521be2dac5688d22a24f35c46b68d73219e39a455c8a7f1ece0f0468e904b1a6e13ac8938c91007619e46e28a9b137e40bc0778c5b190205dc7518c531ade34f46b48acb234e335c7098d050462446459891d497bb2f746b74f7f94a6448e600803b200d3da65228f670782347469085a51afe343c7ea8ef51486452453f8a3302ee0f8c2af8f691572448a7b4c6fb1cd92f767b383c11ada13ac5fb8c5d18b2351c64e84271ea5)))) (q (q (q (ReplayFast.packedGroup 6 0x434c6d04bb5976a390c6b690a115822b0c5b58b6f2191331e3598bb51ada42845b58b6f15362d1c72150319e32266481850d79ece0f0468e8d210b4a29dc6bf8d0f1ac62b9460e8b0521ad3d3e5e68a370a263d3a55ecabd198d3c666b684eb15723c644a291ab1f9e3dec8d58fcf077a3c644a28a8315722dec3c34f7b9b8a19e46f74b7b934200ec64891ab16f631646b88fcf077a3c644a28a831572412c69b8e6901de474464081771f963dec68d8d691962368a7bdcecf134246ac7bd91691c9d46ae78c8945150635c48258d371ada13ac64e91ab0cf23d2a8d5cdc5235635b46cd8f19138a04ec5418f7b1d9e41dc64f8f670782347483b8d3d225e12447678d711e3204ec5418f7b2096463c897904b1ae200ec6c490a118b6346c7d0851aa31f463c6b8912f2096146c7d090a0a31f428462d8e9717ea42a46c44c9f9ad233fc6278c9f13f2463c01d8d61231a464c8268cfd05d22394623914ca31f313c52f918e993f35a466b8d05193e28dc8d38db91e3a36a4709817719c146ae7e585d3137e37a283bcf19128a2a0c55c8739134226fc22d4f4998b642827a5cf19128a2a0c55c89bf0f0d463e6b4918e9e332ae46b8904b1a6e35b42758f191f963d2c7a48c910076268433c8dc520ee442c8d55077993a3af46b8904b20ee42827a4ca83157241247a48ac5077a1e1c03e8e09143631ec2758d711ada3d2464e9049158a3fa46e2904b1a6e3c647e58f4b2216306a8c7cacb1b462cbc5728d63001a36e48a64ebd884e3af260dd169183531ee55c8a83209235c47a48ac5077a1e1c03e8fbd1c1213ac6b68c9d1fd237148258d371e323f2c7a5910b18f6463c8aa8a1b21193d267a584eb1ae235b47f48dc5189e412c69b8f191f96442c7a48f471e9a2a0c55c8a451aa62fa460c8acd182e40bc4df878700fa38247de90a920ee1ce451c8b651f0a132c63e85a11ce1354e55c85ed1ea541de627910b1ece0f0483b8a5f1aa53fa655c9059209635c469b8f191f963d2c8858b3515062ae47bd8f67078235b42758fe9209635c469b8f191f963d2c8858a831ef63d9c1e08d1d1a4216946bf8d6d209213ac64585ed193a2b146868c1317d22fd46058c0917fe464c7768c8b22162ae47b383c1209635c469b8b2f19ea003436a8f511ce640746308c5f1a8e40bc14b90209ddb40546958fd71fa6335c6748bad1ad219ec69e91c10f82345c25288b51d5d3fa67df8c9d1a1a2fa45fa8be718162ffc7f49193165e33d400686d51ea239cc6308d471dda27fc008902f13923b427f4d10b1ece0f0468e8d210b4a35fc8248be917ea302c6048bff1ea6464c80a8d2b1fae2b147e98cd719d2304c5d68d690cf634f48e08323197a3fa42e590da9da3317c79d4fbf98223d4a739d04b1ae22d8c8504f518b6a412c77d8f5123622b2a7a5cf1915062ae47bd8f67078234746b684eb239a3d2c6e286791ce63efc2758d6d1e96371433c8f7b1ece0f0468e8d211b8e2a0c55c8ed117ea31146868cfd193a30447a98df30c4201f47e08f589da33dec67f8f67078234747398d3d09d635c46b68f4b1b8a19e48e68d05156634846e3904b1a6e3c647e58a8315723b4477784c518162ffc8268cfd0cf605e47f18d630ff645aa768cd0d193a30442f68f529f7f3f5c6048d0d193a30447a984271be601f47048fbf1f82358474e8ec30c863b426f9ca831572073c29e516b9b3241a2836c1791fc539ce2758d6d1e96371455c90491d422b1460885ed1ea53d2e7bd8cff1df62acc4e48f67078234746908dc71ae247348258d371e323f2c6b68ecf1e9639cc7bd8cff1ece0f0468e906d22d641b46b88fcf077a412c69b8f191f963b3c7bd8f670782347467f8a8315721e1c03e85b51c1237cc66d8d3c9ce7366c7398f7b1ece0f0468e8cff1c3a3dec72786e31ac62acc7b383c11a3a46f48e687391e4201f42da8e391c12384c50d8d891fae2f847d94e1d99b634f2739ce73209635c469b8f191f962a0c55c8f7b092244bc75f8c551b12413401d8d61137e3872739cd3d0e722684790807d1c12286c6c48fd717c23a6474b886f191239140a684eb1ada39cc6e28fc70e7e248c4d08ab9148a412474187f700ae0c847b18f8f1e9214f48538ce514de2a34541831f15521a547938c7d225636247b383c11a3a34842d28d7f1a1e3f5477a8a450a2624744e48bc7148640545598ef122922f8471986d31be2340c82f512b8bda132a727ccff1ece0f0468e916b934245aa836cb7b1ae23f3c1de8f7b1566272467f8efb1e96412c69b8f191f963b3c5418ab91ece0f0468e8d1b0f0e01f42da8e091be634f4248912f1d2d346e7678f670782347464889a11a363a5a5bdca831ef62fd46c4803b16f546ae7bd8d8918b23d9c1e08d1d22d23a5c24890771a7a46ac64f508d959242348368e4ea2ab1ce463d8a831a1a2fd462c8f7b1ece0f0468e8d210b4a35fc6878be122aa3a5c89586ef193e417c77d8a231a8d463e63d8ac9150634345fa8f7b231e31a489a9091211937ce63d8a831a1a2fd47bd8f670782347455991cd237a272471c8df31c263f5c8958be11eea35ac8aa516b99b634f260dca5f15922a0c6868bf518b23dec7b383c11a3a455474b84911a7a42348958c9ea2d33d9c1e08d1d000e146c6c58b2722d21ef48a68c1b1a79463e0038d8b0a36) (ReplayFast.packedGroup 6 0xf0468e8d210b4a35fc78c8df12131470e5468a8f1ece0f0468e8d211e32470c6e391aca3873f4c6558e131f923d9c1e08d1d1e32412c8d691c3231d41c62758fcf193a41c47b383c11a3a34842d28d7f1e3236aa838cc1122622a245308c0f15723c6452288b320e204ea7e4cf670782347478c8fc923be3f248118a8909d63e4c7508dc51b123c6453c8abd1ece0f0468e8d210b4a35fc7038aab1be242628efd1cd19f52aae5f08ad715b241ac6b1800d1e0233d45898ff09c0f3c647b383c11a3a34842d28d7f1b553e4e8118a891f921ce44d08f670782347469085a51afe13ac7e78c9d1f262fd46c48dc51822381c6268c4b202a34ac4e48fd315562eb445b91de9c0f3f2478c8e069f273f247b383c11a3a3c647c9902315123d9c1e08d1d1a4216946bf8f191b562af48118d731b2a00346ef84eb1f9e32746b88a8f14f2268455c8f670782347469085a51afe3c648258d37142e2cac5b288d3205e067c60b8e6f1e5a19647e58df11f79285e6138b35204600345478a791ece0f0468e8d210b4a35fc78c8df1205a3f4c57c8a169f27473467d4fbd9fa642648d58cab15c6384a6caca791ece0f0468e8d210b4a35fc78c8dc11fe22c4c6f89068a0471ce44d08ab91ece0f0468e8d210b4a35fc78c8a45209214f43108945204636546b88ab913421ce429e8fbd0b6a3e4c4a28fc9157a3d9c1e08d1d1a4216946bf904b1a6e13ac5648ea116ce37146c48d271e9e2f2c4e48fcb202a2acc22a900f165e2f8488890d70daa312c8858cf51e3a31ac54a8e129a4f13ac7508dc51ae22ae44d087390a7a3ef478c8ac91ece0f0468e8d210b4a35fc8258d371a4e2ae44d087390a7a3c645228621204616d472984eb1d42371455c89a10e7214f478c8a450c42408c4a28fc918d61c6c6568a911efd394e5488a3912f6394c5f68f9a9a4f3f2c6938be11b5536566ca8c0f1efe27246f890989f7b01f47de8e09148a3c643109023128a1ce44d08ab91ece0f0468e8d210b4a35fc6878fd51dea290c5308caf2292401c5f190091c1e28ac3118e70979701ec5e54f7f95722f6451b8e0e9f9335c439c89a115723d9c1e08d1d1a4216946bf904b1a6e3c6482484eb18ea3034546853d0c4225142da8fc91efe3e5c8318f271572268439c8a8d0a7a16d47cb807d1f8218847af8f1920923a846028f811b2a3fd48008c1108423a72793cdc517c23c9c5228f1920462a346068ab9147217b47cd8bef1ea53c9e64e8f271f22250c7cc8d271f9541c68388f52957b35c439c89a11572412c69b84eb157a3f2c7678dc51d423f3c64e90a7151a14f44a285ed1f7d429e7b383c1209635c469b8abd1f96442c68e91cd1e3233ea55ec73913422ae47b383c11a3a13ac55e8ac91d42315c5b38dc51c663e64853853d216629945368a79151a418c8de8ab3184e2f84709906b15f2403255ec73913422ae47b383c11a3a34842d28d7f1a1e3f5477a8f19148629142758fcf193a303c32c8abd1c66337c4d08ab91512429c4a2807d1ea638245f48ff899bf337c53c853d1be2188450790231672452266fcabd0cb2303c6b88ab91ece0f0468e8d211e32412c69b8a4519be18844a285b520463af47a98f9717d22fbc60b902f173a2d946e38ab91ece0f048a88cd71b46341484c8a7522e628dc0378e0f1a8e2a345624cdf8e72268455c8f67078234746908f190a7a2a346e391ac9f333d9c1e08d1d1e323e6454691cd19f53e662da8f971e323e645228f190c42408c4a28ab91ece0f0468e8bd9146e383c60691cd19f53e664e48ab3046a3e427bfca89195e27247bf8ab2995f01f470485b5146e144c6578be71f31418e39c89a115723d9c1e08d1d1a4216946bf8f19148a40547eb89c9239a2f6451b8a8d0a7a18848318944957b1ce44d084eb1b8a18a455e8707128a337c5ca4c1b989e16f47134fe99a6e339441c8d709e6b2a6c5da4af59662314c4338cd31fc22bd479a86e4950b30045428cf098f746b47a58da2990f3f4c6558c871932394425e9068958b3bec67f4b7d989a2df2859ca8f157242ca579caf315ea3b6a670c0071a2e1b8c44a9169097a394252fcb6b16de328464e4c479f96365c5a48d36a3272b6456b8f00a31b0c4c82e5045972240fc8228ba49ac32da4652518f9a7a35a25a3c999151a3ff26b6cb471ad9435686a8d6c9afb35f46b64c9d993a35b26b9cd731ad92b7656e8d6c9b8b37146b650ad80f642b2807cc5916ce1154807512f980a2a2c7fe51df87d63b0a66fcaa919c92ec61808bb0943f287c66f91a723bd3b060378ec0972f01bc5d74ff59fea3ff252dcc5502563a5a7faca5b1fe937e66fc8b96993f3fc45898e26a1333f4c6558c8696fb09ac5be4f0996aa3cea6e4ca3304a237226ecc54d0552376281acc2716662cd481a8dd50dca3314469901b1e1135565b68d552132361465050779e32266453f8c0312863ff26cdcc4902123a627a5cf19027a29f48305169960a2c0c60e4af795ee2bcc79c503f95362ed45a4903f1ad9393e56b8ad91e0132c654d8bb49a372a6c7b3836121a62b1c52390651aaa2e3c5a28ca096f7317c22a901c9ef72a6c5da4a0f941e3f4c6558a7496b327245828b0316b145fe544855b107204f48bf51ab9fa6446450b50c9847a0aa48694e4389d23392869cbb51ada2d245a39065174a)) (q (ReplayFast.packedGroup 6 0x371472150a99e9242a26f7cdc51bdd35566e28d54a117412c8455147a28e3d9a77dce451df534fe69f8f6694373d2450d4d87a096361a7adcf5b1ecd439e8738f669d973b2c7b34f9b9f3643ea82ad0551ecd416e82d8f66a3a337148e851319e9244c251dca3b1ecd2d167678b44a27f371489f4ca79b8a329a899d1331ecd37fe6ff8f669f933f246b88dfa97432e847b34e699b8a39a28cbd1971ecd428e8518f66a2eb45d47b351e1a3c23d9a8ccd1991ecd449677d91251ecd41ce7a49072a28b45147b350f5a1ea3d9a87ed0fd1ecd3e366e28f8ca1db43b47b350c1a1823d9a866d0cd1ecd402e8058f66a20b44147b350619e924182587d04b161d3aa67548f669e233c447b35053a0a63d9a78acf151ecd356e6ad8efa9a8f351c77d4e1fa096387a697d04b1a5d360e6c18efa9a7b34f469c50599b8a4162715cecf1c5541d67e490749e573cac7b34f1f9e3e3d9a678cf4919e139567a48e549c2f3b3c70b4de99b8a37a2700cf491c012ace5598e149b3b3e6c6ce50099e9240227fed04b1ff93fee8258ffa9d9b3c647664ff79e923fda761cecf1d852e567678b949d3b3b3c74e4d8d9f363632748cfc91d213a267cd8e88a06b37140774bd59b8a14f273acf191ce939c66b88e7099cb371467251a79b8a1e1a837cdc508b539b678c8e6c9ccb3c647324b6396c63ac27e7cdc520960ef454180ff01de3fec6408c6b1d5d3ac654d8bb4a29b371454183bd0f0d287e7b389c9146e2f447885167a036459a675c02719d62b941778c37175d2c066628d4919d713146754ec196023b02826cdc50a7945463598fa09ad3371c6d14cff9bfe3d9a77dcefb1a7334e467f8d6922a241347098a1f229a15ac7584d399a7235a48a8904d1f9e384a826ca1f209a35a4837504d99fe04948a6506f943e41bc601904d03ea4532837d04b20de29fc50f8c6b1a5d287e8378a1f234e35a45ea8e1315f240d438b915d19fe41ec8ae8cff20de300453e507b94fe368c6138b3120f61b745018015204e2edc6628ddb02f22bbc67e8e2117f22d8481d8bb116b929f67a48a7d007642a25aed04b20a208d47fe507b943e469c5ea8e13206a1c5c57c8edb08d245328aeca1f234e2f547099035229a2c86599871715f211a4590915d1db641ec3ff86dd239e2d745d45035a34e2f547098d69143e413481a906f14fe35a4825904d1806335c68290871ff940d667f8b3518f62ccc57c8c270462312c81a880b15d63b6c36e8a0320762d846dd4d859ece28dc1b78bd11e213f3e6ff8f669d633d9c8378d391ad245d48264bd59e323d9c6e28d39146e41bc5408bd915222f4478889f30542399478f847301dd3ce66488c4097631c5c1808c27166231445d88dd50dba280c4058f3916ca36ea837cd6923592dd60e18b7516924142606cf67181a2a348374e21986238826b0ca5f1ac234da8aec71722b934e64e48d3895e32e3c5788b8f158e2f5486a4af19afa2dac69b4ceb99d62bc472d4f3596923cd25bccf67151a174c5bc89c9146e3ac47e7908917a23c446e28a8914f2272463b836f176a361481f91731b553f3e5618fce9d632da45b58ca11b42291c832518f9b8a35527e7cdc5158e16f46aa903e9c073d9c517897b17a2380a897d04b099244ba64eca9b21a53b065cc8ec097ab2dbc69b514197aa4502607ca3b1ecd383662d86b322ad35866b08da0a08f37148234d619ac232826d6ca8f151236b280cca4716d92ad67b38ab50db240625f0cc59047a3a5a565c9c9213235fc6954ecf86c23d9a6e2c8391ecd3e6e1448f66956710fc7b34d71819a3d9a825c9991ecd3d2609e8f669f93085c7b34f198e123d9e7b38f19078234747e48f49209635c48508ab309d63e6c6e284911d9e2b2c5f08e0c9e9334f46b491ac9d9f13ac7cd8dc515663b3c5658be118a6412c6b886e31e923a5a706cb6518b63832559d04b1ae234dc7e585d3157213ac5598c0f193a3f3c8c78eb115662a44815518f8b6a0c7c0774c0f9d622acc607902b231d3ac67b383c11a3a34842d28d7f1e3227246f8909895f72bec57e8eb0956713ac7cd8dc51596314c7b383c11a3a34842d28d7f1e3229e45598e33155637c484c4ab3951a2b2c7b383c11a3a47345598d0523852b2e56584eb159200ec8248c0f17c632747e78ddd1f2a35da6eec03b15122ae42da831f0f0d412651b8ac900762a245308ab91e3229148248ddd205616d429e8787039e0c7c5568f2919663802565c9c91ece0f0468e90991a4216946bf8f191be12b267b383c11a3a34842d28d7f1e3236aa8c7c5b51572174c6f48aa10a793e6e7b383c11a3a34842d28d7f1e323e6c5448dab1f363d9c1e08d1d1a4216946bf8f19231e37c48e1518f9ae23e6c5468a8f14f2463c5648fc91ece0f0468e904b1a6e2b2c5598dd71a7a312c33f8eef1fc21b947e1902f1ae2412c54e90a09f37463c33c8f9b1e5e2fac5f1907100fa3f041708e9ca0e3463c33c8ab9063e1e1a7cdd18f0cf22ae42da831f0f0d3cbe78c8f670782347469085a51afe40ac4e48df12131463e2758fcf193a463c7978f670782347469085a51afe3c64607902b139237c484c4f2fa31e13ac7e78c9d182219e455c85b51e5e073c29e502b946e2f6455c8f19148a40ac7cd518fa31e41c47b383c11a3a34842d28d7f1e3237c48e1518f9ece) (ReplayFast.packedGroup 6 0x375484c89c9238242644e48d211fa632ac8ba8aa92132131473888b51a42319488c8b3115f23ef436e8a03002a377c7b98cb5198a35248b88cf7234a30c48c98ae5192232c41e08d4710ce446445a8af1231e371c67e82a716b145d670991751742371c8d651c1a1fa34f26eacbad119a45847098a2f1baa41a425e889517a247048bd8f110ff605ac79a80111a763ccc65a83c119ee351a6eacc1b1a79458684c88cd18a2309c88c830116622be48b08dd50dba280c00a8aef204e2edc7108b611761469659884c5184e2d848d24a13950626fc8774e719ce22aa48348ef7984e3bdc84c89c914263f4c6558bd11c0642b48668e13175a42046358b3108d22be48218c511db640dc36e8a03239e30e45b08ba89ce32aa473891cd20d2309c7e98cab21323bec1188b3108d22dd484c8b310462272487e8d3d1cb212ac00a8cc519d641425bacbad208607d45ba4efb9fa632ac84c89c91c26451c5c883c119f533ae5b2860d19d5465e60790531a7a227c6a34cfb99f642644e48a3517a231447888a81181e465c69e8c6b224939c65548fd3195642644e490691ce23f4c655909913923bec6449069184e3f4c655909904622cc42349075208607d45ba4efb9c26451c1f18efa9ce339c47eb8cff1c252dd657c8edb239e2dd27ebcb3115f22f02738cfd3175a421c6018b469df72e441e08efb220a351a83acfd3175a42644e48bcd210e41d2554d099139228d45e88aa91ce23f5c7388c89213227245e88d211fa6301c84c89c917a239c484c89c9148e428c8298d3d0cbe227c6a383c11e6a2d7c8324c07975a301c74890871b8e31ea7ebcfd7239a3c4478a90991eb6272278acb910782414c3c48d471e2a421c77dcfcb1722322444f812b02ce34f45788efb073202c45ca4a8b8ba633b655c8bd49ce342644e48e71181e34f2738d0691ce22aa469084ab213216b423489c917a228d47e98f1106de1e2478a8c6b236600545db8c35175a421c8568dc720a2311c6d18ced16bd39c67e98cab2132384c7388bad02ae2aa4834909913923f4c6558e131c062a2c60e8a351a422d246408e7518d60f8c6d78e511b8e36141918da3188e365c7068b5e969342644e48fd31956384c5548d211c063f2c8288b491a6e3c046768c05171d39c684c919913913c0672a8fd71e024732554cd211fa62aa46e38da31ce242644e4906917a234845548dc71b46428c69e8a87146a3f4c6558157112a1f046ac87fb02d6377c69d8f33196a471c67b8e131516414c78891451a8e31dc60283c11d4e331c81f4e71975a3d2c8d64aa9a0d22a1c84c89c91fa632ac5548a871fa632ac84c89c91ce2426451d89c89ce334f47388491213227245e88a3515b22b5c52384690b5a2be424591b31c222b4436e8a03002a3dcc65a8bb719ee30d48438f15220a322c6a38eaf0782441c7f44e7199fe384a554cf011c2646ac8c78a3b1a79463e57c909908d227245e88a3515b22b5c7e98a470b5a46cc70886dd140600547b98cb5176e33dc6ac8bad210e3c548828ea9039e351c1e0918f207d3c0684c8dff13912a1e84c89c9116a303c69e517f9fa62eb4601908714fe34ba545ca8b150e45fa71acd611f95425e35382b91dc13a7681f8d3f17493fa679a9064a2ff47347eb4c1da132272425e914699cb0ecc5b4804c980b30246028d6896b310845ca518da31a2eba57dcafb1e6d2ace51d8ab29bf328445828b031bf12ace5598c111faa3bd45ac89c9134200348b490b314212d665ac8a4719ca1ce460d8a8f208e30748bf8c6b19ea34a25accb59142130468238d2c983b28cc73a4ab3948e2db479a89a10e722acc60e8bf5189e40fc6aa8c111fd23a7260ecc1d001a27246728b331c4e049484b805d1c6a3c027f4caa91fd130764e48c1d22d2425a6b6c62b0b7a35b284bd09719ca39c4627913b1ce2313c67290971666268459a9133176a43ec8238e271e3a2df46968c6b17223f24833513b974a316489d8b6d1ac2268418f8e42a2772e4422a913b1e3939c639c89a1207e35543f18d3f0f1239c2672cf3520ca1ce487590dd172240fc8608d5495673cd4559906519ca43747d7903e99cb3cd44d08739156633948888ab3212e3cd48328b33166a313472290f51566425c5998b351f5e3dec5be8c29001a2be481650f5a07e43745be90fb1d61444687e9111024a419c8238d2ca223313c5598af9212e2ccc59a8e27001a1b546ef9111189e2ccc713800d13422acc57c9097166a44cc5da8c29205944465d291110b662b8c87a90fb17e22ad45da4ce5a07e463c61e8c111a7e2e446728c8b03220c045548b951d3a32245fa8eaf199e3c72899cc17226543ee62d8f3a9c8b09ac79a8ab320ca2b5c56c8e451f5e2df436a8b211e6d391656c8ad704d640fc86e8b7d0daa2c8479b4c1ba132303c4e44faf9e6a41948758b910ba643048c74a639666298c6278b351b82003457c8fae9d7f187c0bb8e749f7b3f4c6558e1315f23ef2830ca8920c13c3e6b186e319e63cd45f08f0f1d7e316c7584e2d8b7a38b460d4cb1804e32c278cc9c917a22a048cb4f67976a45cc81f4c1d9392017471a8c1c9b8b3f547a08943161d3d26844908b17792a167a48a84a167371485950ef9b8a43ba5a3cb471ecd3e068258f80999737146654dc99e3237228bfd17f1ecd42b68568f669c87))) (q (q (ReplayFast.packedGroup 6 0x47865788d7d09a23f2a64ccfd319562ccc7098a8f213227245178b2518d632645d691e113e639d2599cb25166604948344b3395f22c945998f670782347459a909913923f4c5208da908d22c845d690fd215a34f42d691b30dba280c00a903b1ee632d46a4906119ee4142830d0531a8d3d9e59290991fa63d9c5d6906119322c8483450619fa632ac7098a8f21322724517906102ee39d27b3d0611fa632ac84c89c91ece42b45c8911917993d9e7098a2f23c22a3c4f98e74a0c3291c5b68f3520ca2c9484c89c917b23f4c6558a37157241845d68c4d1ece384c547817717a231dc1b787891cca2ed48e38b6515e22a4471582e921ba316c78f8c3b192243bc50986951abd2f4684c89c9146e2f427b3cfd320c22eb484c8b2518d62c84834506198d63f4c655861f1c262f3684c89c9179a28dc788909913920dbc8308bb518ee2c945998c1b148e2db479a906515f227cc3c48b65238e3d9c5788c4f21ba316c713800d0daa377c7ed8ae3159616cc82e4acb989e32746638c911a7a38f42d28d7f15964054695908514f236b46e08af9001a377c57186a706022e3489f8b90a10b2f6479a8ba5156e32748428c2916aa28dc7ff8a371fa632ac75f8a631c252c965928fd31dc22eb484c89c922fe43f471e91ad1fa63b845d6908718062d1a8d6cdc7235945fe7e98ee1175a2c948bf8c3d1c7a371c7a58f8d18ee39c468e83c1148e2db484b8af11fa63b845d68cab21323ac478c8ce121313d2e7a58da299c32cc45b29172a12f39c468e83c11f1a291c65389f31aa93c66709861f1e313e36770909913923f4c5d68bcd146e3c4261ecee1213227247e990fd17593b867388d1d07823b845c88fd319562c9460d8e3d0b4a35fc84c8a4716da30f45788f8d212e39c468e83c11dc22e445238b6d0ba630f45789085164a306c71e8c9113ba338284bd0970ba62ae468e83c1148e42145b28c5b16da3cd483290991dee32e48088ef300de350424790e721ca2de46b0831f23a1404677b85d31a3a0f04523908516ca316c84c8cb9000e3bcc52d83131a8240448738ba4a12f38ac7094cb995f21c5c6798cb91eea425c5c686951b5600ec54490ee9f1b39c468e83c1148e2db47708b911bd3174c54189bf1bd22ae42e98f8c987b39c468e83c1148e42147708b911e6a42644e48c3d1f362e946a08c2519223102612ce712132272468e83c11dc22e447cd8d41184a291c5b68f35187a35841708e17172a32243578d25134a3acc7388d1d07823b845c886af1a4a322484c89c91f3635046128a47210a3cd461e8ba518be3f4c655916518a22fd47388d1d07823b845c88b25183638f48978e551ad14596709861b00de459423a8d17186a41a2759ceb31ce242644e48d1d07823b845c88f9b1a8230945238f35187a2e94842816b196a3aea759ceb318d64332620cc2518be186c62090d9051e21f40b38ec09d77317c30d806f1d753b867e98cab1dc2384c8b090b297a32f4478851619ce234741e08f35148e41945b68fd319563b847099161164a306c71e9099139228dc56b8a8f02ee00ec7588c55119a39d46d183e31b8d45868838af10cf242ca770ca471ce234741e08b6d1e6a419484c8ab91dc2441c578867922c22be40e78d3f1ac20c7c5a291a7191241a453c8bc09dc339c468e83c1148e2db454d8bb52232426438b8ad718aa0c048b0886d171a0ae47708a031bbe161c5b68b65039e2dec5d28c9d1a7e22348748af0a2c32c9460d8e3d22c233866708a8d151235a2670cab917a93156648867915e2315462d82e91d2e001c28d8ce11a2e2bea592ce711a3a0f045928eb09bd337a46b04b259ce22c9455491469def07d48344aa99a3a0f0488c8b91213231ac4e48bd12199451e5928e711a3a0f047e98cab213227247098a411b52451c44a8e2aa2832bc41539140964b39c468e83c11fa632ac84c9069164a377c5548e131a7638ac77b8dd50f82055c4e48bd1146a332c7528c771e21332e7388d1d07823f4c655909920d22c946ef8aa91c2634ec7158ef71baa1f040ab860d1995471e69f8d549d4b3a9408980971719332e5738ea51922044c6658b8c9bab42647388d1d078222d47154aa98b5a11a48d94b25a0d239c468e83c11fa632ac84c87fb164a1fec834909913922aa46ac9147148e39c468e83c116da41a45548dd515e221f414787fb213216b406391c7002a35246ce8c9119ee3b2c6a04d9da0d22aa406391c7002a352484c85ad10fa0a3c4e48bd11ce234741e08a470c1a3f0c67b8ae7174a3504644826f00223672592ca03164a38ac70985ad08d212ac7704b25a0d242646ac8ef70b5a11a40638ee19dc22c9476e4ef7a132451c4e44dd58d663e82554ce710ff642647e98cab1a3a0f047158e130b5a2e448348a4716da27248568bad097a394444f865f1a823e6c5784e2b9722380c4e44ecb948e2db47e990991d9635845a28e2b10c62eb46ac8b909ce3291c7388b6d07822aa47e98cab2132272456c8ad71baa2eb487e8d3d098a3bdc7e588b520d2466470991ab16622be42348e591c221b7450180151ee632d48d28cc519ee30c45728d471922009c82a902e9def2aa477b90689bab39c45548dd51fa632ac55491611c2642645238e7116da0f044e48cfb1bfe47326eacfcb1dee41a2738caa91fa632ac84c89c91ce2) (ReplayFast.packedGroup 6 0x38041a190a91be235fc5de85a5189230ec71e4ad39a5226fc8d34d61953a3ac279acd0519ae290479a8d611c7a371c5698d051e6a335c5208d611c7a371c5238b6d19222c4c7c0903e95a72a6c5694f059a963c126b0cd611c4e40fc6588f350cf22b4c55989f320b5358664c8d611e6a42246f84e279582389c6588c5318763ac26b0ce2719622b046b08c5318763ac26b0d03f148e2db46f7cab90cf237bc6538d609c4f3cd4713908917223cd45a68ad3153a3ac2713cc99172237c45238de916d92d3679a8b131932174c55c903f0cf22f545598a83211237c279acf350dca2d345898e271f423ac2713cc99165e312c5a68b131e6a389c5c88a411c7a16946bf8df1148e37a45b64e27a1ba358c0068e2718d629047878b571a7a44146a04f35969a2c4c6258b2f21ba2cd46138f3520d628fc7f08a8f193e34b478e8ff121f63ac27f8cff114322da47868fa7184230ec7584f0d8dc63c345c28e9918b63ac2696ca4716da2e446f48d2c9e3b2cd457c8f1d205a003264fd09b0daa327a547cb651d6134b664c8b4d1626312c5978fe120d629046f88d2d1afe290c7ea85a51dea38f45e9867f175a37e45198a8f02ee187c73a4b6996d2316457b87cd0a363fb44d38e9895ef2bdc57f8f36962727747584b4d969a2a747584b4da07e312c59790dd166a309c5a68bb516ca2c4c00686d513f232f46b18fa91f56392c8168e47115e0a741d6815b15f219e482e90d31e76326479a8b2f1572312c52091b11c7a16946bf90591be13cee79d8ce322d23c2472b8c2f17322bf451f8dcb11ca31c464a8b83170233e47758679218244fc5d28a931ab53bae5c88eeb19122e52589cb2f189643747f88e27162643b456386791572291c5b68d551ac2174c0bb8def172234b478e8a10a1db291c8768ba4a0bb317c82e4f0f89223c3a736c55f1cd92b4e64c8ad321922e4455c8bb5158229045b29173207e316c6298c33148e30ec5b68d3d1c7a35042d290e71afe2e946b08df1231a403c22a831f1c3e1c047ed8fcf206a2fa45f38c771912073c6c64c3b98b62d943068491187545ce33c8f81148e2db2619cc53176a2b4c8648b91158230ca864cab90ba647445508bd495a732645418a8d211237c2560cd051932335c5208ac121ba2b4c8648bb514f22a3454790951b8e42244ee8c5316ca38f45218d0f1f4218347ea86e522e63bd46b650c9958243247d74d6d9fc219fc6fc50dd958243746b68fe895a72a747584ac399ae34127d7cb91152e2a848e84ac1993240fc33c8ac116da3ebc561903e9f5f3e047d790891be13e0655c8a8d1f022acc8d381cf15a634fc6b04ac395724162560cac11586358480c4a979572174c5ea4a9395262a5c60a88631d122f9c7614b9797322e5a559cab9151a2f52520ca41156642244d08ab90e722a345ea4a419932411c6f84bad9faa3d045d68a411e2e350a8abcab7234d2d5e3778f0ea0df27cc8374f0595ae2b647824f0996ae3c22689cef51a260f0468e91569a27291c6898f3520ca32946db8fd319563bd47ea8d0f211235fc2d28db921da40fa689ca471b6e3f4c6558ef51faa343c8448d7f0b4a36e46898c8916d23cd468d4d139dea3f546558d0f2112291c6db8fd31afe169479a90651b422da46508d1316c643ac7f78c37203a3bd47ea8cab1a1e42245238db71fa63cd48328da116d2328468987bd21d6389c4fc8bb70daa2d8c5238db71fa632ac77a8fd51a1e42246bf85a51b7234843de8f3520ca43ac5b6909b18c227246a08755002235648a08f42a03b2acc71e4c37986e115480e4fef8f7a1b543808fef163e450a689ca79165e344c6968ab9077a00ec8d34db98f7a3cd483290eb189e2acc71e8cc7092236e464e8c5917c238b4593851a9b73313c6dc89f91b16347c74b8dd918b63c2a655cef5195634741e08fd51a1e35fc2d28f35148e41947e98db7160a329464e85ed09023aa47a18895182238f445a87c1181a356468b84a51d6a441c74e4c0d995634741e08f35148e41945828ca51d523d0c7e98ef51faa343c6bf85a5182238f43e088b51b6e225464e84810bda45a42c38eb51a7e441c81f4ea992863aa2608cef518223f52582cef5195634741e08fd51a1e35fc2d28db716062c146068cab1a3a0f0479a8a4720ca3f4c22a8ef51faa343c6bf85a51b6e29a45328d2f1e8622548268cab14ca34bc7a18fd314d23bd47ea8d0f1afe16946db8b331b6e3f4c6558d1d07823cd452390651b422da46508a651a5e3d0c44a845516c62b1c77a8fd51a1e35fc2d28c8f147638f46ac816b208a361c6964b33a2d221f42c38b33112a115445a87c11d5e2ddc66a9052a09b27248b487fb0b0e413471e88b50f823ab47578b19220e394481f89ab2262344a606cc0d17b229cc5358a6117b627246898b4d176a3bfc62f8b531665303651c8c0c966738f4826c9a10e724132829d0531a8134be60189431a5d32ae77a91579a4216946bf8d0f1fa93f4e77a8fd322ae35fc2d28cab1722291c6f48b6c99570f0468e8d209fa7343c7ea51579dea34b47ea4b539e6a32c48ab8b529a0b341464ccc991fa632ac5998e13151e42644e48a2f1ece0f0468e8b2517b22a4455c8c1b233205dc7018f1f1a7a2eb40ab8c4d20a6465c73291251a8e321c6af87fb02d634ec7998cb50d2a33dc8288f3921dd)) (q (ReplayFast.packedGroup 6 0x47345b58d210b4a35fc5c789c915b22b5c6f88a7f21163f5467488cd02f219ec62886e506be39a479b4c51919a31447f18c911a1634f455c873917a9343e56c8ad71a42169462991cd1afe343c59882311be2422c67481791fca1b941af8f37073a39a2687d1cd139234842d28d7f1a1e37c48458ce91b8a233433d8d210b4a422c674817914fe314c6ff8fe306be393c734ce691b061ccc7bb8113208e34f26ffcab91922219c5ea87391a7937166e28dff1c25326669085a51afe3262781cb351a423c0c5618ac71b8e290c6018d21166a2b0c6e38ba71922219c69e8a8d15721ce45ea4ba79f8634845d38b351586371c5988c2715f23dd44a18b0e9eeb2eb47ba86e51ac6331480d86e314b6351c8738ca518ae45e2601cb8f16d6300c6488d0b20ed300e5638b8f16622a346018bad18a21fb47ba8d63198a352c3fd801515e617ac8648c4698072a3460189431ff92bce57990411dfd2e9e6908b351586371c5d38c9110ce34f439c8a8d19d92e9e7e18d21166a2b0c6e38ba718a6250c5d687ed1eea358c3fd86e3046a34c46234ba794fe2e9c8188a5f20ae412c7c450319a4216948188ce918a62cc461390510dca358c371909b153e3cf2828cc5316623f8433f90471a79311e6238a9d20a134c617485eb1a61290e69085a51afe2cd47818a431f852e9e07f8ffa9a23344c69085a51c26344453b8ba69487344c6908ac31b8e343c5218177146728cc53f8cff07c639b4522509ba136316c5b28d9b15ee315c79f4f039a4216947818a111a42169457890a119a6411c69e50a19a4216946bf8c9895e32e3c6bf8b6b19322bc454e90a095e32cd48e68af1205e2c046488a7f157245344df915715b93c0e6bf8df096032c048238d3c960308c45988ad915ae12ac3068b01002a39647814cd39662314c669886708d23c145724a119a4216945088a9b154128465c78d7f16d632646f88a11153a4282508c9c91faa2cd48e68b8f15e240bc50888cd18a229fc0138e4f097a43246238d990f8222d43fd8d3b1b4d28468238d3c9fab2cd48e68fd519fe384a727cd210b4a35fc6878e4f14220f8c6b1903120da33a2550cd210b4a2a8459a8a1b23a234f443384c518a634842d28d05166a286c8e88d3d150636848e68a9f1e16219c2628c531f421b947f1817915153c2e7858d210b4a219c2628c531fc605e48f04a839a422cd48e68a7f1436474469e8867098a314c2d28a831e82358c6798491116a161c2168ae70626424c58a8eae9a0b393c6828d6315053c2e6798f0aa3a334842d290471afe37c2550cd7f1be12a2e69085a5211633a2541cfe302f247868458ce89e83432462350779a7a2ae439c8a8d17a93f5669085a51afe343c7ea90771e81286e69085a51afe326259acb351f8600ec50d4fc39a4216946bf8df0966b34842d28b351afe37c47e191e115062a2c55091d09f87344c69085a5166a35fc6878df11f862b1c6258b2f184e313c78e8c91165e344c69085a51afe2bc46e48a811a7a2eb45e986e51ac6003467a890b172e3f2a78eca4315362bc48178aa116ca2a0c78e91d11f95313e6898d210b4a2cd46bf8d0f1f862b1c6278d210b4a35fc5098df0989f290c69085a51afe37c45b58b8f189e2a748504c4f95e2312c5978c27205e2d9478e8fcb15062a2a509c17714252cd66898fc3158e2cbc59a8d210b4a313c6bf8d0f1be2469c6f88a83157242cc0bb8aa12069469e52191a7192237e48b3867f16062bd26fcc9a11a79469e5418ab9137e469a521ca431bf134166828d1d1f89473668e91cd1a09351e5238d469a4334746904c999a5632626c1ca471b0534f668e8d3c948b2914521914899d333a46824df19be232626e4cc99148629146f88dc9181e4522540c61f1932290c5228df1150228cc6898ecd2376400a8b3cc270cfe2be42558cd31fc21b941af8cf322ce45445b08f6d085a396c79e887f1fcd2b1e68e8c991a4216946bf8d2aa3c32bc48f08fcb158e0fb486a4b6b96d62dbc86a4bad9a3a34842d28bad1afe343a6d0cda116de2afc6504a5b98ba296a7e1cd1d193234842d28fc3152e2ae45418aa1206a27cc50f4fc39afe37c28b3c68322cd2e5e68e8a4715e2324454d89a1205e34f45b28b970c1a3f0c6a38baf1afa2fdc55b87bf1e552a5e68e8c991a4216946bf8df1157226fc54191a69a3b3474523c3c1148e326454b903f1e6a2db46f78d2915722a5c81f867918122a247008aad234d2a5e54b8ac1172237a45238b6c952f32645608b911e6a34a401d8a89152d2b0664c8ac11e6a290466b8d2b1afe42242d290dd189e38f46638c3b1d61335e66b803b151233c48048be7155a28dc55c906f1e21335e6828ac119ae29047f48a411dea313c86e8cc718763ac277ace3d0b4a27245228a431afe343c7ea8ef52292286464c8a43148a35fc6878fd51dea45248398df094332eb454d8a189fd3371c8448e3d1a1e29145218fd5148e3bd47f49149220e2a6c6638bb518761b045fa8a891fed28665da8b650d82286453c803b201128666278b3521f62862881c943161d2b0664c8f3514822b046488cc71c7a16946bf91031a552b0664c8ac118ea3cd484a8a411ac22ed48648b9115a600ec6958d291afe169471e8c3b18923d22569cc991ac231d479a909521922e445da8ab915822b4c64c8a411802) (ReplayFast.packedGroup 3 0x1f863c0c55c90589e073c0c6908b3515862a146e34f03966a3c0c5638d131a422b0c6e38b8f1a422b0c6e38fc318a62cc453f9103175a1fb46358d631bfe2dfa5c7cb8f16d6422c7e14d139a26348459a8f031586371c6888fc31466073c805508b9a421694598908b220633a45d68c450fda31ac6b18fe11a16411c69e4c6b94fe31ac2f58ffd1ff62f9c07f9057219a38d26b1cd63198a352c3fd801515e53c0e7818b351a42169456b8ad91932343c6bf91cd1faa2cc41188df1211633a462281791fca1b946b18cc51e6e0b9400a8469145233927eacb351a1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040040041000000100060480000020040400000420000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040040041000000100060480000020040400000420000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have b4 : plus l z d 4 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j1.mp) (eq.mp a))
  have b14 : plus l z d 14 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ _s 63 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  exact peel_all [8,29,34,58,66,77,103,106,113,114,128,156,162,174,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b29,b33,b38,b51,b53,b56,b57,b64,b78,b81,b87,b93,b102,b120,b121]) rfl
