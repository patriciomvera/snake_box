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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 123708011454617)) (leaf 4530727)) (.fork (leaf 58203051) (leaf 466194883345))) (.fork (.fork (leaf 141304358510783) (leaf 122606218076311)) (.fork (leaf 55530505150469) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 62129454243913)) (leaf 1049843277800734667185996464168)) (.fork (leaf 99509359501333) (leaf 99513654517813))) (.fork (.fork (leaf 4506083) (leaf 66524279119913)) (.fork (leaf 53331750395977) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4366867)) (leaf 141304224555201)) (.fork (leaf 61029808365639) (leaf 84122371432583))) (.fork (.fork (leaf 140204578889951) (leaf 55024167)) (.fork (leaf 69826572574767) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 473711993635)) (leaf 470758843163)) (.fork (leaf 62127843385361) (leaf 85218258280459))) (.fork (.fork (leaf 130307497500845) (leaf 80823165411331)) (.fork (leaf 4489643) (leaf 4555237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 48934106112023)) (leaf 4276521)) (.fork (leaf 4440475) (leaf 62129856700463))) (.fork (.fork (leaf 435992208065) (leaf 4325657)) (.fork (leaf 141302345244833) (leaf 985452865374135659451705769998)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4260113)) (leaf 136901614280857)) (.fork (leaf 128108608643271) (leaf 124808731320451))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 58384695)) (.fork (leaf 827006209981051255601953816590) (leaf 97318390276241))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 99509896421429)) (leaf 653)) (.fork (leaf 113809185431687) (leaf 62127843418185))) (.fork (.fork (leaf 55530505183301) (leaf 66526963769417)) (.fork (leaf 24740152582149) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 4473257)) (leaf 58384669)) (.fork (leaf 4522457) (leaf 66524816023605))) (.fork (.fork (leaf 92918464454791) (leaf 70926889590897)) (.fork (leaf 56171187) (leaf 985462537371051437238592258062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1109271653573455062323789299776)) (leaf 4292939)) (.fork (leaf 55528894341157) (leaf 4522489))) (.fork (.fork (leaf 4374829) (leaf 56351433)) (.fork (leaf 48934106505241) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4489631)) (leaf 103915996749877)) (.fork (leaf 4325697) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 57056031) (leaf 4473289)) (.fork (leaf 457066963705) (leaf 66528037642341))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 66528037642313)) (leaf 114912858317001)) (.fork (leaf 66526426865689) (leaf 120406925860891))) (.fork (.fork (leaf 53926305) (leaf 452771472107)) (.fork (leaf 114912858284177) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 49259331630)) (leaf 125909315919971)) (.fork (leaf 136901614297269) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 133)) (.fork (leaf 134702322458677) (leaf 105014032031887))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 112707257475149)) (leaf 47833655336967)) (.fork (leaf 1247920940039705221736103870584) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 56367819) (leaf 123705863905425)) (.fork (leaf 35737953558581) (leaf 119311441666247)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 53332287348761)) (leaf 455590388467)) (.fork (leaf 76425118900227) (leaf 53328528793617))) (.fork (.fork (leaf 88521357598865) (leaf 110512261177481)) (.fork (leaf 46732801122309) (leaf 4538849))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 125909316690019)) (leaf 4571547)) (.fork (leaf 53823291506) (leaf 4473271))) (.fork (.fork (leaf 4571561) (leaf 681)) (.fork (leaf 68726792233005) (leaf 57072417)))) (.fork (.fork (.fork (leaf 53598585) (leaf 55433817)) (.fork (leaf 4497955) (leaf 29139004497941))) (.fork (.fork (leaf 4473321) (leaf 56627600613383)) (.fork (leaf 4587989) (leaf 15971647750865510403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 15 6 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4563499)) (leaf 136904298930377)) (.fork (leaf 457201197817) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4260137) (leaf 35737416605713)) (.fork (leaf 593) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 437468783299)) (leaf 4596271)) (.fork (leaf 4456905) (leaf 4407707))) (.fork (.fork (leaf 4325685) (leaf 99513654485043)) (.fork (leaf 141304358985975) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 58039191)) (leaf 461765157637)) (.fork (leaf 112713566101581) (leaf 87421577519247))) (.fork (.fork (leaf 106115288719541) (leaf 742796666782183246296282071052)) (.fork (leaf 80814775779332) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 109410601984131)) (leaf 1129071441495734758279361364040)) (.fork (leaf 70927023611969) (leaf 136905775440055))) (.fork (.fork (leaf 4489697) (leaf 138004481728683)) (.fork (leaf 57731273482279) (leaf 767577834835439091427274276902))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4505991)) (leaf 130304007577645)) (.fork (leaf 990414902064898750246514917392) (leaf 4342033))) (.fork (.fork (leaf 39034206347267) (leaf 4555191)) (.fork (leaf 66527500755017) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 54499815)) (leaf 74225826193411)) (.fork (leaf 437334549187) (leaf 452637237995))) (.fork (.fork (leaf 55614063) (leaf 66528037642343)) (.fork (leaf 4497955) (leaf 87421577420827))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 120406926254107)) (leaf 1030033819615609697566438064160)) (.fork (leaf 136905775308983) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 4374827) (leaf 62129722466349)) (.fork (leaf 122606352326811) (leaf 134702859460661)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4268551)) (.fork (leaf 46734143692805) (leaf 4407683))) (.fork (.fork (leaf 21441483431939) (leaf 106115288703145)) (.fork (leaf 58006419) (leaf 53332287348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1247920940039705221737177874552)) (leaf 46843117578)) (.fork (leaf 57662313) (leaf 4391245))) (.fork (.fork (leaf 55450203) (leaf 4506063)) (.fork (leaf 665) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 51129505521691)) (leaf 112707257376845)) (.fork (leaf 123709085556881) (leaf 4243797))) (.fork (.fork (leaf 136901614280873) (leaf 47245819920)) (.fork (leaf 53778831) (leaf 140202833862863))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 53762445)) (leaf 70927023743073)) (.fork (leaf 68727060930605) (leaf 5014111))) (.fork (.fork (leaf 4571523) (leaf 18143888220177)) (.fork (leaf 103915460059181) (leaf 4407723)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 95115071037483)) (leaf 54680061)) (.fork (leaf 473577759523) (leaf 455858856691))) (.fork (.fork (leaf 453979579121) (leaf 62128917192721)) (.fork (leaf 911196408632676376074215096368) (leaf 53332287299657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 812149115899509319876720754696)) (leaf 110512261111943)) (.fork (leaf 4276565) (leaf 55417431))) (.fork (.fork (leaf 62127843418129) (leaf 4538755)) (.fork (leaf 68727329169461) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 106115288703129)) (leaf 123710025162911)) (.fork (leaf 4538777) (leaf 48933972287513))) (.fork (.fork (leaf 123709622493337) (leaf 4243789)) (.fork (leaf 48934106603603) (leaf 72019286745091))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 836910939368709853920291733522)) (leaf 990414901474535384244131266576)) (.fork (leaf 128106594902153) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 4571585) (leaf 693292364427729395758477246472)) (.fork (leaf 124801482793059) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 435857973953)) (.fork (leaf 4555177) (leaf 4309289))) (.fork (.fork (leaf 70927023349823) (leaf 39192829977)) (.fork (leaf 35737953542169) (leaf 649))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 577)) (leaf 106114751766673)) (.fork (leaf 4276505) (leaf 4243813))) (.fork (.fork (leaf 4563499) (leaf 39033669476355)) (.fork (leaf 4506001) (leaf 56629748359175)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 633)) (leaf 1054795642494563965795006758954)) (.fork (leaf 4432411) (leaf 4505987))) (.fork (.fork (leaf 134702591025205) (leaf 4424141)) (.fork (leaf 99517413531813) (leaf 57990033))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 113810124972175)) (leaf 138004616012003)) (.fork (leaf 1079557465668652625655670014100) (leaf 53328528777233))) (.fork (.fork (leaf 128108608430249) (leaf 172)) (.fork (leaf 56531679) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 585)) (leaf 136903762026697)) (.fork (leaf 53332287348809) (leaf 460154348287))) (.fork (.fork (leaf 4374801) (leaf 62129856897103)) (.fork (leaf 70926889607285) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4440501)) (leaf 4407719)) (.fork (leaf 99515801968661) (leaf 139104127590573))) (.fork (.fork (leaf 122606218076303) (leaf 136904835915977)) (.fork (leaf 1059748007188411278803332268172) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1188490447982663666200514658400)) (leaf 140204444672231)) (.fork (leaf 631) (leaf 128108474425541))) (.fork (.fork (leaf 66527500754985) (leaf 1158778375661147563935220793428)) (.fork (leaf 68725718556749) (leaf 107212249784323))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 18144022454287)) (leaf 56628003282983)) (.fork (leaf 1143928535577249675705230868558) (leaf 476665144109))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 26941189365777)) (.fork (leaf 434515632827) (leaf 4588003)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 97318390243373)) (.fork (leaf 4424129) (leaf 123708011454623))) (.fork (.fork (leaf 53330676293661) (leaf 136904835899593)) (.fork (leaf 443509318355) (leaf 53331750395921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 990414902064898750246649167888)) (leaf 45631544647683)) (.fork (leaf 136905641205941) (leaf 70925010083873))) (.fork (.fork (leaf 51809779796) (leaf 106115691372703)) (.fork (leaf 70926889525345) (leaf 4227401)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 99517815234611)) (leaf 123709890928845)) (.fork (leaf 448207512287) (leaf 226))) (.fork (.fork (leaf 70926889525313) (leaf 56711925)) (.fork (leaf 645) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 66524279119897)) (leaf 4399639)) (.fork (leaf 35737416622125) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 139104664330421) (leaf 139103053717709)) (.fork (leaf 58384647) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4407779)) (leaf 792339655980340863884071403552)) (.fork (leaf 112711552868493) (leaf 66527500738633))) (.fork (.fork (leaf 4276503) (leaf 54483429)) (.fork (leaf 965653078595662189055595044870) (leaf 62126769446957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 53332287234073)) (leaf 454248047345)) (.fork (leaf 58384725) (leaf 4243757))) (.fork (.fork (leaf 54352341) (leaf 38655893521)) (.fork (leaf 437603017411) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 85218258296859)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4260169) (leaf 467671458581))) (.fork (.fork (leaf 67626206978075) (leaf 130305886822477)) (.fork (leaf 54876693) (leaf 4227369))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 737863646672391243276268879882)) (leaf 1109271653573455062324326301760)) (.fork (leaf 641) (leaf 29140078338053))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4522493)) (.fork (leaf 1010224360840251973481320841240) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 41877512257)) (.fork (leaf 58384761) (leaf 127008962797667))) (.fork (.fork (leaf 461496689413) (leaf 57826173)) (.fork (leaf 62129454227497) (leaf 457335431929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4522395)) (leaf 4325661)) (.fork (leaf 4571529) (leaf 451160662759))) (.fork (.fork (leaf 97318390046765) (leaf 4506089)) (.fork (leaf 91818818592899) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 66528305913909)) (leaf 4571537)) (.fork (leaf 464449839883) (leaf 54893079))) (.fork (.fork (leaf 109411004637315) (leaf 4440451)) (.fork (leaf 62129453998121) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4555261)) (leaf 1188499817268446144018875940960)) (.fork (leaf 57105189) (leaf 12645390409731))) (.fork (.fork (leaf 43756789853) (leaf 61029808365607)) (.fork (leaf 54532587) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 56924943)) (leaf 87421577486363)) (.fork (leaf 70926621089897) (leaf 4571565))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 56498907)) (.fork (leaf 98416693764227) (leaf 53221707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 35736342732825)) (leaf 1158785629363639204299945443412)) (.fork (leaf 137997233119323) (leaf 4456929))) (.fork (.fork (leaf 16079800114231795843) (leaf 85221614641283)) (.fork (leaf 455456154355) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 123709085573321)) (leaf 4473301)) (.fork (leaf 121509793800269) (leaf 4407687))) (.fork (.fork (leaf 140202833862871) (leaf 100615582834823)) (.fork (leaf 1015176725534081272640691126410) (leaf 127008827564131))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 29139004465157)) (leaf 99513654485013)) (.fork (leaf 4235779) (leaf 54628696190))) (.fork (.fork (leaf 58384741) (leaf 1010224360840251973481186525208)) (.fork (leaf 141304358772929) (leaf 52642485)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 56630151028807)) (.fork (leaf 55073325) (leaf 4424137))) (.fork (.fork (leaf 62125695672361) (leaf 35738221977645)) (.fork (leaf 4440573) (leaf 70927023808609))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 72018481422339)) (leaf 4588001)) (.fork (leaf 99509896388629) (leaf 136904298930389))) (.fork (.fork (leaf 42145980485) (leaf 476799378221)) (.fork (leaf 123710025212113) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 62129856897071)) (leaf 70926889394241)) (.fork (leaf 1158785629363652716749034520660) (leaf 4473299))) (.fork (.fork (leaf 44535523156041) (leaf 4374825)) (.fork (leaf 4506061) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 57629541)) (leaf 55958169)) (.fork (leaf 45636067449) (leaf 54319569))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 88521357615255)) (.fork (leaf 56631493189671) (leaf 4358523)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 841863304062557166928214392852)) (leaf 4301323)) (.fork (leaf 583) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 4571573) (leaf 66526963769431)) (.fork (leaf 4309253) (leaf 673482905652448238364382052364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 1010224360840251973481320742936)) (leaf 822024830477183337389646970892)) (.fork (leaf 70926889607261) (leaf 69825364353055))) (.fork (.fork (leaf 476933612333) (leaf 48185458718)) (.fork (leaf 123709622493385) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 33538661785629)) (leaf 53582199)) (.fork (leaf 1188499817268455153417153937504) (leaf 136905775325399))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 757673105447744466510940487698)) (.fork (leaf 58384717) (leaf 4440571))))) (.fork (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 34637770743847)) (leaf 95111044505643)) (.fork (leaf 123709890896077) (leaf 51132995575837))) (.fork (.fork (leaf 49796268086) (leaf 55777923)) (.fork (leaf 54303183) (leaf 56154801)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 121510062301261)) (.fork (leaf 4243835) (leaf 72019286777859))) (.fork (.fork (leaf 4489679) (leaf 4587993)) (.fork (leaf 439079592649) (leaf 30239724216359))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 9 3 (by decide)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4571571)) (leaf 123705863954577)) (.fork (leaf 141304358985951) (leaf 4456897))) (.fork (.fork (leaf 4227393) (leaf 57269049)) (.fork (leaf 4473315) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 135802505322663)) (leaf 250)) (.fork (leaf 136904298930329) (leaf 1168690358751333830316596068440))) (.fork (.fork (leaf 4538769) (leaf 53746059)) (.fork (leaf 135805189939383) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 46173003905)) (leaf 123709622509769)) (.fork (leaf 50601672770) (leaf 53188935))) (.fork (.fork (leaf 70927023808577) (leaf 1247920940039705221737177612408)) (.fork (leaf 4391241) (leaf 78624276406403)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 103916265447477)) (leaf 106114751766697)) (.fork (leaf 58399683) (leaf 62129722662957))) (.fork (.fork (leaf 56548065) (leaf 18143888236557)) (.fork (leaf 4440531) (leaf 454113813233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 125908377215173)) (leaf 114912724066449)) (.fork (leaf 464852542219) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 114912723574861) (leaf 15976151900248694787)) (.fork (leaf 473846227747) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 1105924)) (leaf 671)) (.fork (leaf 118208171548823) (leaf 50467438656))) (.fork (.fork (leaf 4440533) (leaf 141304224768245)) (.fork (leaf 57645927) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4465183)) (leaf 53942691)) (.fork (leaf 443643552467) (leaf 125906229502117))) (.fork (.fork (leaf 129207851573347) (leaf 141304358969537)) (.fork (leaf 615) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 72018749874179)) (.fork (leaf 56908557) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 53205321) (leaf 4407751)) (.fork (leaf 87420906365063) (leaf 445120127705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 46734412161093)) (leaf 120407194820635)) (.fork (leaf 4587981) (leaf 4456873))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 673482905652448238364382052360)) (.fork (leaf 4432411) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4276569)) (leaf 599)) (.fork (leaf 129207986053219) (leaf 58384719))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4391243)) (.fork (leaf 668530540958600925356459376646) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 643)) (leaf 58383297)) (.fork (leaf 141304358969569) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 25841275035655) (leaf 5021748)) (.fork (leaf 1044890913106887354177939357734) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 55531042086981)) (leaf 46440415236)) (.fork (leaf 655) (leaf 118210990497927))) (.fork (.fork (leaf 4292909) (leaf 1188499817268455153417690808416)) (.fork (leaf 139103322218701) (leaf 851768033450251791294591041560))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 88521357615247)) (leaf 87421443301511)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384657))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 68725718491165)) (.fork (leaf 970605443289509498214958530568) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 70926889590881)) (leaf 25839664226311)) (.fork (leaf 18143888236565) (leaf 112706183602245))) (.fork (.fork (leaf 57465681) (leaf 53401953)) (.fork (leaf 129208120270947) (leaf 447939044063))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 54843921)) (leaf 56892171)) (.fork (leaf 1005271995260933923337441165334) (leaf 43354087511))) (.fork (.fork (leaf 95111044505613) (leaf 475322802985)) (.fork (leaf 812149115899509316028228730888) (leaf 4243717)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 24740957888517)) (.fork (leaf 4424105) (leaf 4456895))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1030033819615609698666218192928)) (.fork (leaf 693292364427837485998026178568) (leaf 136904835915945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 70926084202601)) (leaf 955748349207967563039883952259)) (.fork (leaf 647) (leaf 4424081))) (.fork (.fork (leaf 58384681) (leaf 119311441764553)) (.fork (leaf 138003407855771) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 112713163448397)) (leaf 4555235)) (.fork (leaf 120406926319643) (leaf 47782756376))) (.fork (.fork (leaf 138003407790235) (leaf 136903761928345)) (.fork (leaf 61026049777679) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4268551)) (leaf 673482905652376172523805573128)) (.fork (leaf 112707257344069) (leaf 57252663))) (.fork (.fork (leaf 70925010280529) (leaf 125907840344261)) (.fork (leaf 4424161) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 112705378295877)) (leaf 139104127393965)) (.fork (leaf 85214097530891) (leaf 4571553))) (.fork (.fork (leaf 54663675) (leaf 4571545)) (.fork (leaf 44535388905541) (leaf 92919001325703))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 53025075)) (leaf 4522491)) (.fork (leaf 4292907) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 62125695672337) (leaf 43488321625)) (.fork (leaf 52883652708) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 732911281978543932467369508872)) (leaf 4440493)) (.fork (leaf 713101823203226734181224742928) (leaf 134702322327605))) (.fork (.fork (leaf 31339772813353) (leaf 128108608643239)) (.fork (leaf 4587977) (leaf 14844950634499))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 464584073995)) (leaf 103915996995637)) (.fork (leaf 58022805) (leaf 66527500509225))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1208304440598833875863278518376)) (.fork (leaf 66526426767385) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4325655)) (.fork (leaf 123709085196433) (leaf 4342045))) (.fork (.fork (leaf 141304224751841) (leaf 44025258081)) (.fork (leaf 4555181) (leaf 140204578889967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1049843277800703140339202981928)) (leaf 4260161)) (.fork (leaf 575) (leaf 470624609051))) (.fork (.fork (leaf 42334217805837) (leaf 62128917192781)) (.fork (leaf 35738356211759) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 1129071441495734758279226654792)) (leaf 53332287332425)) (.fork (leaf 4588027) (leaf 140204578791547))) (.fork (.fork (leaf 44964896879) (leaf 4358465)) (.fork (leaf 29140078370853) (leaf 970595771292620742025836265480))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 4440525)) (leaf 85214231765019)) (.fork (leaf 56187573) (leaf 113810124955783))) (.fork (.fork (leaf 4538779) (leaf 4227441)) (.fork (leaf 138004481663099) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 140204577906811)) (leaf 732911280207620468745741565960)) (.fork (leaf 99517816021045) (leaf 43433863553039))) (.fork (.fork (leaf 42334217707533) (leaf 478410187567)) (.fork (leaf 57088803) (leaf 461630923525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 1208304440598833875863278780520)) (leaf 436126442177)) (.fork (leaf 140204578660475) (leaf 24740957921293))) (.fork (.fork (leaf 100616656707719) (leaf 1109271653573446052925511303232)) (.fork (leaf 57449295) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 657)) (leaf 970605442699177659059233914888)) (.fork (leaf 53331750035473) (leaf 26941189365801))) (.fork (.fork (leaf 107211712913411) (leaf 141303956119745)) (.fork (leaf 1247920940039705215139034103928) (leaf 103915728511021))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 58384705)) (leaf 55056939)) (.fork (leaf 439213826761) (leaf 139104933028021))) (.fork (.fork (leaf 4391269) (leaf 1005262323854377006304043515926)) (.fork (leaf 5014110) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 4292893) (leaf 35736342700049)) (.fork (leaf 140204713140347) (leaf 137997233135739))) (.fork (.fork (leaf 444985893593) (leaf 134702322065461)) (.fork (leaf 140202833862815) (leaf 85221748859011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 141303956119769)) (leaf 53332555767885)) (.fork (leaf 4473239) (leaf 55530236715013))) (.fork (.fork (leaf 54696447) (leaf 141304224751809)) (.fork (leaf 101716973494325) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 110512261243017)) (leaf 139105067163771)) (.fork (leaf 4374813) (leaf 112705109844037))) (.fork (.fork (leaf 40132468775) (leaf 61028197523471)) (.fork (leaf 58186665) (leaf 76424849481731))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 443777786579)) (leaf 4473241)) (.fork (leaf 53008689) (leaf 4334095))) (.fork (.fork (leaf 4571543) (leaf 4571563)) (.fork (leaf 1104319288879598739917588643902) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 138003542139035)) (leaf 4227357)) (.fork (leaf 140204578824383) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4276553)) (.fork (leaf 124808194449539) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 5021876)) (leaf 58384685)) (.fork (leaf 127008828317795) (leaf 463107498759))) (.fork (.fork (leaf 57285435) (leaf 55827081)) (.fork (leaf 4424149) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4407695)) (leaf 473980461859)) (.fork (leaf 110511187435657) (leaf 116008879808643))) (.fork (.fork (leaf 118208171532423) (leaf 70927023825007)) (.fork (leaf 99509627953173) (leaf 4243741))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4506057)) (leaf 134705544077493)) (.fork (leaf 44535523123217) (leaf 4260121))) (.fork (.fork (leaf 450892194535) (leaf 4456919)) (.fork (leaf 35736342732817) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4407803)) (.fork (leaf 48856629288) (leaf 123709622395033))) (.fork (.fork (leaf 4358513) (leaf 55990941)) (.fork (leaf 1143928535060736335292688089166) (leaf 58219437))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 55040553)) (leaf 4407743)) (.fork (leaf 106113677861009) (leaf 64328208916533))) (.fork (.fork (leaf 4588005) (leaf 54335955)) (.fork (leaf 101716973658265) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 119311441666201)) (leaf 91819355463811)) (.fork (leaf 4358441) (leaf 4506027))) (.fork (.fork (leaf 119307280507017) (leaf 46732801155093)) (.fork (leaf 4505993) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 140202699514015)) (leaf 140204578889919)) (.fork (leaf 4407767) (leaf 56335047))) (.fork (.fork (leaf 123708011454609) (leaf 53002939)) (.fork (leaf 72019286728707) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 4456849)) (leaf 4522465)) (.fork (leaf 53959077) (leaf 48934106505287))) (.fork (.fork (leaf 51407077454) (leaf 114912858316945)) (.fork (leaf 52822711) (leaf 16084304263614980227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 62125695688749)) (leaf 629)) (.fork (leaf 44) (leaf 4440549))) (.fork (.fork (leaf 4587983) (leaf 1168690358751333830316596461656)) (.fork (leaf 121509793341517) (leaf 4260111)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 136904835899561)) (leaf 31339772813337)) (.fork (leaf 138004481728715) (leaf 4342021))) (.fork (.fork (leaf 4325683) (leaf 66528306044981)) (.fork (leaf 4210987) (leaf 123709085556937))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 137997098901595)) (leaf 42336097181701)) (.fork (leaf 31339638497305) (leaf 4538829))) (.fork (.fork (leaf 4292987) (leaf 4235779)) (.fork (leaf 139100905971885) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 110510650499207)) (.fork (leaf 130) (leaf 54712833))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 134702322573365)) (.fork (leaf 639) (leaf 44535522664463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 56875785)) (leaf 136904835801289)) (.fork (leaf 53795217) (leaf 139105066262651))) (.fork (.fork (leaf 4489723) (leaf 123709622067353)) (.fork (leaf 70926084153425) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4292941)) (leaf 452368769771)) (.fork (leaf 29138736029701) (leaf 4243755))) (.fork (.fork (leaf 112706183635021) (leaf 18144022454295)) (.fork (leaf 54494462076) (leaf 127007486189767))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 693292363247137775041065943048)) (leaf 445254361817)) (.fork (leaf 4374789) (leaf 26941055115281))) (.fork (.fork (leaf 94018647187587) (leaf 117110136316053)) (.fork (leaf 732911281978543928618877485064) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4489665)) (leaf 463241732871)) (.fork (leaf 16079734143533146123) (leaf 4465183))) (.fork (.fork (leaf 58384665) (leaf 4227345)) (.fork (leaf 55253571) (leaf 130306155323469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4260209)) (leaf 51944013910)) (.fork (leaf 4243795) (leaf 4505999))) (.fork (.fork (leaf 4456857) (leaf 136905641074869)) (.fork (leaf 635) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 7129)) (leaf 57731273269289)) (.fork (leaf 4407711) (leaf 432904823479))) (.fork (.fork (leaf 53565813) (leaf 42414448713)) (.fork (leaf 464718308107) (leaf 46574649350))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 47380054034)) (leaf 4596271)) (.fork (leaf 127007083520135) (leaf 55810695))) (.fork (.fork (leaf 122) (leaf 460288582399)) (.fork (leaf 35737416605737) (leaf 112705378295821)))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4506085)) (.fork (leaf 935920755438411884356153589818) (leaf 56695539))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 442032743119)) (.fork (leaf 61026049810447) (leaf 4342041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 97318389293101)) (leaf 448073278175)) (.fork (leaf 4530727) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 110511187370119) (leaf 70927023808625)) (.fork (leaf 56628003266567) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 56515293)) (leaf 56138415)) (.fork (leaf 52212482138) (leaf 70926889607277))) (.fork (.fork (leaf 4424097) (leaf 4506023)) (.fork (leaf 66528440279095) (leaf 123705863954585))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 53332555702301)) (leaf 101717107974313)) (.fork (leaf 69823216672815) (leaf 4456911))) (.fork (.fork (leaf 48453926946) (leaf 467805692693)) (.fork (leaf 55401045) (leaf 688339999733990172990103502854)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4555257)) (leaf 1044890913106887354728030945318)) (.fork (leaf 101716972740661) (leaf 42951385169))) (.fork (.fork (leaf 623) (leaf 140204578693311)) (.fork (leaf 66526426865737) (leaf 140200686117047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 21 6 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 91, 115, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 106115557138605)) (leaf 122608365592731)) (.fork (leaf 117111747322053) (leaf 41743278143))) (.fork (.fork (leaf 48934106603593) (leaf 990414902064898750246649135120)) (.fork (leaf 80823433846787) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 53975463)) (leaf 106113677910169)) (.fork (leaf 931005867408065628105368862776) (leaf 70926084087873))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 136903762043081)) (.fork (leaf 98) (leaf 43435608825863))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 1158785629363652716749034913876)) (leaf 4456953)) (.fork (leaf 57613155) (leaf 38521659407))) (.fork (.fork (leaf 55531042021381) (leaf 43085619283)) (.fork (leaf 4407759) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 4243787) (leaf 4391281)) (.fork (leaf 4555201) (leaf 95118829920301))) (.fork (.fork (leaf 44535388905489) (leaf 91818415939715)) (.fork (leaf 4342049) (leaf 139104664461493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x291c1e88a4895bf291c05d8a4895bb291c3b48a4895b7291c2488a4895b3291c0c28a4895af291c1838a4895ab291c00a8a4895a7291c4618a4895a3291c2fb8a48959f291c16d8a48959b291c2358a489597291c33185449593291c1c28544958f153c5234ac58ba21e6a561c5d109752b062e88332957f174420582f6957b185c5244abb8672292255cc03d14912ade4468a48956b16dc5244ab3949200a411b494f929e2922558ca490bda08da557c85514912ab62c08a48955709dc5244aa98dc22922553c3f914912a960758a4895471e5c5244aa1896e292254fc1ab14912a761988a489537291c2fd8a489533291c16f8a48952f1d045244a95949211b45234a93949208745234a9194921a045234a8f948e0e9c5244a8d949221845234a8b949216245234a8994920a045234a87949222545234a859492084411b4a83949219d411b4927924e2922540ca49044a291a53fc3b1149129f604d8a4894f721b45244a798b2e292253bc28f149129d63788a4894e717440c94a718afa117424f865703ea1df408a87350f460e4402e4a4f949e03c2537c6d9048529b60098a6385e2111a51fca3f094e09c2535c9ff0f2616542398a6909820e8c5358a3f13f2298414f83af04e20b8c253821901ea049c5314a6b84d60c8c1384a638abe298a534c9f90a062992533c20b0ce6279c4f5877694cb1ad4531c9550655298651d88af12e625c4100813d0bb6290252fc859097a222252ec8050a6a08a2522c82b148a238c47287af0832018c1eb4a4594721db406086af00c61ebc474841894ab2954488890d0b06118c42c84bd0e7a291252dc58314ab06bc52cc70f03c620ac52b8a5911ca23a452a4a5994b2091c321870f0552078c43780631312106252cc0c107ae1db451c88e30f5e260c4c2841910de155c154864294af239c4758a55914628e43d78a538d5e1db2528c26b06460e8a527c39905ae034c32e88a909b2027c40b80b90ec52936486853c94970d9420c4a458a7a29144d888890832078c0314a47904e291a524c553148f19641bd4a45921a14f44d7890f10dd290e1c7896f0cd929061c78a1b0cd928fe4248a3d8fce28ee45782c2947317442694a378bbe120a51ac2c7090528ce22b8482946305042414a2f8fd6120a516c203090528ae1c484829453168c2414a2783a2120a512c48306b605ba511c483047605ba510c4830d3605ba50fc4830eb605ba50ec483090e05ba50dc48305f605ba50cc4cb0a89285e0e08544942b18942a24a138d2a17242414a118d2a0adc2414a0f8d2a1c5c2414a0d8d2a11142414a0b8b561a52504c2a10d29281e3838694940b1a9434a4a03816a1a52500c6090d2927fe34a8163077d27f634a8227077d27ee34a83b3077d27e634a8871077d27de34a8293077d27d634a86f5077d27ce241818b015127c6241830b015127be2418019015127b624188c7015127ae34a86a105ed27a634a83c705ed279e34a80b305ed279634a876105ed278e41f854493c310142a249df8f4215124eec4c30a89276e192854493b31514017823693af151437f823693ab1514214823693a71514086823693a315143dd8236939f15142728236939b15141ac8236939710fc05449c9824a02a24e3c7d10151271628080a89387192405449c186d202a24dfc069015126f641980a89377157405449b9875a02a24dbc0a910d21d5a4dac0a905161d5a4d9c0a908261d5a4d8c0a90f521d5a4d7c0a9099a1d5a4d6c0a90d4e0bda4d5c0a9079a0bda4d4c0a9016e0bda4d3c0a90ece0bda4d2c2d50a89268e17b814f0151268617b87fb0151267e17b852d0151267605f82f69337125c17b4999831a0bda4cbc30d05ed265600d82f69327232417b49918bfe0bda4c7c74305ed263617b87a50001262e17b81bb0001262617b833f0001261e17b80430001261617b85c10001260e17b82b1000126062d3816e92ff08f40b7497d8d3e05ba4bdc3c502dd25e60b788db090525de0b7860f090525d6177816e92e705bc116848292e305bc43b848292df05bc37d848292db0dc411b496b80e608da4b4c569046d259e12c823692cb1b0c11b496386ba0efa4b0c05b077d257e2a683be92bb09041df495b87920efa4acc3bf0f5a1a524abc3bf09a21a524aac3bf06f21a524a9c16f01ee1d5a4a8c16f036a1d5a4a7c8bd046d2536095823692971f5411b49498a1208da4a3c1ed046d2516327823692870dbc11b4941906e08da49fc565046d24f612a823692771aec11b4939846e015c2a24937846e207c2a249358a9208da499c237015a1512498c23702e61512497c23700121512496c23711b21512495c23708fa1512494c23701421512493c39b046d249643287569247163c3ab492191321d5a48fc5c30ead2476159875692371d5c32880a892331d5c03880a8922f1d5c36080a8922b1d5c06680a892271d5c45a80a892231d5c16580a8921f1d5c39780a8921b1d5c22d80a892171d5c20a800092131d5c3d58000920f046c11b49058f8a08da481c4f3046d24060ed823691ff18ec11b48fd86c208da47dc129000123e6282800091ef07a400048f58c9a0002479c0010f0e0bda478c00109520bda477c1a1000123b600086fd05ed23ae00087b905ed23a600084e305ed239e000835705ed2396000805505ed238e000881d05ed) (q (ReplayFast.packedGroup 6 0x2c5c079881094bf26d44d98a5e9477288c50f820114762cf45214ba581722e92634cb9d0ec5319e200830498cb2d4c3a94c638e1a295a630c3bb15b2206262fc66107b13176564875316a629725cfcb9f06fd316e6248b5514b92db617f8b6d14b9316658580de98af2c9c4f589e5176222945eccbd903453156587835298a72c1c49f84b3026531463e186a2989f08042b94c4d828a1c9c40d4c4b93c614ec0808748989327944f381be988f2be41e98a190f15311614288d51401310e4f1836d0e3a0572620c135108d2eee178875094df0a7c5df81c30262096c01185270f2a29bc3378a6b177530fe50d8a2114a30e3c5288270987b239458f4c3b97aa1c6261cc3b5083d30de1f28b3b0a7930d6010854b11352fc64aa8bf0981f2c5c4f1844107a6303a603cc0712de2d02619c4dd047130260a28c08975328943c984c117520e8a5e2c3b5178a0b9a618c31301152ea65118ba8985f2b1c3d1856c97532ea44b7866d04e22cf4616c323040209aa615c7a3176930a655d88dc984f0fa41c3851d0e52290a612c79f0dce20f2611c657019d3086136800b12e9307e3b88472983b278c58b84bf0e91306e4f289e70c3d301e60183a30676130442e8793180e09c25c5c54b1715306659388dc982f11bc0bc4c15886a1a8a609ca6908e5304628886c503ad2f465e88792981f11345b8853a981b1d8c354847a981702141c78a3b0ae52e2e57e85e5171530261378044980f23045108c0587d219b439483869807114c100826b064609c25f8c3db1692140c19589f717e12fb65a0850307b60b8c2ca83af08e60a7c3b88bed0c952e762478b9c9737059c5cd4b998f662e6251fca3f0039296e0fd8a5a977f2efc1114b499692157a5f3cbe70f09300642e88c104e12fbe5f7889a97ff000c200861097fb090c5fdc4b10c712fe617884ac97ef10040014bb78bce10245db4bf59252243458288e511c60e4c43a873709d21a3a5f9c37f06260d2a5f8c2710f260c8c5e84bef87562e4440d4bed943e28941c782710f26147430d83e9118221725f5c73507212fa622486c497cf19b4394866497cb025c5f1c10505f126b659289ac97c30bc42c84a4187d20e1c28e872914812f7e10f857497172b2c5c54b1f963e188a5a0cb4104e12f7613185ee97532ea41384bdb88920f825ecc6cf0c592f5e2f38bb697ab087c4334bd38c36192a5e8c3a309812de65bc8816979f2be43c54a579592295a5e6c34b17970c4c12b4bc984c6041c5e3c0510a2d2f160838bc380a21f8a5e0c86b113d2efe4668a3f849a2d260938b49147e08625dac0870e6a2ed43be4bbd8bce19ba5d6cbad0a2d2eee2f38345177314441f04a6594ca1d1c0194bb78412017251ec323147a02125dac5110fb60f8408a85e71762082411f805c976711bc2e54bb190fe29242d24baf8d1a1bda5d6c0510ec6041c354847b07692eae1da810700a12ea650f8a25071e29463c98a3b14a213024d6c9ad13d627c40ba4ba78186203a5d2c8171747197404f84d911512e8635a8472969306cc07a8b4907452e7e18982e49717017c44d8b8b0c6d2e762a08b9b90e6072c5ccc5d506fa296a5cbc8a30f5d2e5608a805d0fb60e445c9c77d0e692e462378170971f2a0c5888aa512b722ac4ad84da971b2c442328aa509b52e2e367828897132b240b54b878ec605f4354874e97032e0447187af07ae29541f2865d1152136404f881701721d8a5c2cacb13f20b94301828510c61ba42558abf133e268c4ed4991890226441194b83826624940fb4b8194721db40608a5507ca197445484d9013e205c05c876296ff2d2c4374b7d8cba1d8c45480b909b2205c04f4b7b930610625bcc0b90ec52d4e5a988e096ef2c9c11f87a3158e044a5bac2f916da05925b9c8090ced2dc617f81050f61295e5798752949723b45258a5696df261c4c58a4496db20240c14b6b934a28641e982990dc52d765ae86e296d329ec4978907129e138402980d1037a1acc5394b6785e223825b2c6cf10b52d8e3058b6186260dfa5afc80905fd2d7642d86cf11ad2d6e237848c96b30a245abc6cf03452d562c88b5385e2004a5a8c305080200325a7c8e105e2233a52fc90d121e14f443785ef14bd2d3642c84bc969722240f14a5b82be1dfc0a88a5a94cb140c5324b498f2628745108b49167a19b44b78b4696930804135832304e12d1e1c7827114762d16135832296872cf43364b41840209ac19183a30676130442e87931182287459fc3e90a3a0e3a59ec8af0bb528ee51d813c947b28f403e4b3b8e7a296a52cc79d14b12ce603d8842966f15c412e4b358946066a599c319004d2cc645d85ea965f0b4c39d4b2d88c20532595c7f90a552ca61058672964f0e540474b2590a615fa591c2750dbd2c861fb80e8963f0cbc01b4b1d910a16ba58dc2a50e152c6621b811c962f1f1c27a4b1583be18fa589c36300c12c4605e876a961f124c0c34b0d8612005a585c8c50bf12c2616e873e960f201429a4b05843619fa523c467148d2c0e0aa8a4696031ffc5234aff8a5e291a57ec215148d2bee33d8a4695f3291c1bb854493c7278c5234af78942291a57ac199148d2bce18b8a4695e300945234aef9172291a576c5e9148d2bae1688a4695d31ce45234ae788be291a572c149148d2b8e1228a469493291c3558a4895c3) (ReplayFast.packedGroup 6 0x1b2a6d0c489028d367e244820c9b3b0c4c2738a269a370c4c1578d1a9b370c4c34489b89b330c4c35688f09b2f0c4c0574d958626178a6c9c313082d364618984249b1f0c4c4534d8d89d20bf44ba4d8b89d21e9c6614d8989d21dcc5394d8789d21a626c2c4e9045d360e27485b89b0313a407f4d7f8d16083c13d4d7d8d160e641fe4a598d16216452c4c7d90de166419a8120992321bc2cc8c9118f935ee36787bd144d35e63678011140135de367882515c535d636784ab13b535ce3678221137135c6367858d157d35be36783c29adb02c44ba4d6b82ee25d254bc189152d35a60e989349acf109c49a4d6581f6330a6b1c40d198535863758cc29abf131c6614d5d89c2330a66bc35519ad356e35b8a729ab3014c5394d57821e289a6aac29b144d354e2158a269aa31d945004d4f8f12276a6a6c8911a35352e0ad89b89a9320344dc4d478a722afa6a2c191101d350e39a80869a830f3c1764d3f81a60b5a69ec39901e134ee346829494b722a452d4a538876294a614c7cd14a70d945294c73960e1bb42c8828507521a240098479080626e262dcb1d18b52a465488c72981f2cc46074cbd962232f262bcb3118ad30d658e8c34984b2c2c6124cb9956e32e25c5cb1d12ae285c5c54b83960e2e0a617cb0b185d2c9e5938c289a732c9c0024d3796561a0a69acb31009d34ce59882bc96432c841324d3196420f9a697cb210d8d34b6585884e9a572c342f94d29960e11e2693cb0710293496583853e9a472c1c3a64d21966615aa68fcb0d0555347659587d296272c4c0734d1b92321c4268ccb070e35345e58684689a2b2c4c25a4d1396161b42688cb270859343e59b86909a1b2c9c3814d0b964e0a72684cb310ba5341e598871e9a0b2c2c1ba4d03961601da680cb31089933fe59888a496532ca40644cfd963a226a67dcb1d037d33e658e804499ef2c2c2b64cf5963a1322478c8f107a933ce59b854299e32cdc0524cef965614da676cb0b01bd33ae59b82be99d32c7403a4ce7963a0dca672cb1d1071338e58e81ee99c32c841d04cdf960e07da66ecb1d0ca5336e4ab874a99b32c1c3ee4cd791e21c4a66acb070895334e583851299a32c1c0994ccf964219e2666cacb00bd332e58e861e99932c1c0b24bc995622f22663c9a1160a1c8264cc9e319312cf64f08b3c998b25144ad4cc3929e06f2642cb11190930765778c1c98372c7460d4c49963a3122625cb1718952e3e4a28b8e94af2c4452b4bb1964e2ec2630cb3718c133065858ad694e72a0c5394c7f961631fa638c93b08ca31c2631c9df18c532966528348997f278c5778c9895c32dcc5708c46997b249c55588aa96e72be44ff898b13d2279450c8b6b053226941e9821316e61224494854709092f7e08a87db0ef9311e4bb89e913ca2dac6238bdf073932ee200851899732c9c40983df11b92f2658b81f909a9325e5638c9694bf2c4c36e4a39974a18e43b181a9096213c451c86a903c611ec52f83b51792057a65bc2f10ce132d6217877d0c4e195a5bdc60b11ae0c4c36787590956276c4d1892909092e5e59080d491d3268c2424c7d8aae091c1eb8c7d11d223945cb4c7d96f631f2620c68d0dee0d346204cad8046096c51dc13117e3070c5dfcbbf01320b8c5f8826b14760f6c6568502973b2e743b14cb385c60eba5d2c763174a2932658c5cd195f01e4537c49f18d311742be8bfb97f60d7c6344a69823232ae6558a6918f629ba656cc7b053d32ae5d48a6897f700d431c832d17f52e065c08639096226341214a5582be261452a4b8182be26145c04bfb9486090a51ccb6f048523ce4798bfb147123ce4c582429697057c4c18a5598fa0f9452a4a3982be260c5c04a5394a628e2654cca9169623cc4728ca6995323b4652886e994f228c5224ca5994a329c05487d705ed329e65387570e6602a2653c0010fe20bda652cca5194e000429182f6994f1d5c16780a8994b02a409682f699472c4c12f87c8994324ec58889270ffa2a7c26d4c9f966e08c2525cb6f03c626344c585b311121f34525886e993b261c63e8a5507ca057a64dcb331075326658b853a992f2c9c4f589e501f22bfc3814c6596222b245838c650e9932562a882ec98f725cc4b88c7a991f2c2c0f94a9192ae2a0c5488c8e9677057c1f28b3b121a14f2526c15f13660f9459d8a4c99270d041ec4b9b81722e6a62fc88118bd2b5e32a8ad7107925464a9895112d211dc21e4c91911213e2637c7b718de18dc367854b0512264a647c74b151e05ec5398455049d323642586351269322e26e842099131bbc44f4c878cae1df2642c927039928f651e82709727021c32b8b929907288c478824302be2e0431c84b1010e1cd43be8657113e21ac489829e99032c844f389e904c931fe1f98a8f0af1318e5888c6296e7276c3718b7307d529a628183db05c602640e1813104b6008c29387950db219bc12185e714d20f8423985110b2a0d1263ec0c107ae1db43d788e3147131ee5a08c79987e2d0a63bc4b103b131d6454865c98e7255c5888a831156042442587730c0a29cc54a874a97572eac28b4993963a226c4c984c892b72c44493895a98e32c4449381a5155a0732637cacb0a96017a636c9e3162e1d225a2c9e913ca28642aa86e294c329845a2827098d706a42784a43930e2e040af4b3d93c6))) (q (ReplayFast.packedGroup 6 0x33ea75cceaf168d3ade5258eb316993ad675a89b312262f0275aca4b169a30345d58eb3921a2f72758cc0b189e3abe4b78b429d5b35f4755c90d1bc53aa6483885f1ab93a9e24e82c91d4b2d0c59f4e2f9c5e35f2751c91314722cac4f589e5018e22c47438caf17623a865338bcb064d3a7e4b4862107b13a765f28dee9d37114c24e82c914813a664ff8c1317a212741648c7918593a5e2788bc117272e4c0d44e959756379a749c98d16de261c529cc7d11ce23ac4768a529d23003c7204e8f8f6e3a22746cde7181a2eaa745c9f916493a265ea8dc113ce27944c38c49158b33d413c8ac498d72eac6a18c6b18193a1e5378e8592262f0271ec5031d0627e471e4e83922632c2474cda71252284c244854711d13a0623b8d589c7727fc4fc8e3a9cff25545d04e7d942e01646f54b2993d6279c5944e7b936226bc6b84e79987e140a73bcc7b0a0539d64a3894b1cde2f12739c8a3009a32946d24e7197fa2de271cc9411c7139be60a8c0c94ab26cc6ce4b4b993a2d2c52a8d709cdb37944168a589cd716544aa8b4917422ea42814e698e5a065463c4b5d95e607844ef8299134a28945b78c5d14ba1c9c4cb88d7002635e45b38b5d140a37ba5aecb0713e627b450b89a505322d743a64e6783c21f2c6be8c909ccb2fac643859517820d1451c8bb917ad2e5624a87b7047e33ec5d886d313592fee5fd800f08ee2e52538ca7117f5398e6008bd29577321c63480e117d534e655d8d389cc31b9c0dc8e5f97be2faa72ecaa719d9396e0a98e009cb325a46b34e57801e2f7a72acaf51321394e4868c369ca3392452c4e4f9a7a24346f14e4d91ce23ac725c8a31bd939264868bdc996332246588c871c8f350c51c4e458f22384a721cabd1c2539064828a7f1ab1309e2298c26964b25546114d399a722c9c1dc8b249c7f2de45d14e3d92aa32ca71dcbd312aa2e9a712ce25180138e644e8c5e9c6f292c6bc498993122d1a71ac9a71352323a719c97312e238c66278c0b1313286c5a14c91992226242cc85b3024126264c28989148938be5d68de69c5b27dc50b8b7a9c57182c0098d9114c631543848c8e9c530f8c2198d2314da323a713caed1be538964b9897108a62902711c9a50bae29725f7cb1d15922fba62ec9df16223172637ca1712ae31ba614c04d08321ebc43783351851294e02684190f5e166401c8a52962f2ac458b831b09a9317e4b48c5e981310e458e8c08979f25dc082884d179d388650984010d2e23a270fc929013a05a443a4e1d8912200c0494e1b94260c4c3ac88e89c3324a42bb83b710e9336e54284e90c0a336a70bc9770d9e0fb45e74e1594261b3c05588e89c272a140b68cda950f2a1c0db85bc9c2324a411588749c1f25dc0408bce9c1b25dc2ba8bce9c17284c1e088e895af06c4585864108662b5a4a8c661120a25425bac9df16222bd44d28ac9160e16c4211877b16ea08ca626cac9162210e46264c43962e1b946214b8d924e250c5c64b0993522c241394e0993522c242bd4b1b9636279c3344e07924e2c441a74e05924e2c443184953924e2c444554b1f92a62c7a484cb0912121d7a701c927162222aa700c9271622136a6ffcab1162e13526fecb1713c611d26fdcb1713c6204258acb15068d37e658a862a9bef2c5c4f1815c9beb2c144d087e09be72b24588875297132c445c44df195922c4440d499196222b244c84def96222b24119490b96222b242404b25964a242c43c4ded809a10643d785b3185130f64a98c3c999b255c08287c1199937ae4ab840109de333252dc9570d9e18dc6664d3b92ae045c6664a698ec605f453485510c192e6e3b18b9b02f932563b18a6919292f0e46882e71a762f0a61cc8d105ce30e452d4bc791a234ec5e34c7591a230e463a4b9991a2027c5cc4baf85ce2ebc1a6844e9bd30b9c52d809f09b12f760af8bdd0a7930de61b815e988331040af4de782be098c16b4de582be0f942314c2d985a09c25cec27105b209fa659c32b00661ad43a34b4986560a7c5a48cb298470cac0198b490c012e865d0832a974f2e9c1954caf853e10bc657886b009128fe14f8033147e0eba5f8c29f07b632ca5e0cbc1053d32c6658828d053d2fa608a81d717e22fa2537ca6f03ea04525edc11517e22f6a51dca3b0ade075a634c1d7184631a2656c24300ba32b43fa80e498ef090c3518c7717392ef61218bbd01c9378e015853c97cf2f9c1c74c4f989e02125dfcbbf099e10ba6f0c627085d2fae02e8beb17f52f4e5e987929bbf1e4c01f806a9bbb00cc1ed8600995700cc3b88746982b32ac60a4a738c8e0f745394ddb8c8e1be2477c4dd00fe23ba6ecc4dd018a29ca6ebc4dd1125375626e85c69ba713741024dd189ba0752513c1050e02289a500c105091628024edc10507d6276a6e7c10511bd373608285289b9710040c08a009b93100406d89da91e3100441488f0957f10043428abe9b8f10042864dc58802167a6e1c4010c5d370620083969b7f10041ce4dbd85e20c0c5004dbb85e2025455f4db985e207c26dbc2f10d3936d61788206926b02740888934998702741438cc29b6702741278a729b6302742ce4daf813a07124bac8410eba25d26d6c84103cd36ae420859a9b53210414b4ae3891207745714da789121b344ed49b9891211c44dc4da58912056455f4da38912) (q (ReplayFast.packedGroup 6 0x2c8c5958ea313ce26344c589e516de1e7c75b8de31a9234f45ea8c7d129207fc5eb8cfb19ea221c5998ec89d973b546f189bb13823b2c4de89c11376350c6438c13175229ac1a28d2b16462cac75188bf13ce27a476e81ff1a553b767498d7f06223784533806f197634bc0ce8c109d972f5c744878d00de299c6f08ed91d2635fc3958ecb17bd3b6e0d484f1181a2eac6f38eb70f3e3b5276ccc13175229ac1a28d2b16562b1276bcb2d092a357453e8bde9dab27fc5e88c0310f630b44878a4b131a2dbc69e8d7d18fa29d4553894911fe35745e4897f18f13b267648bae9da7350c6438b2310020c844898bc113da27bc69a84d71d1207fc7324ed194d60d145dc8b23165626344c586e51002352474481ff17ad3a8639681951d492b164de89c11a862ee459189e713d227944c381ff0fca035c5eb8e8b1822367e3cf8d2f026e07f46cf8be1158a33ea767cbc51d932a947014d2b9a563b24766890d1d4634f46f38de3175626cc6068a6b09e20d140d48bb91a86321c76789ff1d46243469e8de31366244c6a18c871782304c5e88a6b068a27044dd88bf16563a846a18c871d46243469e8de3136629ac1a28e831c7630046f38bab1d8627044dd88bf165627ac4f2879f1afe1ae41888bdf1bc2299c2b38b571d953a86745883509360b142b08d7f17be378451e8ea1192d3b3e5eb8ecf1a563a8c4868d3d1bc626cc7418e3b1802379c5d58ec3039e29ac4e089bb117e3b24595879f1afe29d45538d2d104237845338e8f00dd3b3e751890d1a7a378c4d9891317823b2435f8e8a9d9b3a0c71d8c01149627fc749894911fe3af431986291142300c7618bd11756379c75b89751afa1e7c74d8e3c92eb36ac4898a75154e362c5e4897f12e93b2e5d88b2d16513aee5248cf0926331ec5d48bc09d4732546204ec99d923a8c5d581a909e23032764cec91d462eac7378d2b1d0638ec6008bab1d8624c47498c950c663af449f8bc69d93244c6a18c871d462f044d98c9518823a0c71d8d2b18022eac7618633121a378c69e8e931d7a24fc5e34931992a310445f8d3d121a378c25f86e51afe3a2c53a8ea899ab116418a87791c61334e669893119a93b0e7418e3b13fe300c7128bd1181a304c27881a91a86321c5e08a1f1446309a751cd2b1486292c4ff89131bce3adc69e89b31376270474988ff1d4634ac6f38d3d1d2618cc4a68ebc9d47300c5e88c131782321c6a181a918a212fc3728d7d1c7a29d47518b2d1b1622844a68ebd91fe337a695cd2b13fe2f4464a8c41175229ac1a28c7b149630b475e8c3f168e2d0c7618bab181a13c40d48d43190e2f047648d2b18f62ea44ff8bd11d7a30b461f8b431d862eac60684f10352350c6438bc1192a31045258ec51d7634ac63d8ba913fe2f4475e8c2d187e2d0c7618bab181a13c40d48d43190e3a645e04ec99cde03cc10b81571d5a3a2c0638bcb17bd3b1e4b483d8979726946a18c8714d60d145dc8b2b131a27ac4c589e50aaa2ec43c683f1064e36fc4dc8bcb168a26ec4e0842314ce2f5c1628de09d8b27fc5e88c2d187e2d0c601887b154e252c5e44ec393fe2f44601887b1d6e350420180f31d862a9c4a58bc89d8729d45218c1518a206a46a18c871d6a3aa47454ebd93fe34ac5e88c2d18062ea463d896f16863b0475e8bab1d7e350275ecc95188229ac1a28b2b149626344c58c0d1cde13c4079821702ae06a46a58ead1a86373c6438bc11d16031c458806d17be378451e8aff0f062bc42b18c9e9d833b045968ebc9d8327fc5e88c03175231ec76082eb1d86350c6438bc1093a3a2a761c1a909e230345d58d4114ea25fc4838d5c9d8327fc5e88c2d12de2d0c64a8c41175229ac1a28b2b149626344f5898b13ca3b0424e8e8b0a62100c75b8d9b1d5a2eac193834b181a2ec42788b39035234d46a181ad190e2f7c3958de09d8327fc5e88c03175231ec5258bc1190e350c0d484f1181a2eac6f38eb7036235f453a897f120e357275fc53316513af64ff8bd1192a31046018ba918f6292c24e8ebd14ea241c6ae4ebd9a822eac60684f10352350c6438bc11d773a2c717c53108063ab26a0ca4b1bce3adc0d88d7c9a573a0c71d8a4b182630046958c131a8227b47178a4301e63aec6098eb50d7e305275dcc871a8606a435f8c509c5f244c75b8bc11756321c6a181a909e23032695ce3d0a62055c20189131d6e2eac64a8e6f18823ab46068aa709e206a46a18c871782287c5118c2710f6252c6954e09954e252c5e44d2b9d0638ec6958c00965329d44838d5c9a572f245a18195167d35066098d410352350c6438d2b1366244c5e04d2b9a8206a46a18c8718263a0c71d8c0112262f0450f8a231a56309a6d0cc87182616541a28913178232546208a1f13de3a0c71d8c011656292c4f589e5130e3ab406388b100da2f7c6f08c0b17620fc41938da117962ca453382691c1134ae6a081a91a86321c6098913178232546208eb51d0638ec6008a4b1a56305410b8ead14ea3aa2695ca23143e3a9a6a0cc1309e23ad46438d4309e235046208c131656292c4c689eb1316279451c8d2b01e6085c75680c71d0e2ec44dc83f09a5713c46098a4b1a5626ec0d889c11d4638ba695ca391826244c5988b2b13ce26344f5898b13ca35246cd8bd5033e0c9c6958bb101de3a1c24d8e650846) (ReplayFast.packedGroup 6 0x3ab25e5cc1313fe2f4460181cf1db638247458e2f179629d45538c589383116418a8ea49d4f288c7534ed39bce35f2742ce8518d125d653a8e5d0fde25d43334edb9db6292c4ff89131da626cc5e08c871a8606a42788e95181a3a4c5d58de713821b9425f8d7d19a61f9471e8bd11806063c5944cd392263b6c76989b31782321c6a181a909e23a547498a4b181a2eac6f389c1097e35f453a86e5120e382464e89ff19a6300c5e88e3d10be362c4508ebd127e31d2669c911121e18cc0e78ebd19a631fc5b488f493833b4c4898edb13662f046438d43035213c46068bab1bce3a5474989bd1382241c7048a4b13ce27a475a8ecd12922c8c3f280d703fe31a47328d2f026e07f46d18be11a2e321c6a181a909e2303448389ff0f3e38f45e88c0302163b3c4dd8a709a2f345c6be8d9f14ea2a9c19e8ced14de199c33e8d8a937729f433e8d5c9da7243476d8ea31d0638ec5258b4d1bc62f7469e8bab1d2630046cd8ec31da624345258b4d17ba2eac7418e3b18023b0c0e78ea31bc634f47498edb1c123b344dd81ff1756366c3f28e3d1d0638ec6008ec30a1e3b740d484f1181926ee7568a751cb93b4e75a8ed30fca38f44008ead031e2ca2769c90d14962d345ee8bab1d0638ec6008ec30c66253475e48f591ea071a562caff01ba373c6784edd922616541a28d43190e2f044f689ef1db936862038c18973f2e7c6984eb59486305462881a91a863ad46434d9b92623b646064edb9db6366c60989ff17a2300c7518a4b1b423a4c3f28e8b158a1b944008ead031e2ca2562cedb1b36368474987e51d1607fc6098ba914d60d145dc89ff17a2300c5218a4b18a239bc0d48bab1a862f5c6f38eb7158a1e7c19e8d7d17be19f45944da1921a27fc6098bd118063a8c45f8d3d1d2a378c60a86e5097e3a2c6bf8d2b94ea3aa276dcedb182627fc5e88c030c66253475e4edb921a366c6098ea3117e3a4c69e8e951bc6305437284bf1d1635fc4ff8bd1180629d47544e9d9d3a306a5f2cdef17ca332a744ca771dab24147404d9b9b363a647454d9b9b36304c4ff8bd1180621ec6168e091d4622fc3cf8ed51bce2eac60684f103523a246bf8ecd1d26252476d8a3d18262ea45358345177234aa744cc1313fe2f4460181cf14ea3972695cac503fe2eda6cdcc13175229ac1a289ff17a2300c43d8c2d1d46292c5a6898d131624346f18bdd1b3634f476a8bab064e3a4c606894911fe13c476d81a9147a350c64b8bdf14fa19f46ae4edb95522f245a1801f187d382652189131c123b6c6958b931d123b6c7048bca9d133a0c71d8c011d6e2eac7618e891a563b6c70489131d46292c6a18c871d6a2f044988c1513da38f410b8da11d7e3ab2744c1a909e230325c9c9b301e62e4a695cedb1c1234ac5e5851b1d152f2e0ab84031cde2eac75b4edb922634ac76d8bcb1d122eac7608bab121a243c751898d16de378c69e8c7d1da606a42788c0c9d1334ac6f38d3d1d113b064d98ed19782303476ccc871db213c2769cd43190e24c43f28e3c9d13243c5b7898d027231f25e5cedb1d0638ec6008e09121a243c4898d2b16462cac7518a43149626344f589e516de2f2c75b8de3175634f47618c7d11fe3a246a18ed3190e305475a4e89835228e46288bc110023ab453a8d5d165a07fc7328e890f1a2ec433e8a6e979726cc3728b9397822e4c6284ed99a8606a276dce09121a243c6958b2316563a8c45f898d13fe27ac4f28b6f18262ea45e88a6b18060d145dc8edb18262ea4704890d1a563a8c76c8bab181a39bc27886e50352378c7688bca9db338244878a43131a2dbc6f38eb71a7a1b9463e8c511db206a276dce8b0fb2023476d8bab181a39bc27881a91a862f5c6438ec11376270425f8e890f1a01bc5338de10bba1fa44588a3d17be35fc57f8c7d1a1a23fc5408d5c9d833a8c4c68b6f1bc634f43f28c7c9db734ac487898d16de379c69e87e518f92f2e69e8e929c1334ac7048bcb029638f25e5cbcb1db63b044988ec5190e31ac6a04e0997963b6c7418e3b1802244c2018e2f1d6e2eac7618c0d10f613c40d48d43190e2f0450f8a231c122d0c75f8b3e97973b6c4ff8c1317522f447608c031d8a2d1c6a08bab181a13c40d48e2f1d163aa46a18a6b068a29f45e58bde9c5f3a8c7178a4a9db7243c695898d16de3b6c7648edf035213c474a8c7d1dca244c76d8ec91a563b7c51c8bc1035213c474a8ee11cca243c5b7898d18fa2c8c59580d718d2367c75b8c0d17553b963f28e3c9dc72cb424a8d5d14fa29ba6cfc9e713d227944c389c1137a367a770c90f1a5626345b781ff18f93a5669e8c0d1d293b7e2ca83451d0638ec600890d121e244c5958ea3131a2dbc6a18c87178226cc4f689ef143e288c6f18c271a7a31f40ff8edd029638f276ec8ff164627ac0c78d5d167229f469a8bd917693b2676d890f122634ac5918b2b13ce26344ff89e916de2f444988c03190e18cc0858d43035213c46068bab1bce3adc69e8ed5138226f463e894911fe07fc7328ecf0dda2d846978c690fee3462767cc9d13ce279467d8cf5110e2ccc7674edb9a563b6c0a58e8a9d972f5c0d44edb98263b6c6098ba914d60d145dc89ff17a2300c4868d2b16462cac75188bf13d627946a18c871d962ea45358345177227fc5e88c0302163254486890f1a56)))) (q (q (ReplayFast.packedGroup 6 0x1884601875518bd3bce3868dee9de3305c7074eef92d6390a670ca4b169a27fc59182990bae108c71e8e851dbe2f446cd8621180630b45d589410d261d545ee84ed110233841ec8b4312ce30fa47acbb3185d2db64f08cbf054e2db24bace831c7630044ba8ec317563ada4f5c9eb11ea327a4bacc6b1d0638ec600897512263adc5c98baa9ddb2acc6b34d579556251c1c68e0292eb042c7718e6113c231ac704898d13163adc64a8bab1b3638f45e38299167225d43018c17083a36ac6b9497592822eac7718e0919322a645768ae514d22ebc3fe80311909315e4a380831c052a862d88c1a96272c4c5508a689d8b319c7064ee98f3237d2670c0890c7a03f46704ecf955a19ac7014e6198d63aac7308ecf0fca3a4a755cd3d1d56379c4898ec117553b3e7308e831c763b3c31985cf1c4a3a5a767cc6b1d9e3b4464e8bab1dd231d274aca7b08ee358e5398d629a2f345c51e4ecf9d0638ec6008eb71d9e32545e34e9788b20c546104e858b2a0d147424ecf9d6e2eac76186331d9d39866358e611d2e26cc74a81391d253a5e7558e93027239824f5c9e713fa27944fc8bd51b8e33d462482791a4139867308e831c76300477189ff13d63a5c73049eb98062f4471e89eb1d4f0db453ec441184d39867418e3b180239847618bab1d6d3af64898ec093d731ac4d98e951d263b0c5d588ff1bce114c70489eb13ca3af4450804b14fa3bac6e98e871d4e2ec406e8b570c5a340468487cf07f63b146134ebd9d862eac64e8ee918e93a9e595861d03723a9c6274e9798d63b443198c9d17563ba463a4917922e3b0276dcaed1db539863198eab1d2625344808cde9d573a8c7558d3c9d9f3a8c4868e611d9d29f66358b2d092a362c53e8e8697971c346324dab93da27bc6994ee39dc631ac35f8eb4922b24547604d619b563582771cc6b1d6a3b8c7418e3b14823002771cc6b1d6a27fc7718e831c7630045e589b318d63a5c75e4ee39c7a2f447348c2c9da326cc7684ebd9d0638ec6008bcb136618cc6358eb5129638245258bab1226379c75e890713763a1c7718c57165606e44ba8d7c98af0a644d989ff13d627a44f28bb118ae1e345fc83fb1b7e2dac6ab4bcb98d63ad44898eb7175606543968bca9dd719f453e8d8a9da3244c7684e9792263b4274ace9512263a5a774cde71a7a3b3a771c9ed17823b8a520c453032a1cb45204ee78b62316a770c1950e5a3082772c9e713ca1edc3738cfa9dbf244c7324989985a0b2424e89889d93250c5528bc89d7330b42b185071d71345e4598b469d7b379c69e8ebc9dbb292c41a849b1dba35f2635ced718d5367e57d8e169dbb325c5ef4c819976320276bc9ff18262f446a08c2c9cc3378c69e4d0d9a1a30b2635cb391d16304c5d48a6b068a27fc5e88c03193a31ac73089bb1dae3b744ff8c1317a2187451e85e1168e2c0c6234edd97be350c0d484f1181a31d276bcc1313fe2f4460186331dae27fc6098bd1180639844dd8c6b16563a2c0e78ba914d60d1464a8bdf0c3a06e451e8ea7178e379a730cc6b182627fc7458ba914d60d145e88c2d1806382452589e913ca26ec7308e691dba278463c8a3d15e218741418c9917be00346a18dbf03522dac2788b47181a3afc521cbab1da531e64ff8c1317a231e46164c6b9d1631ac14c8c1313fe2f446168c031c12290c5258d9f1a8606a42788c0d1756379c75b8e6918a227845708b4712de3afc5a18d7d07f6345a635cc1313fe2f4460186331b3e3b5e6a181a909e23a5475ece93129a04e475e4d9f93fe304c5e88c031376241c7458ba914d60d14704898d13d6262c4f28d9f1dae2f7c3e78bb107e203745ab89b90c5a34241fd8a271d8b2c0c5e74e6193fe304c5e88c0313763a2c3198ba914d60d145258e6116563a2c6098ba914d60d145dc89ff17a2300c0e786331d4622fc30e81b9067a28f47538de71756303427881a917ae3b146bf8a75155e33b2730cbdf1a8606a42788e95181a3b3c7628bab031e39846f38b291af93b1674981ff1d9d3a9e5258d7d14ea3a9a68bcd17197d367e4ff8bd1180626ec4838ba914d60d1470489eb13ca3b5c6cf8bde9a1b094c0f58eb89dbb2cac7458c13175229ac1a289ff17a2300c0e78a43149639bc6288bab0352379c6a18bdf0c3a06e451e8d7d155e29d46764d9f9a022f665ec8bb09377241c4dd4ecf9d2624fc75e8e929a2f2dc46834dfb96a237ea6d1ca791d9b204c5934b699026339247aca311a0d334e37382a718b5391e7238c2c9d3317841418a3c9c8f0db42208eb89d4f2abc6764ebb9d1e135c6804c798a3e178463c4cf79d7633da717cbd519f531660768d2e9d372bb464c4edb982e32625e5cc0d09e206a46a18c871782287c5118ea49727303427881a91a86321c5e08a1f144627026a0c459062a31e2704ce091a8229d45c98e831c76300476181cf1796366c76d8ea91c7a055c72e8eb497272f2c76d89131d0638ec52189ff17563adc2018b931d36244c5e58bab1d6e35045218edb172629d470481cf1cb93a6e6018bd11c7a3a6c6004d4197963b6c6a08bab18b23ad47418e3b180238bc6cd8ea71c793a167428c111c8d3a9e4898c0d09e206a46a18c871782287c7534bcb979627fc6098bd118063a6453a8ea89d332f2c76d8d411756316474c8e6e98b33a8c52580f3042e) (q (ReplayFast.packedGroup 6 0x31ec5d48bc11d892c0e63d8ba91782321c6a18b8111e62c0c7a48c2717fa24445bc8ba31bca2d3452c8e4d194e29147448b411cca324427b84231e960f8c79f8de916ea3ac42f08b3f0a3e2d0a7a5cc871a863bfa7a4cc0106753d1e63b8e6d1d7e30fa7a2c9df01e62bb46254f438bea2f427a0caed13213cfe5fe89a514ee24140858ca11ab22e6c3598b29161a20b46948c7703062784572851516be31b2762cc871a863bfa5a0ca770c66240449f8b40960731ec5d48bc1190e350c5fe8b79174637945818a5896833564465855919bd2c0e63d8ba91782321c6a188f317022ff45bc8ba31bca2d347268a45194e24444bb8b031282241409c8b410c66156466f4b0399222d047448e6509ee108c77f83e3120a269453b8a191c82356453786b30aaa2c0c5948b0d16723b1469448ff8e4a191447f8cde9e732a7c79c4f3d82a612bc7024f3b87a6367a4bec93d1446287c798862111020f644be872d1d493ce63fe8c849d4724fc7514ef5927e2c8c2288ef49e6f11942578e0495272a4c6c44f35955e34b667688211a593cce5118a1f184e3cc66448cab144a30045e94f2f8c2a2c5a796cb5f18953cae2ca83451772244c5e089b5136e329c7268f29177a13c2726ce4d11da2dfa794cb4d122624346068bc1175626cc5ee4f27887230d46048e369e4b069c25c8d1a9e47244c5e08b7d14993c6e5768f1a9e2b03cc78a4f21965633ea5aac9a5084613dc3698d2716aa33ea5a0c45316813c7e45b8991172234ea603c453180d396e49d8aab1cb53c6e78d8e269e3b37cc78dc27912153c662118aed0b62317278bca6f172b0cf45ca490999da34b441089089e2b2bb46324f138216380a787c2171e1e348a788c9a5053214c452e4f0f98ce2bbc786c00d18d93c2e2118a5c9e13285c2a58ccc9c7f38fc52c4eff921a2ff477f4f0788ca00c47024f059896354a781cb4d1c7f38fc6f24f018f96295a77fcb7d186d3bf653f82e91ab1284e5098a0d1ae93bee4518c289d471b6c7514eeb953a2c5a77cc10b1ab2380c58c8b3319f93a0e53f8e829893341c13e8d089373300c11a8c19156e28f2741c2e91b1204244ad4bcb95e62f2a726ce4d16fd29b60d8864115ae29b4691498b97fa24446488b4d16f22e8c6f24c919c9a32426f1cbfd16f13a8e1338cd09c1338246358ea3121a378c69e8e2b8ab23a4a5b4c6b916d138266358a4b169a38247558e931c5638247558e93120231ac7518a4b169a262c7048eab1d2624047418e3b1d6e2eac6008ec3129a04e43198b829317378c5ee8d7d12d204e464a890f122224741b38eb513163b7c3db8bab1d0638ec6008ec30c66253466889b916721b9c5778bab1d0638ec6008ec30eaa042c6358b0d13ce279464c800d17aa312467a888716662ebc1ec8e0507162f1a715ce2b120231ac4ff86b11c7a2f446018633129a04e45c14e2b97ba2eac6cd86451c7939060078e409caf180c6358b0d167232fa4dccbab1d0638ec6008ec30eaa042c4ee8bc7175e00c4702838b07b1262e5d58e831c7630047618633027225344808cd11d02071c2598bc69c13382448089ff18262f446018633175229ac1a28c9518d63a8c5258b4d131a262c09c89b91c12304c4ff8139129a24045e88c030c662e0a4dccde317ba35f45d58c0d09e206a46a189b9121e244448e83f1178e31e46298a3d038e325c72b8d589c133a4c69e8ea3121a378a771ccd10db63a1277acc111d9f1b6c6684b9f955a28f265ec8871d3929d6409849b19c9306e36a8e6192d6384a4bac41d1a6531ae63589751da2398464e8bc5006232747308bc514962eac60d8de71afa29d44838c751282244c4b48cbd0f6a04246d88d8b09fe14cc0c78b9e9cc339844d28c6b1d9e3b7c77a897513663b8c4f089e31c1227fc5648aed0b6238ac52e4ecf92ea31ac7688661183625a45258c9d1756244c6f38d7d120e29d463a89411d9e39844d28ef512ea26cc77189e113c638244ff8ac915da3be464e8c75128239844d28a4b12ea2eac60d8de71afa29d4483866112d23bd44d98ee313c23a0c71d8c0118d6382442289c71d0a31b4310800d1b7e3bac64e8c7512821d5462f4eeb88a622041ec882f1dd6362c7438533168a2cfa77cce2b1a4d3b3e5e28d57071a1ed40848db11b1613fc2998b9f99263082715c8d703062dec5af8a19189635ea60dcef512ea3b8c73089e118d638244fe898713f22bbc4d28c1b12ea31ac7688e091dc639844ba8ef5134a2bbc4d989e11d0638ec6008c6b193a31d44a089071c562f145cf8755105e019c2298eeb19163a1c7678ac7189e03e464b878d07e2319c5d98ef91a4d2e7e64e89751c562f141c68e091dc6398477a8c75128219844b489e118d6279c4f483d9166a188459c8e85173e32fa60dcedf054e316c52e858b0c16004c0c18d9117c236e45af8c1b18da348428a8c5518b93be64e18d04973f21145cf4e2b9c123b8c73089751dea269457789b313c23a0c71d8c0113c631ac4ff8ac90e1a38ac52e8ac703062dec7438b5f143226ec6258c269c5727f44c38e2a9def3724710c9291c4138ae3868c5d1c56297277ace6118d63bd42118ede9deb31ac77a8ed112e93bd664e8c751dea244c7308c6b0bae3a143108ef71d2e156a77bc94118bd3bd664e8c751cc231ac4ff89410532175c71e8e8517a2) (ReplayFast.packedGroup 6 0x3d8c6a14d45990e350c77f4d5f9abe16541a28bb9177a13c46a28f59121a30dc2ca834517722ef42788c0d18e9351677f8d43190e3ca47bb4d5f9e56321c6a188f3170230747b3ce4d194d3d667ac8985121a30dc5d1891314f616541a28bb9177a13c44828f671dfe30345bc8d43190e3ca45e08e4d13da27bc4d28d5f1a8a2d7414c8995178a399449d84771eb935167b389050b2a0d145dc8bbd14f63d644868c3717462de477f8d43190e357c4898bc1144a32c46a28ddf173a287c2788c0d1e662fcc5128641120a3df473284771ef22f1449d8f5d9b123d727bcc9e113c63de27abc9411e0d357e4898bc10a62357c7994bf397e631426afc85f12262c3410b8d5f1eae31427acc595068a2ee45de84f1121a30dc7b38f591dfe30345d58e5118ea244c5e08a25196235146ef8b9d143e309c6008bd30b2a0d145dc8bbd09e230347918f611efe244c53d890500ca217c74b8d5e9eff3ccc7bf8a25122632c46a28ddf173a287c586815717ce31427bfcf7f0532269451289f313da24144f189e115ce235c7b88b65178a24ec7b78b7b0dc625a45658b191eda2e9a7bfcc51105a2f9a7accc871a863bfa6e8cc8b1ba637444718aab1eb131b65a88c6c97cf244c5f38ee102052f9e49e8aa717922f9a4cac6410dce33fc26b841d18ce2ecc69489951ebd2f9e0ca8be69ef326947bc4f7d934a108c59c8b6c9ef73d6c6504f799ed63dc44cb8d229ec3078427b8bc51ec22f5a524ca491c1d3d8623b8a77120a24ec5558d891ec13dde4898bc1136a26dc7bace4d14893dce6648f5380262d6c5b38b89028a3d4a7a1ca77120a3d0a7b8caed13c62b2430580131c5a2d9c62287271be53dbe4828939142e2e9c1808f6d87ea2a42677cccb19dd398e55389431c0132ae7318caa97e70b2424e8be69ecb3d9446b4e8395da3a0a67cc9df17222d9c67c8013133233227b2ca1316f53a8e4fb8a6495cf269452e4f1d82762b9c78e4f6b95da2b244f08e2718ba2d9c3e78e0b1a9d376e1488ddb12b53da64f084f715da3c64785813b0c16060c6c98b5f162a31b27b3cf670b2a0d145dc8bbd1dfe3da44888d43190e16541a28bb9177a13c47948c911ec624fc53d89071ed607fc23b8d891bb2228444784111d46337c61e892112d210f27b5c93f1226350c6438bc1136e26d42ca834517722ef42788f291c9a29144f989f113de27b47918a7b120e2f5c08f8f6b161a0d9c3228c511e662bbc09c86e71eca22847678cd118222c1407088ad1a5e2fcc67f4f6b927e358a7b4c4f1181a243463a8c369ecf3bfc6a18f2b190d3d9661d8f6517be23d647a83f09ecb30ec6c48bdf16321e8c5d84f639222321c2ca834517722ef42788f29192230345d58e51127e15646b14f618212256a7afc11f0dce33026b1ca7b120e358c66f88a11b121acc6c54f5d82123cda7adcd890211358e53d8907031e232c6b149099dd624227accca112113d5e164849d18413d563738cfe9857350c5ef8bb918562f5a604caab12b533e61d58cf918123d4e0108d509ea32fdc62689910042372a741cc6d001a233c5fb8c4d132200846de4f4f96f22e6261dc905001e29fc6c44ecf927e035c7674cfb987633ea79fc9910042299260ecbfd1e053d0e23b8a729e932ff47814f479aea382e4948e0a960718cc4838d5d0e8a337a7a5cf4b160631ec5d48bc1190e350c7a38bfd16f22e8c6f28b4d12222e047268c071e9232445108f43143630744f08f3f18ed30760d88c871a8623cc5c08bfd16f22e8c6f28b4d1c9a29141f18641134a329c53d8c07046a28845368b2b187e14cc60e8bd115ee178451e4c1d9c522b1c537800f164d3d363058e2d18893d2663d8ba91782321c6a188f3148a10cc7a48b989e9731ec5d48bc1190e350c77f49b995de312a7a3cc7b17522f046438d4317fa2de45cc8c7b17522f046438d4311e62e045fe8b79174637945a68e4d148a24446038b031e8e10cc7a48c911372278463b8f4b1e9a287479f49b99e8e2c0c63d8ba91782321c6a18bfd16f22e8c6f28b4d1222301c5c08e4d11e629142198f49192206c41f18641134a329c53d8755046a348c53688d700262cac5318b67137231ec5d48bc1190e350c4798b8117fa2de45d18de5169a39345228f4712222c0c60384331e9232441f181b10c822694691818316be004c5318a6d1656235c6538a7b120a24ec60e8f4f165629ec4828c7b17522f044f18aef191e2b7c7414f4f98ee3d2c7a788d715a62b545098b7b14323cfa7a7cc8f15be2b6c74149b99bd22b245798ef3191e2ccc56d8ac7142629bc7a18bd116f619f4007893914322c9c4dc8b3f16ea25045a18e650cc2324a7a6cbd11cd230b27a5cc0106753a0e5638a1314de2f4433e8e83001e26e42c58e64983b2ff454f8aa5173631dc28a8c1c9e9331ec5d48bc1190e350c4798ca714f624145228633127e39046ac8e8114e22c6435988cb1cca3574668811f161a1b6c6608c69157638be38c84511c5d3d1e63d8ba91782321c6a18efe9e7f06547348b3e96072c0c63d8ba91782321c6a18bfd16f22e62762ca77120a15646ac86b31ab92c0e63d8ba91782321c6a18b8111e62c0c5108bfd12222de45d18de5169a29647268ca7148a2f446018e891682399464889a509ee108c76283e31e7e37a44ef8cc903062d7c7a28f469d8b))) (q (q (ReplayFast.packedGroup 6 0x298c56b8b2b08663d7c53d8cb1120a398c50e86bf19561cb46024e639962309c73181e51aca362c6618c3308362c9c7648d6c9ee32fac23b8d5b1b523cda7a1cde91592277c0f08f43136226bc7a48e4d148a07844ef8ac9134a2ff45bc8ba314f60f8c4898cb1120a108c664860b11ae004c6e88d9716ae298c5b38be11e3a2e6c7b88c77153a0c6c47a8b9514de19f46ff8e6d08662bcc6124f4397d63c5463b8f430806348c0098b671b7224245e58af314da38a4779872705062b6c7168c9a9e8707844ef8ac9134a2de45d18de514f60f8c4898cb1120a3d0c0d88bcb15e638a45638d2302762b6c5378e2d173619f45328a9d063607946ff4f4388ee29ec4828a591cda2a9c7a18e951bb20a442998bc91ad524264718a591cda2a9c4844f1583c2277c56489a507c603cc78a898b1a461c9c5068a171b7a004a6ffcd611bfd23d647a8e6d03ca2bcc79f48f59bfe21ec20d8c271b16217c7314f7187c6277c0f089a50846332446b8ac913c6284c7b84f3396663212731cea31955374657c8a191ec92b7e0d88ad515be38a26edcaa514f6253c4828a83105a376c6e88dff1aca20c43598d691ab621f46d48e6291e329ec48284771ab636a479b4a9796722db2572c0f30a2a2b92543c5e519e124267a184eb0a420a444844abb80ca217c6b2498b934a278c0798f651a453c5e23b800f1e2e39925becf29136226bc7a48e4d148a2ff47a78b7d0c66262c49f8bfd1e46244c4828a7b16f235647408e411d9e2e8c5818b0d183a0d9c63b8aef157538be38c812f1e4f2f547934abb98d229bc7328a711576047c617823f1c5d351653b8d5896fb2ff479489af13622df46a2898a96fb29147268b4d16fa379261ec905187636245378477158e29c4682496392c633726a2cf291a8a24fc5fe8f23190e24147a58a7b1ac6248461e893f1ac60d9c63b8aef0c8a2c345fe8b79122632c4543811f163a24fc6b1836718ee2bbc3228b0d14f6253c219845317fa244c6588905162229cc38c82b91b8a2d7c54b8b9b19423dec6d488cb0c523b3c668895915762c144784a879bd2277454389dd15de2ce464c4c3d97d607fc23b8db31bb218642c9804b1d9e30f44b4843c9eef241423b893f1ab636a479b4a87823e10cc00688cf17ee298c6128f3e952f2bbc28a8b391bed23c64788b0f09bd29ce4828a8311ce30946178cc11d4629bc2c58cab001e313c7bd8a73155a2adc5438a969a8b24fc5fe8d63183a2de45d14c1d9bca156452c4f299e523cac6438d4311e62e046538c1d1c9931b649e8eea9d0727747414ae593c22b946368a5c9e533ca46a28595068a2ee45de8f769ee7108c7b94f7789e2244c5e08a4d181a31d2794c595068a2ee45de84f11a8a3ca47bb89851c9a3c8c5fe8f3311ea2ed45668d1099132bf452d4d119a2229345d18a2513e227b457989df159219046a18f23191213c46af875510f63d2c2ca8345177226945ae8f7918a224f45a98af313be2b2409d8c630c260bcc5c88b6717ee30c46c983ab0bfa1c647054b53970e2a747978b5317ae388c0098b6718c61c9c4cd8dbd1c5a2b6c5318c8e9c4716541a28ae71c462c8c4be8c1096a726944ef8f0b16a63cfa688c91317812b367998bb515e623d44ef8ac91a8a16541a28bb9177a13c47948f771e46357c43d8b0d042e14c44898c51178224f477589ed13e228945268ba3170e04ec631861305e62e445b38bf71862364c1d585fd0e32382a6fcc8b70fe635e2705c01316ae16b432089a51c1637e452f8d1515a22b345678d751a061f3c50b85b5199235e46888999140e1b241c18cee976b35142ca834517722ef42788f2317fa24146af810b176a3d2c6af8595068a2ee45de8d451e6623d45ce84f11e523ddc3208f2317fa32244d2842312262f044f689ef143e29344ca8c0d1efa2f146288c2b03ca3cc421186411ed23ac42c58b8b14c930ae49d8595068a244c5e08a4d174627c44f6887b1dd62e1c57489bb18552ed65eb8913178229346068bc512763a04547895a9ed3042c6384b9d9e463224278890510f62c3410b8531122631445e08a1f144a29346068bc51d922d0c53d8ea91aba32ac2998b3e91eb35147918bfd0b2a0d145dc89051abe23d42ca834517722ef42788d451e523ccc7918bfd1eee357c08f8913178227b44f88a4d174630345ce8bc515e63da46a28595068a2ee44728bbd09e23ca46488b0d1eb13da67208c2a91eb2f5c23b8a7b1ab130ae58e8d4317be23d46154f59927e358a5cec11f163a350c0858ca11c822e1c5ef8c2b15d216b456387a31ec70fc45d98d029e6735147998d5f1a8a3d8c7918bfd0b2a0d145dc8bbd09e23ca47bb8a4d181a2eac7288e8917ae2e745868f59134a13dc6068ba3021627847b48f0b178a060c6508b5f170e2b9459c8c98973b16541a28bb91a8a3c8c5fe8d5f1d122f5c21189a5177a13c47948f7709ee29dc6068a4d1746289450f89f113da350c43d8b9d17723a245eb8a77120a073c49d8aab1c8233b45958bb516b23be25cecbc5173a277c6288aa7127a2c5c5e48b8716863c747548ebf137633e459f8bdf067a3cc2799c91317812e765648423134a13dc4f189e11ee233244cc89971c4e0bcc5c88b670756382c6a78a170b6a31140a28cca9bbf0d446974f5d898a2bfc6854f59905a31427b1cf2317fa) (ReplayFast.packedGroup 6 0x287c59c89c11d4237744eb89e111e13dc671d8ba916fa30042818a23143e0a644e08ddc95ab38ec5d48c010a06288c50f89ef13da2ce44e08ad49d43288c50f8ea091e327bc4f6815715ba2dc46844cb39c76288c50f8c011d62147c5a185e1167d2b5669a8ddc9e2f288c50f85e1140f2cfc28f8b42931f349c4c78a5c993f327c5038cf09ef72ad40858a4d13662eac5e28e51155627ca55dce891ca127ce4a38e02940b25545024e6182c23982502ce3b16fa2ea42818a051bba30045118a1f1381281614c8b7d1752140c5d08a0500b227ca741c6410a622b9a4f9ca4713e227b45d88e7d0f1928165be8ba90a062e844f889ed140628145d8878d1b7e27cc4f689a50dc53d2e5a689b31d652ad671d8a23143e309c6004e4592ca2ad47224add95e216ec64c49ad95fa187473e8bf98c2233c26dbcdb717f226b45d84c91995232427b9cb4d13ae2e8c6f24ddb9c76288c4e08c0097a72fc45e885029ccb23cc5c08a451c9a2ff47814c1f9d1638f463d8c1f0cc2399260fcd9b17563aac75b8b231e3204e47494f1998d62c344fe898713ba16c44d28f1915cb2974572860b1b22315271dc33b0a0625546588e3b16fa307c4fb8ba0983f32c471d8b7d17a6307a6f6c9b31882393a476c8bf188332546204cb1922632c2475c8eb11ce228c4768dec921323cc5c08f66971b296c23f4a719596285c6e449d796f22ef4628497596b625d24ecc90714f63a0278ac3fb1891246656d8c8e9eab27bc4f68f54967b0a0c680496d92da25ec66d4eeb927a3bac5cd4da7833a1efc67448fb934a100c14c8d2698ff0e0441a8c7f11f633a24dec423134a3c2c4de8cc89e3326940798f1893b72a9c43d893d105a3afc5e48ea49ea7269407989e113c626cc7a98dc913b6369c00681831a4e271c59e836d088235527a9c0f3143200ec613871d06da0fec7a98b3c99f7222c6ba4f29928a3022641c949120a29ec1b38c829ea72dc46994c83960635625becb7d1446320c4898bc09e5f26942118d28953b2a747974f4d93be3d3478589971ea5293e77b800c99072df46418c871a862e045278c871a862ff47948f4e949f2ff44518911121e293c6144f29990e350c4798b8116fa3d247268a451e52239467d8c9117fa241448c8f15190e350c4798b811e923934522864107c6278438e8f0f13b2275c4c54f1598ee38dc6178a7b1e2a19040d883e3163a26942118d290026298c56b8a71187604245c64f1597d611dc6c48109171924666438d4311e62e045be8f491c9a291479488e519f632441f18bfd122624645108e3f14ee3c5463b893d16f22e8c6f289091cca376c7b98c2e9c6f19040d883e314422b244ef8af3134a31946918e290e4e235c56d8e2d1c6d3dce4ef84f7134a108c7b98f4d19921c9c56e88d7030638dc0108f089bb724f46ed4f15990e350c7a488e519f632444798b811c9a29145fe8f291e2a2df46438f291a863d244728cfb192203cc38e88f3170239345228bfd14423d2c2818e83185e2aac27b80f313c2278c53b83e3122632c44828a23134a108c55d8f0b15ca182c46b801303062e6c6cb8b5717c22d7c7bd8c4b06023c5c56a8e2d19653c565f58f15127623c278acf15185d33ee6438d43127e33ec5be8c871a863d245fe8f71185e3d0c79488f3170239345228de31c7e10cc510871d097e277474189b917d600341728f2b17ee346c4cb8a5699f733ec63b4f71990e350c49f8f711e863ca46438d4311e62e045be8f491c9a29145fe8f4b1bc638fc7bb8aef097e1c74219893f190e350c5fe8913196224144a78a7b1ac6191453982b914c637345af8df7145a28ac6a6865b132e31a468a8ecf17362a7c5aa4a73963a2bbc25f8cc114e629c472084529eef2fac53d8f769ee333ec63b4f43990e350c5fe8de31c7e23cc5c08f491c9a29143e58c2f190e350c5fe8de31c7e23cc5c08f491c9a291408f8beb14f63dda67dc3671ac530be5bc8de89e5711dc482885718d23b3c4508a7b1b11378e49f8c871a862c2c6b18c1d1bc62e8a69cc3a51a713d3621189df15923dcc66487271e993ca66438d431dfd2df65be8f291a863cac6434f299e5226bc4d88b7d194e39345fe8f0296fb3ca45be8d43190e26cc4898bc09c5f3d7c3db86e71c5d3bd608f89050c6639047678ef517be30443d1823f185e038467d4f239c822f7a5aac6291b52256a657cb0114b52df65fe8b7d1e9d2aee53d8905157601946e98dd919da34b458c8b2b16aa32ba5becf2917fa2de45be89b1135e3d247268a451e4624f449d8c771e2a37a2791cb7d134a3ca45fe8b791746379453d89b1135e3d247268a4507c63c8c64389191e963d0c5be8f2917fa2de45d18de514f626c44d78f491c9a29147918c871226241448c8f4b1ee22df47948bfd136226bc7a48e4d148a244c7a588f11cca03cc4f089a516f22e8c6f28f23122613dc2118f0b0c16235c0098d9717c22b945cd8a9716ae29ec1f18cb1120a32847bd8c8b1e2e2aec4f089051366140c7518d7b1432262c5658cb312d60c041fa8a90952f2a5c52c4f7198ee376c52c8f71036210cc55289a514f60f8c6588503163a13dc2118d290026060c5318ad71ebe2cac538800f0cfa398c0858235137630640f28a9b157a32cc50b854b199a11947994e638cfa003c27b89a508460f8c0d88d290026)) (q (ReplayFast.packedGroup 6 0x42c319850313de27b447f8c95136a26dc6538e4d1e962eac4518af716722abc5348ab5021632845e348ff995a12bc47f8e031bba2a9473785bb1a113ca67948eac9d433ac464a8ddb1d42251449d8c91178e3d2a7b1caf713e227b45638f631eb93ce649d8f38993f00c464f8af71b423dc46ed8c9111fa25144db88e7136a2dfc5228ba916fa2ad43198503149a2e8c5d28a3913e227b455d8a8f153e2a946ac8b191ef62b5457b8b7d156a18cc5d485031472350c5268ba3023e2a1c51289f113da373a543cbdb17be2ef44eb834509e22e1c2d68a87000e2ecc6608b0d1002337c3f28ddc950f246c5438e6a95ab32b45eb84f118a22f6c5c38bb1158e16b41f88bb31a0a2c344008cdf0bb23772748c9f113da2a0453f8d0b17b534b655a8ba90a062bfc57e8bdb174229fc0bf8d58993f368464f8ddb19222ad40858f28993f3dc46ed8c9111fa2ad451289f113da26cc7288bab181a13c45de8cad00622aec54c8a8f1ab22c647bd8bdb1b9f2bfc5d880dd1b9e33c464f85e514012e365c68cf09ee3376c64888fd156a12bc55d8a8f1d0136867a58bab181a13c46d08c411e962eac60684f1177a2ee41a28ab5021626cc7b889471a593dc67568947006223c47b88af712362abc08f8b8b1cd53dc65348a9f1c05368665684af156a1d540858947196738144af8c5e91e338ec5d48b7d1802140c5118a1f13821edc6ee4d2d95562ad4085895a9a1320046844aaf936e26d46b8847f1a8e28945578a01150f2bf45434aaf8d9214946304e459c7630045118a1f1c8a3ac45578d2d18822a3c6ed8b7d156a18cc5d4850313662aac4788bab181a13c45de8cb31d5a0a0c07c858b1bba2f6c6568da11c86251447f4cb3977a376c55a89b7136a23ac5bf8c91194e23f46ac8f7b17b6131423b8cac91e3376c5be8ab5147226dc4da89b31e9623c472888eb16fe324407c8ca711fa39047408cb29a5b38ec64a8a23143e30047228eb1149a2f145d78c0d09e226dc7a588eb136a2dfc6538bbd156a26cc6968e511ee226dc7a588eb136a2dfc6538e9115693dc65ed84c51d1232b2696c9b71e9623ac4da8b7f194e2ef455a80f91c822f6a6d0ce4115693dee7208ab4955f38ec5118a1f180239147588aaf1ef631046ed8da11c862aec7a58bab181a13c45de8ab5136639045ed84c501f232b47448eac9ef738ec64a8aaf1446287c5d48b7d180239147588b2b1bb62ad40538503149a26dc4da8bc5175e30347a584f111d62dfc6488bbd194e3dec6ee87e51a5a32b42628f709b432ad408589451c052aee55a810b192225147014d2d88ee3392557cc951bb62abc71d8a23143e2ea45be8c011c8a3ac42818d2d1bba10246ed84af195a13c46068bab1e962aec6484aaf975e3d2c55d8c909a5b38ec64a8c411446287c6008e451d62376c55a81cf136634b455d8c95156a042c5d7894512b534b66488f4b17562ebc60684f1177a2ee472184af195a13142c585bf17b63ab45df8a7f00ca34b2721cded136e26d44518f4394a6329a55dce3b136e3d2c47589b516fe329c5118a1f180239147588ab5149a26cc55d8ab50216331255dcbc5181a13c45de8e4117b6131407c8abb1959391664a8ddb1bda26dc4da8e45192a376c5be8ab5046a2ea428189b31e8630342788bbd1c862a3c5568aaf175e39447a58c9111fa3bf46ee8da117b61e8c7408cac9c8732547a18c0d09e2390c71d8ba916563d0c60684f116fa300455a82f50216140c0d28ad51bba258455a8905177a2a5455b8e8117b60cf4656496199d625847034e43975e38ec5d48b7d1802140c7bd8ad51bb939164518ca71c9a294c7a58baf128a3a8278bca23143e1fb44598ea49d432ab455a810b12b53bf647e8bbd156a1b9c0dc8cad1dfa2f6a4bac93f11fa2ad43198cde9ef72ef455a8f7b156a26cc7448e411ca206e45ed4f7b995a0cf47b8ce9117b53d0e6ed8ab5021629345d58bc51e962ab46628c9091e326dc7a588eb136a2dfc6538b2b156a073c5d48503136610242c58ddd1ca229dc555806519d9376e71d8c011446287c6ed8e3b17522df460085031446287c47889c11bb9376e758851f1686178459f48f191e2376c7a18f7105063dea478ce3b16fa2ea428188f11bba277c6ed89b71e862eac7a588eb136a2dfc6538a451ee2300455a8755174a288c50f896912ea250444e83d91d42198478b8969156a28e45118a1f060239147218eb1081218746594f1797423c5c758840915ea22dc656899118a22fdc0ab800d15b925d67a18c75149923c671d8c011446287c4e04ddb97522df42818ddb1c76288c50f8c010b523ac47a18bab1ee2102430e828311e1376e6ee8a1f1bb5378e0ab8c989e8738ec5d48b7d1802140c5118a1f134a3d0c4aa8ba1142e378c7588e3b175230042818a23143e26d459c89c11d42377473789e313c2055c4ba8b8515b9378e5118a1f0bc22cfc28f8b429c27038c7094f439c762ea45be8c010a06288c50f829913823772503c5e1140d25d64f789ed12ea263a478c9b71e9623ac4da8b7f194e2ad451c89b31ca239047448cb397b62f5a502caf31bdd368653f800f1b412b565118a1f0fda22cc7524da1956e1dd46d04f719ee22b545028cb317b62ad472088a295ab2df44db89b51ae218b456a4cb39c7632cc5d48b7d1802140c5268ba31446) (ReplayFast.packedGroup 6 0x35f46f38bab18023b0c0858e6f154a256a604cbc5175e379c6be8ba91cdd287e4a38a1f0216302250fcc0718262ea475a4a438bc23082769ca231da53a365258e8d1af92e4e71d8c01149627fc5cf8bd114ca2e4c5558a42973f2e7c4d94b939962304c5328aad1c662f046438d43035213c4606491b992a38ec52589ff15322bc448d8e3b15e22a6456c8c9d13fe2e4c71d8af1153227fc6008ec3021629945e88a3d143e178461f4a1f985a28f428f8b4297272f1451189b317a2299471e8c010216114c62785e11c7630046238b3e923735f46f38bab175e26cc6008bd11d86042c53249b39806042c62b8a3c94cb304c768803113e5288e0328c6a975320b46354ed1992a32745e28baf1da23ada6edcebd1d593bbe4698eee996338ec6588ddb13f22ea45118a6513663adc5d58c011826246c5c94a239c7626cc6ed8ba9180231ac5868c131c12288c50f89ef13da281c64a89b31bb63adc6708baf154a250c55a810b12b5281e75a89e105322ce45038d3316e23ac2670cba91bb626cc7048ce11c762ea46ed89b31d6e2eac6008c1312362e4a670ce3d053226cc6ed8e0913be2ea46358b0d182627bc4f68ce11d6a2ce476d8d3299c338ec64a8c411bb62ea45258c6b1366079471e8e0913be30045868eb718262ad45118a1f13de27b45e389a519c2276c756870d14ba319c26b8b391a65376e6ed8c9f09e230345d58f4b19222e947508c5112920d9c4db88eb136a2dfc6b18ca6949b252447e86331a8a232c66f4ea19d4227744db8c9f09e230345d58f4b11d626d45bf8a451bb632444d98a4d161a156472887cb1bf200343018bf7144a2812526ca4d136e327c2788c0d17563d2c47589b516fe329c6ed8c91164623f455a8633129a337a526cc9f09e230345d58f4b1bb632445d48b7d0a06293464f84f1181a2eac7a58ddb02723242526ca4d161a19146ee8df916be1ec459c8daa949b26dc64f84f1181a2eac7a588eb136a2dfc6538ddb192229344ba8c749bf33a844ee8b391d35289671d8ea1180228945118a1f1bf2281c7584ded90022b72721c54b14b5327e71d8c411bb6327c7218905136e37b44da88e718fa29146488ba9177a3a845648b7d18022ad42818a23143e26cc7208bdb1a5a3ac45448e3b1882288c50f8ba916fa30046968eb1177a2ad46ed8c9f1c8639045ed8c911772073c28189b313e20cf43d1850b1bba3ab45df806514ee3cd24f8cc411d4226dc6f689b51bb6327c72188e718fa29145de8ab51c822f6c4828c9113e227b44d98f1717522df45de8ab51bb6327c7218e4117b63a8428189f113da2c641808bb117421e340108a471cf93c5e6ac8a771d5a2bcc78b8ea1144a2fdc6268dcb00422b8a78bc78d047e2ec2544ccad08ee3a247408ead152a2a045448af30f963c5c60d8ba1148e3c047484f179c762ea4600850303723c5c6ee4ae3948e39f2696cc4117522ef455a8ddb193e390c7208bdb120a26dc6f689b511ce31f45228c911d422df42818a2513e227b44d98af51a5a2b8c6208af5120a2b2455a89f113da26d44d98e891d023ab45408a890f9603e47808d0a95c732b4262877b15c61dec262843915ea27c44f68ac71ec63d744cd8e1d0f192b8e7568a771ab22c641808bb117421e347a889d51bd538765fb8df09e031e341f88bf71766340c4cd85ad1e0238744e88ae29e3f2bd457e8f1e993f327c71d8ba916fa140c6ee8a1f144627046004c9f929a327c55a8633136e26d477e8dbb114623f409c8cde91e323f41608cde9dfb3bf465681c9167238ec6008a23143e27bc4f68a071d6210244788d349dfb327c55a86330582240466f4a079446287c5034c9f993e2eac75089b7136a2c3477e8b0d1c9a2ef455a89f113de27b47228cad1c822f6c19e823f17b233fa77ec8a31ae2180c1b38e6f13ba2ce474d4e4593b22ad276dcedb0839393647e8bbd156a1d54053863316461edc3918cad147622044a68cd112d211dc1ec858719b9327e64f8b7d1752140c72689b71e9623ac4da8b7f194e2ad472287b713b232b2722c9b71e9623ac4da8b7f194e26cc2ac8e51161a2ad472289b711d626d45bf8ca7148a3a845128efd1eaa135c793862c9c8b27646564c9f827225344db8f4b11d626d45bf8ca711fa2ad43198cde9c9b19146ee4ea1992a376c5be8a4d1d422f145d78c0d1e9613c4648894d1c9a327c64a8ea1175e3d2c4db88eb136a2dfc65389d91569327e6568b23136e3d2c47589b516fe329c47e8ab50c662ea42818cdf0c8a1edc6ee4b7196e22b72726cc95136e3a845d78f4b11d626d45bf8ca71bb6324447e8a4d178a30342788ab51c9a32545268ea1178a30342788bbd17720d144db8baf1e9623ac4da8b7f194e376c64888fd156a246c7358c9f1632208c6ac8a7f17b5327e64a8e3b1446287c6008c9f1d6229347508bc5181a13c45de8bb9068a246c7228baf1e9639ac2f289b711d626d45bf8ca7148a2ad44f889ed13260a245ab8bb11e5139366568e4d14f63562794ce4117b5327e71d8c011446287c28f8b430bc22cfa726cc95136e3a845d78f4b11d626d45bf8477194d3a8671d8c011446287c7508e451c9a2ce464f4e4d988239146ed8ab5021626dc4da89b3194e390c7268f29136a26dc6538e4d1e962eac60684f11752228c6b8862d1bb6390c4a28b7d156a))))) (q (q (q (ReplayFast.packedGroup 6 0x38144b4895f07b13b8677084af08463b7a770ceb51dc22c8c7534ee19dc230044f08c6b161a292c2298e251d86313c5d58de71afa108c76f8b39197e180c5ab8c971d0e29d474b87149dc30a6471e491b9a2e246c7688d17095e3b844898a650f6a251c14c8e9717a5246e2118ede9dc3301c08589f298b7345c5e68c9d18b62f144a18aa517a6345c64e8c5b178a302448980a31dbe12bc7708a1e98b72f3478382991d152ea65258de7175235f2789cedf180212bc7898ec297a738f4603810b12b5345e68b89131dc22f4c76880311a2e2f4c7688943154a380a770cee10f693c1e4898bc1190e350c0d484f118192f4e68b89ff18262f447348c2c9813304c4ff8bd11cd230b268bcc9d1a2e2f1473789e113fe3b446098bd1181231ac58689a518f23b5c52e8a3d1d16060c5af8adc9a2f251c64e8d17180e042c5e989e11cde3c1c63a4bd398b62f4a68bcbd318263ad44f08c5b981231ac58689e713fa27944fc89a51e16316c0098be11b72332c2078d2097a73b745e98969128e301c0858e050eaa345c330895f07b12f4e6098edf1d6a2f4c3308ea697a727846048c6b161a2ce45e9891b1932003463389a514b92f4e609894717a62b02753c947021638143aa896912be0f6268bca6b068a2ee45eb81a91a2d30265838c6b193a302458582a71d4e27846d38d1f18120a9c76e8cd7143e042c5208c009a3f347c60a83ff181a36a476e8cd711de31d266bcc9d19ae2f0a76eca6b068a2ee464e888117ae06a42788c0d00622f126d3cc6b0c2a3b5c75a4ea7967230241538a6b068a2ee46358b0d193a27fc7538bc5175e3b446f38c13180e2f4460680a709e206a46a18bd7190e369c76e8c13180e029c2b0832907022d1276eca3d15ee2f347378cbf0c06233c1728b5717763b7464b8bdf0702204c7208a7519c6270c59984311bc201046308cf10f063bb26d3ca6b068a2ee460482a7193a3a9c5e28ed11826303427881a917ae27fc5e88baf1672369c7538a6b068a2ee460482a7193a2f1460684f103522f5c4408bc314d60d1464e8bc51da2304c60684f10352350c6048b39175e3a2c79b8bdf0506321c5dc82a717ae301c0538c6b161a292c5a688131c82270c18f87051246339c5ee813f1bc20a8c25c8a671a0d369e51e83291d1627fc6098bd11b4e2b8400f8b469ddb2bec6ce4a75870229d25e6c1e518d5299e5e68a669e6f0a0c57b8c6b161a2b1c64b83f116ae2ecc3168d051a0e271475b4cd79da23024535834517720a9c64e8bc51826303427881a917ae301c3aa8941113a317a562caf7158a325a491c9251246335a753cb3918120a9c535834517723a9c6098f3717ae06a40188d1789e23034603810b193a31d4477c93b08ca381279bcc9d1e6e12bc6098c070216287c4778da718e92d166748ce50e0a11dc4e14da7934a304c60380a714d60d146358b0d13fe27a44f28c0d1cde13c465f81a9001a180c1728b5f1a86319c6df8b570f62349c6d38c13180e029c4ff8bd114d60d141c08a7517be2d1464b8d169b4f3a2c5b58d9d1d6e0fec42289d9189230444e18b2b1b4d23be5e38f379826301c085893b1e6d270e488890f038d2c3e5878e049d4f30241538edf1672251c7538bd31581347e4868d1e97a730045e98c011d862eac7128bc118d62c3465f800d119e319c53189690cc22bbc4878911095e31ac58689a51a4e3adc4e18845123a3a1431083d9105e019c61e8c8b1e7a23ba5e9ca411d692b066008ea71d862b025f8ccb117e22f4c73c8eed180531066588bd29c9f31047274e77942e39aa743ccb11d0d3ab66208eac947f32c42ca8a3f1cee37725a4ccb1169138967128e3a9aff23b46bf4d49996235225d7cc95175d289e6588a269aa732c46a94d55996235526ceccb11b3935ee6588d7a9a9732c46a54d73996235ca6edccb117e12f0e64a8bc2978f32545e34c01980238ea5e0ccb1178131ce6588c7294d732c45354ea7928e12bc0858e050eaa257c62f4e81920a3a0250fcaa51286380a560cc751939315e5568c56981338ec6208a4b181227845608a1f1da23a9c5d58c011b363b0c0858a651556376a753ce3b143e3b446048a4b13fe379c6be8aab14463a9c75c89b29d4f2f445328e3d1802042c7534ac19c7631ac5868a4b130e246c64c800d1b822b044f7810b16be1ec40068c67172636d44a3895b19622aac4898e8d155627b46358b0d0812341c4f589c911f527ae6208ead149527b676b8e8a9d1b2f046438d43035213c47464db5992a073c5af87b1119e2eec6da8cb7001a31ac5868c9d1496261c5e28baf1da2379c6be8c0d144613c474581a90812350c68389ed13d60fec51b8a31035a344c5688b091625344e6588c8718d62c342048d0714d60d145258b4d13d60fec0d68aff17ba37845ef89230e5629e468949ed996200346df860313fe27a44f28b6b1af52e4e64a810b1b7e292c4ff89e913ca2e4c5d78ed11bce304c6be8bd1144628f47458b6b0bc22d1a4f7c453180e38946098c011da23b0c5d58de71afa2aac5118a651c7a1ed44f78409189e147c52149ef9c76301c6008ec31756288c71e8c6b161a32645af87b1001a319c6838eb7180e288c71e89c911f5287e64a8c09149627fc6098c0717a2042c7238eb91d162e4c5d78ed29813325464e8a4b181238ec5258947143e) (q (ReplayFast.packedGroup 6 0x72465d8c1717763c645178a3518c237dc2048eca9a4f34cc624833705063adc71589df108a349c5b18d2e9d973b2c6284ed194963c0c6a18beb03523b446284f1993ce27a478c4dc5980e22044b48755113a0f625b5cc1f193a370c63a8de71cd225a44ff8bd1185a301c3aa8c7b18d62c344f389e91d6a27747238e9b1da2003476f8cbb0cc22dac63d8c6b161a39a475a89dd13fe2f447238e9b119e2eec0068dc517ee180c57689fd130e2ccc428890b147a31544908c07046a292c61f80d912fe33cc6308aff16560a0c7438da31af92dae1ec8c93166a18845a18e851e331e6459049219af6286479d4c1f93fe2f446168d411cd232746e18c751dae3ad44b48c070eaa31ec60f892118f62bb44ee8c9d1b8631d44b489ff17a230b460387551d6e3c6471588871d3a2ccc3bd8c93147a2d0c2f08c3e92433b7c440889d07b13b5e76b8e8a9b8739a44ff8bd1185a3c1c6068e6f09e206a46df8d411d1536fe6a18c7b13ba278c4ff8bd1159229ac1a28bb918d62c344f489e5130e391c74d800d0c062d7c60b8c671b7e370c3d88ed117ae24844d28d2716d63bdc6bd803b1a6627247744921980e08d44ff8bd114d60d146358e091c5630540dc8283123a24845ef8cb914793b4663d8c6b161a277474d8c171d6e3c646078e2a9cd327fc5e88e6918593b9663d88871dc93b9e63d89df18d62c347734ed99c6630345e08ed898f731ec6098ed118b63aac749894512d204e40188db10eaa0f6448f895f1c0936c648f8c7b18263b440188db118b63aac7498945192e3b7c6008e0918d62c3464e8ba308a638947618c4f17822eac6438b0f1d4e38ac6a18e3d1d6a2bdc2c581a90b7613c45328a9f170e1454567491f98b631ec6098eab1d2604e44b48ed100622514493891f0f6a0424645806700960f64488894f191a33441f78e189b6336c408587b51c4a147c5214db198f6304c76881a5155a316c7558e93128a380a63dcc9718b6382464e8ba313fe31ec6038bd1021636c44988c091d1627fc5e88d41185924c67558ed11dbe24c47608e93190e2eac4a28d431d4e38ac0d48eb509e2380c5568a9f170e14545778c6b161a28f475c858b159f32dc4678df69b5301946354c09967230244ff8bd1185a36c4603875518b638245358345193a36a46048db1180e0bd44ff8bd114d60d145678c0d09e206a46a18c871a422cac204833d088628f45ef8de1155a2adc0488cea9a4334846048c5b1d7536a65e28baf181a379c7538e2b09e234f473781a91d262bbc6d48d43127e25a409c8c9307b22d0c59a862107f6310c608800d115a320275dce0918d62c344ff87b71d763a3c1e984d71e2a354a690cacf18121b9c4ff8bd1185a36c4603810b18b6382469086e70f6e305460b8a1f1cde2bbc6214d21968625bc6908b46996f2ba465b4acf9b6232745678c749a431edc6358b0d13ce27f44f289f914320f4c68084d70c5a2f546e38d9f1a4233d260acc6b161a27fc20e8d071a020fec1e98d54981336c464b8a6b068a2ee464e8bd7035213c46068bc5159e31d26d8cc9714d60d145dc8db11812350c0d484f1181a32740188bc49b632f5c0d484f1181a36c2604cc7b18b6321c5e08c091b62303460a8e8b161e00c45d74c09981231ec6438bc118b6258c63d8c8717823c4c59989ff17a2301c53583450dce270c63c8a3d158a3c8a4b1ce8b161e00c45d74c0998b638ac0188bae982b27fc5e88e47181230526d8cc9d00622f1279ec1e518d53c4e6038633123e316c0188baf1bce34f4749813918a636a65e18c9c923f247c6354c9798d6316c48e8c971da23aac749894503fe24042578da9192e3b4462d8eab1d263c4c257894f122225140ff8901124e3cf43da8109191636c4025834319a2314c47c8e1919ba092c6464f3d993a3cf463a4da9938611dc6ad8d891b520ad44b18e049e27325c7688c5b1d563a4c4a281ff12022c747048f13122e24546008a8f1d8612bc7408633021638140e388f719a1325e64b8c13180e29d462d8e2b175e042c4c68b6f130e2f1c7708c5b1c562f1c319890103fe314c48d4ee194a635fc72d891a992f304c603810b0c66316c6358c9d17562f146f384af1a7a247c48d8e9303fe251466888f71c0938ae6358a4b1bce34f47158d7c94eb304c603863318b631ac64e8a75192e12bc5d78ee11785325e64b8e6f1dba27fc6098bd1185a301c3aa8c5b1c1231ac586866112d22ce46a083d9197e3a2c4c08b5f16861ec461f83fb1d32312253acc5b193a29d46f38d3d1d2624fc4a28bc294eb2ebc49d8bc69dbb2bbc4ff8c1317a230b46038755163a316c7048c6b161a24dc76e866112d22ce46a083d91d1626045a18c3f07f6310c2f08b5f147a1ec41418c48992f304c603810b18b63a9c5d784af143d3a9e6358de71a7a0d9c7494ee19bce34f448f8e9303fe314c4ec89c2923731ac48e8e811235297e1418c49138a3302607c41d15de31ac58689ff0f6e1b9c6078a5e9237243c48881c6959f304c603810b11dd32de65b8a63159d2c3e6358de71a7a2c3a567c709159d345e6358d7f161f19147494a5f9e2a3552567cacf1a093b8e4f389e519ea2c8c2288ee2959f2b3c5878a5e98b7316c4ff8c1317a230b468b82991a823a2a62dcc5b1a2e2c8c768891b155a2aac7708c0702161d544a384231dba) (ReplayFast.packedGroup 6 0x32c76c8baa9e0f36b41ec4c9d993a3c1c63a4a7d9d36312c53e4e2b9cd2304c7158ebd1755279e73489c71c7a304c7558c0113ce27a45b08d9113f22dbc4408edf0f6e3c2c7498e2b129a240409c8bab178e3b0c3198cd11d9e2c1462c8e8496df386c7348c131b2227e45b089c71c7a3aac6008c7b159231ac586898d13fe2dbc4c38f531b2239a46098b071c563af45d54f5394a6269414c8b7314aa0fec7a98e691826279c4f486610f023b7c74288451bbd3d4e7a9875519a625a44a58ba907b22f1c73489c71c7a304c59a86211e323a12669ceb513c6334c74d800d16be34bc6e44f0b9cd2271c71e8c1311023b7c3db8c7b18d62c344d28aa10b620eac5ad8f0a9ea70a6463d8ac913fe3b0c7a98bab161d386e4948e1a93f33aac63d8c6b13be277474983671d6936465b08d9112d239a44e38e3d18263aac6008c7b13ce27a44fc893713be27747498eb502723a9c5d58bc71d8618cc3aa8b21120231ec5798e69138e38f46098b1113fa27944c38b3311023b7c3db86e7110e3b8c5f783ab18aa2ecc3848c2496430f6459a862116423a124fccb611b2239a4609890f138e38f47558c0113f23a4c09c8cbd1d5636444fc8e9318f631ac58683671d6a334c74d800d119e2d7c60b8bf71b8e298c3d88c15181e297c0cb8911120231ec5798eab18d62c3464e898d130e1d5441784ff1c4a3b0c6d78bc118ea24746298c3d185132f66dc8b3311023b7c3db8cbc9b7339a46098eab1d2604e44a68969138e38f460089e713d20f6459a89811b722ce473489c71c7a304c6008c7b18d62c3474d88cf182e298c60a8c0f165606e41418edf1d0e204c67280a70e2a114c7128f3d184136e675a8ea714822f1c3198dbf16431c8c0768b2099a727fc220836d14a927e663d8af318d62c344fe898713f2269414c870d19a63c4462e801318ce31545318b671b72135c3848a0514be33044038c9a997b31ec5798cbc9e7b17846274ee79cd2271c71e8299134a304c6008ec30eaa0f6444082cd1dbe3b642048ee69543304c63d8b3311022a8476f4ed3982631ec59988811da62812587cba91d69271e60089c7161e2eac761875518f639a46098f3d1d6a2bb44ee89e318d63aac74982bb129a36a468b89691cae2f1c5248c1318f62b2459988811dbe221c74e8a0502461f3c5b38f469da7221c76f49c7938e3b4c4e38e6918262f3475a8f6b178e3ada769cbc71da5271e7348c13138e39a46098a4b18023b0c7348ead18263b7c3aa8941113a317a525cebd1495271e5d58eb71da62f3475a8f6b93c631ec3868af313be2b246358b0d134a3dac3e789c713153dae6358b0d13c631ec7b589df13fa261c57249c79dee271c7864ead98f61c345798c0113be108c74e877b19a9292644e83d8982b107463d8af318d62c344ff8c49182a0fec4e2831d0f9e35545248d0494bf31ec6358b0d13fa27e45028a5f1935292e6358a4b00ca3ab2769ced31495366e1418d06983f221c5024e6993fe2f4463d8ac918d62c347348c1f1756366c7378c791dae278c4ee8e471d3628f4006860305ca2d7c3d88e0918f631ac5868e69183e2eac73789dd178e366c76b89ff17a2391c74d8b5f0f62303427881a91a86305c63c8a3d128229ac1a28bb90f9e286401d8d331a0235543cc840918222f5c3c08dc49c133bdc4d28337024638246cf8d3307f6295260fce6913fe2f4463d8ac918d62c3464e8c1f02461f3c7458a231bce34f460f8e8b05323a4c39187b71a821f3c0918b231cd2292c7818c070c6627fc5e88c7b159229ac1a28bb918d62c346df8c79147a34346e28bd7035231444f189dd149d288e63a8e6f13c627747238a4f949e3a6a6dfc9011d9e3a12745cc1f0f9e048c7348c7b159231ac5868ed71d6a278c4ee8ef7001a2ce474d4d41983e379c69e89ff17a230b464e898d16de261c4a6894114a631d414c8f071a823a2a60fcde71a7a39a45258c7b159231ac5868c9d131a27fc5b78987183e24dc4a6894114a631d44d28f07181a39bc2788aed035236fc7458a231afa1c3452e860b030637447968d9c983f379c69e8e6913fe2f446168a4b1e0631ec5648a6b068a2ee46358b0d131a2dbc4c38c1f16d631e451e8d0d167a2d1c4b78b431b8604e43c0866114a63b444ef89a51822349c3cc877b17ae06a462889e315ba00345af8d2f1ded370e4ff8bd1185a307c64e8dc318ea2dac63c8a3d1a1a2cf45a3896f168639a45258f03180e31ec5648a6b068a2ee46358b0d1b8a3b445b18b3310162cbc4ff8bd11a1a30b45258f0318d62c346938b4312de2d1c50c8afb07a62f3c62387b1145e3822597cc1112fe2cbc63d8af514d60d145dc8c6b161a279c4f284d7083a07245ea8c1717763b2c67a8c6117ae28cc0d48df718a12cbe597833700763adc1fd8c49050610247658e2b17ae00344ef81a91dee31444e68cb113ba2bb456489e31aea37243018f04965f379c11a869314d60d146358b0d14962d346998d01165e0fec59582830c3a2f746be8bdf124a29e46678687164d2d8e4b48755113a0f62697c7b1007634ca765cc7b15ea29ac1a28bb918d62c3414184091c562f5c4ef81a91896314259ecc6b161a286457d83d3179e311c3d88b3d1c5528be0768d329a4f31ec6358b0d13ce27a43cc8d2718f62bd45358345177231ac58684d7083a))) (q (ReplayFast.packedGroup 6 0x336e23f89e5190e300c7218e7e957b321c6018bd1081211646ee49e5990e300c4f24b7d980630143968b1113960d145dc8c87167228145be89ab1bd2275c4f28cbe96fb2c4459c8a0515ee2bec60289690e5a272c1a28bb916fa2bdc57d858b19e211fc6578c03190e39fa5becb7d12d2300c60289cb068a2ee46438bd116f22ff46a18bd70cc2324c4178abd050611646ee4b7d974637a46f28b4d138e2df463b8bd70cc2324c03384ff1baa23c46488ef317ee184466d8cf0997f272c1a28bb9177a13c46068bc5167637a45bc8bfd1bca2d344f388a312d22f5c3308c9300ce13fc6ea88f11922278465f88cf14c632744e5834517722f5c3308cda993b2b5c64e4cdb9656336a478cdaf120a23c448e8db296fb277459d8cbf001a180c5fb899116952cee25f8b3a99b7272c1a28bb919ca2f5a55eca0515ee2bec4e58345190e300c5e88cf108fe28644c382ad0aaa2e345ef8da5157a336a502caf715f6300c4e5834517722ef42788c0d190e2c645028b7d1cd22c6457b8afb13960d145dc8c03190e2f441808477174228547078b8d135617946f48bd71ce128164518eab13ce350c4d58a0516322bdc57d89cb068a321c6018bd102c2204c6d28bdf142a23ea502cbd70b16221c678861117ee28144ea8b8d1cfd23ee07c8b8c9dff39a477f4e659cd239927a6ce691e993dce7348f7293af39a44eb4f499cd23d227a8ce691ea12a867348efe9cf739a473d4e739cd239ca611cc2316f937766ee8b7c977b39a45de4d519cd23542622ce69188935e67348d789b9739a46e54a019cd228026a3ce691a8d36965d08b7c957f39a455f4cad9cd232b26b8ce691ae12ff67348bfc98ef39a463b4e0f93960d142c580f917f52c466028c0108a6147c6278b1100ce322c7014b1196fa39a450c8afb1622300c602834112d2272c1a28bb9190e2f44600845307b22c8c28d813911961dbc3c08661167229046ee83d3130e383c301862d1b4a2a84141880111f536966d28ba91a0210245eb8c7715e2378a6d2ce6913960d145dc8bbd09e230345d58de71b4a32444518d7d14ee3d6c5234aa19cd2272c1a28bb918ee2a844e48bd69da72e8c6b48e52930f286470b49e58bca39fa4f4cdad008d32be50c854b195d3c1e0f58d9e9b7f10cc7af498d9ad2394a523caab1276380a5c2cacb1709390e50b8afd1c8526ae6438c03116e39fa5c2c603170a35de4d389ab1aed34ee50b8a471a753b7e73489cb068a2ee45de84f1181a2eac6f38e511afa35a2772cba31ca536967348da513960d145dc8bbd09e230345d58e849c57008473f4e9389663bea529c9b114a6291275ace6911e62e047a48f749b4b39a44d889af1b493d964d28f65131d272e64389ca9bf729ec0f28ea89397300c7128c409c930034633898e9c3337945a68a591d8a3242646c7b50212386464649c99cd22ee405186e70a6227244eb8c771746350c7298c111e8a03b468349c98a621b9c15380a313c22db465f89c9133e180c4678d7314c626a46604f679bce35f452c8f671c9127264f08f451a0e27244e58dfb1a493d1626b862d18ce2b9a5d4c1571dce2e8c4bb891317522ee45f68344975339a44eb4ae79cd239ec27b83e31a52274c5734e0d9672286c50e85250bca39fc6168b4308b238345924ee78806394a706ce6915f6287450c83d31b963832592cb2516f92986530895516913a167598c9091f72bec680841d0c5a305c70b89d515b92a86734896913ae37a44a383d902723dcc6484b73935e2eb65d68eb29d5739a45fe8f03121139fe73f8b7c92f325e46138c0093cf2f1464e8de5136226bc5a68f749ad326c44d78f749c2338446b44c6b9bca31ee5a68c909c7b042c5208c00938f394c7b3c9b1135e3d9a643cc01143a28846134e7f97a239fa602ca1b180a30025e0c97112e63a92719ca3d1c6631024fdcb7d13f627d45d08b4914c22f4256fc54b1bd538a60d886411c5134e64b88d389c5b2b2c7164c939282324a4e7c641139e2b7a54ec93d15393bce57989df1de53bee6528efa9c2b24a470a4bd197a2140a4c5c9e1131531964ef8c6494db0f8c5364f0f93c23c3a74ac9051d292db610b8b6c9bc727846f148f1929a23c2526c4fb14993b3e4808ece9c972aac4ad4e9b93ba3a6a78dc9dd1e35351647e8d449c4f27747134ca99952392a75bc6451ab93ace7598b4c94a3376c735850313ee294264ec90d181a2f1461b4b7d9cd22df2609c8cf177633c2766c3a51d9939a67348c13193a3adc4898bab1782321c6a181a909e2303264ece69182632744a08969138e38f46008c7b159231ac58689e70c160b943768eab13be269414c8b73154223ec52e88450e1a3a143c086211dce0f645d587551752309c7a28eb49d57279c3768e69182632744b489c71c7a3aac749894d027238ac7728edf110226343918e851b7e18847838628931b39a4609890f12223aac74989c71c7a279c09c89010b0a300463d898d13d227944c38ed313a627544ee86e31d6a12547538e8717562f1c761863318a639046144ed398f638ac5798e6918263aac74989e705ca271c71e8c0118d62c34769875506ce29f475a4ed39cd238ac4f382f31da60d2c17289c71c7a31ac58689ff1b72197c59c8ed90506312468083fb07a635ea76cce691826300463d8c6b161a2ce474d8eb51d4e) (q (ReplayFast.packedGroup 6 0x2f5c4f2840913d2300c6e981091282254c6438dad13ca321c6018031123a39fc57e8bb71c8611fa6d6cdad18062794643847f1c8639fa6d6ce7f15fa33c454c8c8512393aae5fe8c7715e23aac4678dad0062291c79c88f11c7e2e6c14187df196e3bfa6d6caf11b5a25e2755cbfd16f22e8c75589051e92310c6f18c37192204e45c14e5f862a37725a8cdd3105e25044b48661110222741ec4e8397fa3ad463b8f491c7e32444f08de316a23a0a5becafd1cfd25e65fe8eb5185e27744c88bf7001a310c77f4d059dca34126c1c13b1be12b1e63b89cb068a2ee44408ac6976f27a44e5834517722ccc4408bb719e12c464a08953153224740188b109ba7321c6018bd11ba637744a989cb068a2ee460084531672360c4bc851f189e2bec5be8b330062220448e8e5f18ee2f5c2048c9d19e12df62298c031802360c28f8c4f130225e459c8c8717a2374c6ee894112d22df458e866107b2019c27f8c8b1baa3b4c4ea8cb51eae356a5becd8312f225045be84531806300428f8c4f1672321c5e88dd31bba254c4e5834517722a7c6828ee5158e31da72fc953123a2bec4e5834517723b9467884091cbe2f5c61d8eaa9ab725e46ad8a05197d32d63308b1d12822df454c8afb12a6272c1a28bb9177a13c46068bab135632d46788e950c3a3aac7b38d4316d22f7a4eacb1d12f225045be8a9912a627545858d571ce6356a769cb1d12822df454c895313960d145dc8ed313ae3dcc4518daf1eae32446f48e9513563bcc5ff8cb4958f336c5eb4d059b5a25e44a08b7d15322bec4a989cb068a2ee465a8cf108122f5c6ad8e951d553b964e583451772001c23f8c171e762b743728eff193a2f5a54fca991672272c1a28bb91806321c54f8aab1dca2f5c5fe8eab1d6a31dc5cd8e3f11e216b41418e7f142a341409783d31b3d34164828a8f1532272c1a28d05158e2fec6c44ee595f62ce44e5834517722ef4706840919e2001c5d989d51da631445cd8e3f0b5a047c66089cb068a2ee4478879f13ae3b924eac007182e11fc4788c991e77275479d4d839b0638946018d8d190e2f446e98ddd12a625546d28d850062254c6438c0317a2374c6ee8c011c4a36346c189551b4a361422985e1189e2bf459c89cb068a2ee450b8f6517ae10244f2854b171a31bc5fc4f65990e300c5e889551b4a285c565889d1ba637744a0896912a63ad463b8f4913c623bc645806707b22c8c09c8c9113c2055c7b24bf995e23b4a6c2c453180217846278b39123a36b46c28b1915fa272c1a28bb9142e2fe45c6800f081236026c2c453180217846278dad167236146c389cb068a2ee45de84f1181a2eac5fc8d3914fe29e44518eab1ece279c5eb8283110e3b7a6c0cbd71d553b7e3db8b8a957b36b44e5834517722ef42788c0d120a228c75589e7157a2f5a5fcce5f17f136b64e58345177236b272fc4090c3a397a5fccafd1dbe2fe26c1c453180630047128d8d0bc2313c4bf8b39190e2f446e98ddd1b0636046c3894112d2254c48886611102317c0b0896c98bf369444e8c5f00ce322c6ea8db31282227462f8067191622043308dd312d23b342328b4a9d9b375454c8453180630046278c8717a237746c18d811b0e272c1a28bb9177a13c460689551b4a2bf450b89071d9a244421e8b1f09da33726d9cc85123a241c50b8db3087a2c7c2768cdc9b672bf44e5834517722ef42788c0d1d9b2c6423b88a31d9a279c4d58b8c9ba7389422c83151b192d2e44089411c0936b64f289ab17ae37a45fe8b78990b11946424edf942e2b8c6f58bdf0a962faa515c9e11931343e6788a2b1a1d254e5208c009d9b3aac6a189cb068a2ee45de84f1181a2eac59582830c3a3d9c5ef8a791d9938f671e8aa50062254a55ecaf513d2102466d8cf093d3300412981eb184d32d61418c87180633c457e8e7e98d72f146354ed393960d145dc89d71ee63b4a478c9cb068a2ee45de84f1181a2eac4784b7d980a30042298b110a3e313a478c8010dca39426d7c6611b5e24046298ca908ee23c2588cb39162230144b4872d123a2df457d89cb068a2ee45de84f1181a2eac6f38d3d122232d45888c050e5a279457d8c03180a321c5e889e915ea3274678840908b237724f4c9e515f630144e58345177237a44eb8af113d2285455e854b171927a66018c871cfd32d66ad89ab1ce633c46798b2b0d7a3a54755890f1a862f5c77d8cb50cc210c464989e919d13a5657d89ab1ce633c45958c051d2a3b7c602896913960d145dc8bd70cc211dc64980671baa339276fcc7713ba26445fb800d1d3637f44df8efe9d2b25a44e5834517723ad45eb866108ee324c0338dd519c939ce4d58c0513960d145dc8e731d2a3b7c75a847717ad3b7e4b48c0513960d145dc89051d2a3ad45eb8edf0cc229dc6d64e73800e305c3088dc117ee11fc4b48c0313960d145dc8bbd09e230345d58c8717a2228c7558f671ce62d2c5eb8ba30cc2275c64989dd1d36019c6f78b0d1ba637545618c7f1bc6377274ac61117ee11fc4d58afb13960d145dc899113aa27744ef8e1718ee275c7b98c91165a2f5c5d18c1d1d29356e4b489cb068a2ee45de84f1181a279c5e28de9114637945bc890514b22ff453b8bd70cc211dc6d6cc931b5a356a48ec9cb068a2ee45788af513ae37a264ec9e51806321c23f8e431cfd) (ReplayFast.packedGroup 6 0x2e6c574890514f63adc5c08df71ab22c446118603163231c44778a3d142e2ccc6444b4f939624141808a7b1ab1282656e8af31cca28245a788f318ed28264e58a09159239944a78eff1cb224fc4828a83160a359c49c8f0d11e63992786cc7713c6277428a8ef71e1923ce64189ca94132ff472c8b9b1412272c732890517fa253c5418e59127e2e6c56e88f3160a359c12589391eea1f2c5648eff0866278c4ee8ef70e32323c5408d58941331dc1b38c6c960b272c72f8e651eea2b743e58ac91dfe10cc72c893f120a24a453d8d591906232c63b8cd113c627745828b391932003430182e517ee29c45098def1412311256ec9cb1cb239945fe8b411c7d23ce72c8b4f18ee0d9c6364b4f9cbe272c6278e651eea274c4828e59127e2a0c4a78a7b1ab2232c1258cd11ace0fbc1ec8b3316722d3a571cb3315c5297632082991592277c5798a5d18ba182c46b87271aea285c6224e5997fa3d3a513c183144e27dc5924ab193962ac44a58e5892332b4c48c4e13957a384c5e84f0f8c823c3a732c8a31cc92e064008aef1bee272c72f8b7d120e20045c088f3001a233c1728abf14c6228c56e8a7b17fa3a047818c91128a35647208b19119633445828aa11e9e10cc6df8ecf19422fac5cd85151e4a346c0768be9092a06e46db4df796fa2ff45508f4f19422e6c28a8b391bed2b765be880115de2ff432089a513c229740c18b5f1bc62b7462584411d6231c47a74c0b947a302c51e89771a063ac2605cc0b143a2f425c4cb89133a332a706c9f71c193ade4e588fd10be29ec75b4bc192aa2f02681ca2117a126a64ec89ca93572bf42f28f089c2730046164e39989e38e2600cc01168531ae4a6894718d525964e589650c0e384a56fcafb03d633c249ac8a31b3230345e249e985ea272a627c7551395291e1de89ca9a0b029c4e54c0390f6272a643c5a113952df608589ca9483073c4e54e5f8c66272e4e58e5f068a2ee45208b7d190e300c73f8d0508a6291c627840913d224d44d58ade96fb2f5c5fe8f4e93d3114c5238c4f1a0a27a449a89ab15ea321c601861116fa33c256fca1715fa2b7a682cc8718062f446828ddc934f269c4d48d02926b300c6438bd1126a238c61c8031128e249c4b48e5f1222114c4828b3f180a2604018894713e630144c089051c7a00c44a3892708a6291c6278a4112d2397c4888a8d151e2a7c708882f1bb127ce4f98c8b1526019c7634b3f967e2acc6468e1f1c2213fc7018e05151e257c6ec48e39146272c1a28bb91b322ef42788c0d1cbe31d249acd051bb937666ec88cb1d8d38f64a38e3c9873272c1a28bb9177a13c46068e5f1871387e4828a8312d2397c4888e1f1269291e2298a469483114c5208c4f148f147c2f08a469483272c1a28bb9177a13c46068e5f18ea29045788b371a0a1984440896913960d145dc8bbd09e230345d58de71a7a397c487891111c63bec541890508ee39244a68dd49c9337945a68d991482321c6018bd11a0a377459c8c9118f626944f082991c92378a6eacdd5129e38426eacdd51bae37646728cdd14fe29dc36b8d1c948329044e583451772397c4eb8b989a0b114c22c8315148f301459f49bf9d3626fc6fe4e839bca366463d8b4d131e3242549ce5f0932232c4828a83122204245498c8c99b72bc42838c989c1b25545304943954a250c4ad49539e9e25cc617498d9bca2d344c68b3b198210cc7294a2b95de28aa4d0c1391d09267e4cf89a11a45324e0038bb30c221e7c4b8843319812af650e8a2116862cfa588cddd184627dc5e84ea5930a260c6a44d3387f634ca783ca3f1c663c1c5284c0194362d1a74fce5f0eaa3a7a6b6c87b156225a44a58bc91ace065470f8d6c9d633ac46004a419482300266accd51801302e6058c00967f2cfc6004e319c623002627cc4f180134ae0328d2a969f26445a78e9a94bb0a6452e4f7591e62e047a48f74948b2e441d58cfc98fb31f45224e799bfa26fc64c4d999bca2d344c64a09941628246cc4a2b842e28aa5b6c42316d9353e48081ff18a53186252825318c1389e56489e113c6389c62e861316ce1f3c70a8d4e97db376c5f68e790a3e2d0a4bfce5f105a25fc6ae4aeb95d6036467949739cbe042c49d8e4a92e326c44d78abe9347268c4cf8d749c67255453089f71c6630025a4c983130a3522757c95514c1385e58083d31c2d271e4aa8a6091c7238c6f28b4d138d3d0e45189b1135e3d0a659c947095e1d540858cb298f737947738c7a9783298460089f7178231045288eaf185929865308b49180239fc4b88973143a28847524dd38bca29846008e7f143a28844aa8bc1169131b672f887b18d92b1e02c8d3a9cbf30042298e5f180a2b1c6018e5f180a374c417896913960d145dc8c8717a22bec5888abd1926146c3308b391bba254c5eb8e0d0812336c6784953990e300c5e88e5f180a25a46e9882f157a324c28d8ddd1672198409c8b23162204244a98c771d06291c6824ac78a3e313a55ece5f16222bec6018c051ba622844a08953190e2f44599803111022ce422c830f1bba2af45638bb717fa3ad463b8f49185e27744c88bf7001a378c74d8c91161a337a563c9e91102397c4a98ee5158d397e6018c8717a230042298b3f0bc2313c72f8c01184e374c45081091282254c4f48b511d56272c1a28bb916a2)))) (q (q (ReplayFast.packedGroup 6 0x2f445918cdf161a0d9c60e8cc118a22d3c15c8c2f1622308c4d58b9e97a336644518de5169a32447598bbd1d6e377459289f717a233145c58aad1479328e6cc8ec5114533166628de91946275a759cbbd1bca3acc6288c2f11ee36644518e5314f62ef47598c51185e3a0473289e9120637945a6811f0f3e1b9c6df8719025e319c5ea8d6f16ae2b9c5ca8c91129239046ac8ef917be2c64556834519fa374c71948f794b225cc7a74eb39ca627a46cc88a31bca2d3475989e91bca2d346cc88a311ee36644ec88a291ef399447b84091b32228c53d8903130a260c48983e309ee26942018f2f18e63d1430588d70026365c5ab8a63172a2b5c7368d5d13762cb45ef8d01068a34344bd48f798ee3242759cca3192231ec55f89d91cc92afe4d28d9907c626144c18de5122613dc7978c730c16235c0098d9716ae298c5ca8dbf14b239b44dd8ebf17be0d145f68e329947366464188a293d3366445187b7135239924a2cde514b236644518a7b12062a9c736893d12fe2f247094949929225144f44a8b9c661784528497b9c1a310274fc7811d3d27a64eb8de89553366445184331c312ab65568aa917f92a8e551839f005a27a44bd8a8b1946384a73bc9a71ae5291e4ec8a4698fb3a144d889af18f9291e4898ddb148e336c5e38de71a7a39dc3308969114622040068c1712e22afc742894d1202397c7598cd11302303447b88f91c2613c47028cdd1cc217845de8bc31632204c5308e3317b622dc69d4e779cee244c55c866119b6253471c8ef119662c3474d8bc29cef3d0c7424bc79c722f1a778c90119bd291e4898a471de22bc471985e117d93bc6778800d11462ae44f08c9901e639dc0268ca51a913bc64518abf12e239da6e4c3151c2539de73b8ab91b922bc47788dc915e22ae473b89e11102278c7308a61170a38e464c8de314562f1c5868a3f14823942778ca5115f63bc46ed84591c253bc651f83d31de2378a6e4ce330bc22fb255cce0d1882391c75c8a3f1c6622cc5f64a479c1a291c6208ab91d7237247194ab9948e2ae46cf8a471cee383462089e113c62bbc6278ed5148e39dc4f089e31b92271c5158acb001a269477b4ed59c663ae45158b8515b1367e7448d9f01e6394471c8bc69b3f2bc452389a51cee27844f18c99001a180c6338d9f15e2278464c800d1102291c4d28e7713c639845308acb1ded367e5288d9f09fa263c76a8b85152a25945304ab99c6617845f64e61957239825c2cafd1709313e10b8e0d148e31044c18985189e37245158603139e35ca627c9851306085c7198eb91456180c4e78d7299b736644d488a29b9338346208e47147e22cc5f6492993c224a457889e3189600344d28dc89a1f156409c8cde9d0737945a68c91134a3a0a725c9471c9535565fb86111722383456f8d551a1e2bf456c4c138a0e304c66d4eaf80423aba629c8a314f624fc5814ca994c23c7c7194abf914601346528abe9d672eac63a8eb31d0a32a4480813918a5250e0ca872d1c252df65be89429d8f313c7634d6d9ada272a72fce5f1a9d32ce65989ca9a5734ac4e54e199c32272a477cb7d11dd37ee6fd89ca9ddf3bbc4e54c5796fa315a4ecc9d91395398673089ca9907320c4e54a419482341463f4a4d949a272a54ecc0315392c0e58189ca9d033a044e54b419682272a6a2cd4513953b1676289ca9a87350c77a89ca9cb72df472d4ef99df2272a76aced513953a2674489ca9d533aa44e549bb9376272a725cb7d1c953afe75f89ca9ab335644e54e419c82272a6aecd5d13952f7e5ef8d429793300c5e44c7196fa31c2651cc87194530466088d429ccb2f5c7324e5d948239726b3cd671395314e72f8c5292b72df44ad4cc596fa3312523ca4712a138165be8e049a33397c68c4e0196fa3802676ca4119d927a64f48cea99d334146744ce79a0a339a66fce5f19bd33766828cdc94b7313c1ec4cd99cbe3362668ce5f19a1285650a8ad992aa298267dce1519f52e260108b8913220a2456c8a5a971310e45c44981989e26041ec4f038bca390a5fecc51185d31de64189ca9a87350c732ce6518ee2ff47818e3f19223dd477f84bf15b939967328bfd1e0638fc4798c909c7f3dd471f8bfd1eea39642018efe9c7f31dc0798efe9cb33dd472c8aa71c7e06c477f4e599806272c72c893d1e0624244828f75161a2f2453d8dfb1aba37742998e129eeb3dd47a48bfd141232444d289970c823c3c63b898b1e1e31dc72c8aa51275262e6178ac913be262c30588d70026386c5318b6718c6266c48c8a131c5a29744c4493b96fa24ec0188c84931339fc4c48b2493173dd47a48a091922265c32089a51a460f8c77f4f0f9eea3d245048c91132e3bfc4e7c9e10c8226941f189cf1e1e348c4c5871d0c1637445068a54932f3d245048c9117fa3dd471f899717fa38fc4a98c031cb239947ba8f49141232445fe8e3f1dfe0f8c53b89a5120a2b244ef81e11a46235c6e88b2912fe2d1a594cb2914262de45698ba318ca39b409d8eea9653272c4d289df07c607846918c6709ae2b246e8860b1c7e29545e88b79174639b46fd8b291bba2cb459c82991a65265e63b89e312a6389e4f089a5159207845768e270e4e265c691860b11ae38b45098c449413272c5be8e6517fa39645048c2f169e32845be8b8f1cc9328663b8add1942) (q (ReplayFast.packedGroup 6 0x4c7168d9716ae2f847258b951649392e7208bde9953274c6cc8de5195229647258b3b139e394a725cde5169a32444a68d99114623f4725813919bd32a67258de5169a36644518ca91a5628fc7738a769953324447e8d45129a232c66f4e4b9226376c7068c4113a636644518a831bca2d3448289691c9629645778ca91922253409c8a3b16320c046688a611a4a285c605894f18ba0a0c75c8afd1ace2e345998ec711ce17145fa4a3b9b32228c4828a3a995337947258a591b32274c58689cf1ca5392e5868de5169a15646488a779b32228c53b89051ab2366445183011c96298458c89d313c2336c4898ddb1c1a31044d28a171a4a32a46058af11d722bf464c800d0c06319c6f5898f126a13f44c3493595e229445e08dd3195a13c4606893513ce2f144b3893718d6312c4d2800d18ce263c14c8315147d259e5418e0d14a2259c5e08e6b1596280c4828bf1120a37945a68d0f125232426e4c4591b91274e4e98de51e2229646cc88a319463a246568f4f1b32228c65189051bca3c4452c8913150623947368aa71ad93d3e6288f4e994737947888a5913a6244c6518bb9068a376c4a28af7195a31444b98d291632328c5dc83451226376c70b8c0b1bca3c4452c8b4d1b322b646298f1f1b3125ce4b98c2e9e3f277c50b8f1e9c2f328c5dc8345122617845f64c53992215646294d299e2236644518de514b229dc4828d5895ef3c446cc88a31bca3a2452c4f1199462ee41a289131bb63c4451f8e1988b23862788c9d319b632b46f28b4d1e2232446518bb9068a244c6ed894d15ee25a409c88e71302384c0ca8c511e9d28ee53d8d5895ef328c5dc83451226376c6f28b4d1e22324459c89d319b632b46cc88a3120a260c4a6813900622b6457b87cb19be30bc1b38c509e232ce46518bb9068a244c6ed895514c23b9c6cc864113062bdc14c8f110f0228ec1308d2911ae319c26b8ddb142e385c5288bc10bc21e646cd8c0a9e23274c66d8cad1e22324c4a5894717f9324e4b489d319b632b46518bb9068a244c6ed8ec71302257c709819518a238146174af7966616a46058af715fa0a0c678800708fe324c5d98e7693a7328c5dc834513a62b6270cc3151c25274e65189d31c322ee41a28ee7147e366458688a314f63aa270cc9d319462ee41a28de5169a36644518c91121a30dc70c879f18b9274e4898ca317720d146ed8de5169a366472989d318ce34fc6488c5d18f60ae44d58eb29a4b17845f64eb3981617845f64d3f89ee0f8c79749d39ca6328c5dc83451bca2d346cc871913a6244c6518bb9068a376c69f8eb31815274e46b8c7b18ba324427b83e3084634a263dce531b3236fc63d84f707c6028c694cd2913a6349263dcd991c32228a69fc5e51c85317651f8eb711453ace4898ddb0bc2147c7094ca39226328c6ed83451d6637945a68d99114626144c18c5d14b23a2473284391a7e37743db8e531d8a324463d89df134a0f8c4de8c730c16235c0098d9716ae3d345b38b9515a626445ef8b3300423bbc6d24d3f9d6634fc7294c5d99463acc62e8de5169a3acc7888c911b32244c6518ddb068a228c5cc8c8313ad31766ee8d3f1ca5328e7598de5169a36644518ca318ba36644518f5f1b32228c5de8de5169a2d047598d990872328c3db8bbd160e3b9c4ef89a51d06182c46b801318ce365c5ab8b6717c23c745ca8f4d15a63a944c88b331d5e0d145ef877b1dce1edc6058abf18a23d3c5cd825115452d066488b41149a31447a74f5f9d12399262eca590f963c4464888fd18ba394c219879f14f63d7c7178d590e3204bc706800f17aa35bc5ab8345172a2f7a62eccdb1cc93c466cc87cb15e62b24773829913be26947888c5d0c16235c009899b1c36298c48c8a1314b93d364ef84391592284c7a648e7928222747634ca399463acc7298d3f959234fc6cc88a311ce37945a68a7b1d6e34ac7548c9114b2399c58689df07c6269471b8af31a4638a430588d71ba22b6c5098a5499473acc65189d71ca62b246f28b4d1b322b5c0f089df07c6289c6cc89df03c2228c7448e65137a108c0098b6717122c92513ca591c6e06c45134ad79bca2d346cc88a31922386451f834517312e2650b854b17112c0e4d48e411cca1e8c5ef4b9997323664451890314f62bcc6ac893f13522c0c7328b0d1a85328e7598de5169a36644518e53194637945a68d9911462b5c5958e53159237945a68d9903c2277c1f18e5d1c6e06c45134ad7992238641b38ad69947328c5368c771921289e4d28d231ba2289a536c9df134a29b2651cde51b32228c54188e5122629647368aa7128a24146b64ad7947e0d1456b89bb17bd39766f28a591b32228c53b8e6d1cb93ace6cc88a3120629ec7598ca31bd2328c5958d99114629ec5de8de5155636644518a7b1946366445189131d023904732858b0f462f7c1a28e0d173e3102555ca59155633b47368c5112a537a66f489d71ab22e2c6cc8dfb11452e2e51f83451c821acc5ef8d5d1cda2b5e6ee80f91816007c0a18e12994736644518ca313523992651ce5319463acc5de84231b3213dc1f188a314f6240c6f28d5906021acc6ae8b0d1e5e004c5318ad714b239b46958c51164a2c446178b8b173d328e6f28b4d1b3232446518a59023e3acc7298d99114637945a68c911d6e25245548903177a) (ReplayFast.packedGroup 6 0x24444878efa970f2e1c5d14c7598ea2cea749cbb9177a13c46068b3b1c7231d268ccb3b121e244463a8e5f13523bea49fc5591676243c4888c75127e24045a18d191eb23a4a781cac90b6226942118b751bde184c1798b9119f63c0c5098d8f0756332c6bc8df58f1e37d26f1cbb916762ef42788c0d1789308e6f18c22943b28745108eb09bcb00346f2860294b32ee45de84f11bb6296261bc77b15922bc44f18c1f0b16221c3098bf717c61c640068c371bda268c5068a1714322d1c50b8a0d110e2bcc6bc814516992d1e3098c1f0ef62c9473f8b47116628f26edcc0d175527864f0803113c22ccc6ed89dd15da26445fb8b39137d33ee2da8cfa93c32ee459d8bbd09e2278447789a093c3303463a49a193c626844d289e112262b245768e2703c203cc5a48bf71c423bdc5058a711b9526864d08dda9b9728346e5491396762ee45de84f1181a2f124dfc00d16922bb44ee89be93432ee45de84f1181a2ce459d8bab18ea239c4d08b3b1772244c63a8aed13ba228c4828e391282239c74f8e651646063c60880e10cb629ec6ae8b0d1d36003465d8f51141e28446984ddb97722cec5de84f1181a2f125c6c5e517192ee65dc8913868a244c6ed89771c66178428f8e1292ef25dc51f8dc91226376a4bbcb3b12ee29444868b79178a303473784f116722bc46568dd3171a2b625bccb790062251c4ad8e05151e257c48289691be635625bccba312ee2de4486897b121a34f45788b391ba62e3456c4d3d995a13c44518911121e30345d58de71a7a3bec5c28b3b121e24446068bab1bce34f477d8e5b18e92e1652c8955170925ee6288e6f195a2eac488890f1bce244c69e897b1df634344aa8dd314c22e342f88a99128e38025c2ca61142e17c45c28937006238125c2caf113c62e146f649779286244c6ed4a5197462de44868a5112ee32b45238c5093072f8c4c1497792ee3abc59c8e0d15ea2e3456c4e0d9c66244c6ed851f0bc2384a4bbca3f122638646ed4a5193ba2bb452889771c1a326451f89131c32376a64ccb3917ee003464c8b0d121a35546a58e6513762f6a706ca5112ee2bb44ee8b3913c62b247068e55121637bc57d8e791aee2c5450d8b8515b1286e6fe8ded1436354c6e08ac3171a2b626a9c6111aa628cc6798afd15b135de4898ddb1c3228fa58ac9e3134a378c77b800c9cf339ec3018e7895f7285c56c4e75921e379c69e8e749437286c57d8d730de611fc58a888319e535ce4d18d771ae525de45b8ad894a338cc528897712262fb2528c9130bc229426aac4091aa939d663e81391202156466f4cd989663362523c9131bb606543968e12971b2bf450b854b08122e3252dcb791745243659d890d14b6291c737888112d2198473a8981032a384c4898dda94b72b6452d8e33121a291c0658e6e94b7243460684f1177a291c57a88b71cde22044b486611296296c4ae8b390d7e28fc4d68bdb10263372486cb3b1c7231d252ccde71afa29644868d6917b933a63828ce90796339a6a5c61d1aa937ce4658a5a941737bc5058df29307260c4c28d4a968734f45a18345177236625a1c913168638346208b471c9e3c2447e8d3d1bce2eac7378c0d09e2391c2f08e32968734f46f388fd175639bc4898e4f1e1230342788e471c6638346208c2d1436147c5a14e478dca38346208e4715e2291c6568dd30812310c5e08afb15be304c79d847e98872bc462188cf182e2eec6788c6115fa354247ecd3d11fa2ee41a28de7175630342788e0d122631047848e4f135e2d1c5e083fb1d7e35fc3cf8bc7195a1edc37389711b7e2ecc20e8d071a1a2a2a4b8c8fd17720d147068913188226bc5a38ebf1afe3c2469e8de7175630342788bc7195a1b9c3db8e4f0f3e2f041fd897109ae341c2f08d0d1c653afe4168ebe978f34f45e38de6935f34f447e8bb9068a379c5d58c0d09e238344898c41185a393c4d789b114362d0c48388fd17720d147068913188230b450d8b431e120f4c69e8de7175630342788e4f125a24ac6548d7f0f3e274c47e8bb9068a38344898c41185a286c5a1892b195235fc784892d1a7a379c5d58c0d09e2393c4a78e4f1e1223f45dc83451c1a244c6208c2d14362d0c4958ca91afe1e7c1e98a1512ee34f46f38bab181a13c459889d9195a36fc09781431e0d253e4b8878d09ae253c3cf83d30f6e1b9c6808a2916ee39024e9c8a312e21c6426b89d3195a1edc3738cff1a0227146868cc11c66221c62b8bae920f241c5418933125e249c54288a3175e27ec5308d47160228044a74907920e2ac24a7ccad13a7220433089809c8339045ed4ca9954e20b45e448fd9a7a36665de84f1181a2eac6f34f099a7a3c2460684f11b3228fc4898e191bb536661a28bb917793c265d58de6940338347578f09140125365d68c90986f269c6a54b4d8f9e16d4522ca451bdd37965098dca97472e8c59dcb3b1bca2d3461b8c91129a366445188fd19520d145dc89d31506253c4b48cdb1d8a04e475b8d671cca296408f8aef1c822c0c6688d4317be26345fa8719025e2f546b78b570b8a2e545928ae31d8d2cee6f28b4d186e32444a68d99114623f44e98b0d167629646a288cb19bd30de4e98c3701e6394a61bc9a513a6278465483451772278c6cc88a31bca243461b83e3139e29647448d2b1cca13dc797860b11ae))) (q (q (ReplayFast.packedGroup 5 0x36545b08719001a0eac6ba8d7b1ae2331c6fe82490246269c51b8a351996225c5cb8b1a97cb152c01084230b622f927a8caed1ea226fa63acc75167631f452d8b7d18a131d659c8c7d167631d452d8de318a2243c51e8b3b18da31f452d8c51185a1cb46004a3d947a28744ef8b331c5625a24efcde3147a277c4a58a5915e61c347798bf716ce2f8c38c8013133e14c435f8b109297252c553882d179229ea4cfc99f1c6a351a600c195180131b659d8c7d14b6314463688b7157a39fa636c9e1167631f452d8c5118da2bd44168a590e1a3bcc5fb87190c22079467b8b1098db2af459d84f118da2e1c57a89df159237bc3098bf70c2239ec4ac8d789bdf2bd44ef8def0b6238e47324b119622255c5924cf7850614c467b490f967613c46068c7d18ea243c4f04c9196862cec2788c91175a2dcc529490596862cec278890512023d0c4a6490f96862cec52d8c511756243c09c8901127a31dc1b38cd9122139ee73d8afd142e2bac6b98af91af531d659d84f118ea379c718898316ea38e47324983967613c46068bc49c6331f45d1872d032a38c263acc0d18e92dd64ef8af516ea1dec1f189831321379e59d84f11bce25546ee4de7947a303450e8bc518ea379c4ab8e7e9bcf228c6f38c7d174628f46058da51d0a1f2c5798021169210cc35f8b11184a1b9c3db871917aa30d2742ce391cc9379e63e8ba31bce31dc6484b49967613c46068bab16923a141b38bf718da360c5c34abd8e5a2af26eecb3b09e2377463e88ef130239945d189430ef610e457a8e43171a184c6f8813b1539250e4a18da493032cec2788e39181a31d26eecc0d18e92a7659d84f1170e2a744a18ddc92d339944b486611296260453dc1951c61379e49e8b3b09e230345d58de714f635f4654890312fe38c2477cb3b09e230345e24abd832a2af263ecc7d13c200c44774b6d934a2db24f0cb3b09e2303463a4c7d96722d0c59d84f118fa30345d589e11bc62bb44ee8ac919923a4c59989dd16862cec2788c0d1816346449f8e6514b2307c5fb800d1d36200466a8ddc9d27243c4aa8c0b1b4a285c58a8cd51bb933265a18b3b09e231f46068bab13c2378c6648b3b09e230347498c74999333244874a0b934a2b242d884231416184c1798b9116ce33ec6fa4cc9943a28f466489571cfd33266058aed13ba2b246d28a17162a33546ee4df59b1e0eac0098ccb1bea3322749c13911cd31f64f08de3167231f43bd8e931cc931f663e8bb9177a13c457889dd1cf22eb44f18c3714b23c0c6488c0d127d31f67498e64921f243c63e4ba39772275c5d14b3b97722ef25e2cbc5167539965dc8e649223) (ReplayFast.packedGroup 3 0x296e52d8de318a22ce45a18bab1cca397c6488aed1d122962576caed13ba28ac10b870d001a233c5af8c6714c6267a744cc7506522d0c744836b19d2244272fce5f135224425d5cb3b09e230345d589dd15da39e44f18ac9166e25044d28a0b1b4a278c6f28e19184525064a089dd192239d4482813914b22c3474d800d17ee307c59988e694170514505490592823244482813919bd2cde4a089e315da27745648c75166e008450b854b13ee2c542118b6d134a16c45f28a451dee23a439882e1158e34da4fbc54b142e00844fb89f513ba2bb473c89e3159239d452c8887183e184c1798bf71722385465789a31b1e)) (q (ReplayFast.packedGroup 1 0x2f1459c8e65137e2fdc4ee8f4116662f5456489e318ea2cec2788f510872008478d8f1d141a36944ce8b871dee2a8c091888b1e41399673289a91145) (ReplayFast.packedGroup 0 0x4f08c7518e225540658c7492ab25544f08b3b14b62e8c59d84f1181a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040040041000000200060480000020040400000420000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040040041000000200060480000020040400000420000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b64 : plus l z d 64 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ _s 63 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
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
  exact peel_all [8,29,34,58,66,77,103,106,113,114,129,156,162,174,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b29,b33,b38,b51,b53,b56,b57,b64,b78,b81,b87,b93,b102,b120,b121]) rfl
