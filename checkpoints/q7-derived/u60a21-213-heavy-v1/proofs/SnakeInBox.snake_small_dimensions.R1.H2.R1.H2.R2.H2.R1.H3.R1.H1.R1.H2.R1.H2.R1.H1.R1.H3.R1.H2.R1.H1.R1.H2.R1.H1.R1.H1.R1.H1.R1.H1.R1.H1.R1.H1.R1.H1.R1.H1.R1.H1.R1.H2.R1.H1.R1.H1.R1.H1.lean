import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 861672761804897222335639683100)) (leaf 4456887)) (.fork (leaf 58384665) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 125908377215173)) (leaf 452368769771)) (.fork (leaf 18143888236565) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1218209169838954549289179250796)) (leaf 120407194820635)) (.fork (leaf 140204578660475) (leaf 54483429))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4276569)) (leaf 435857973953)) (.fork (leaf 4424149) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4440477)) (leaf 911196408632676376074215096368)) (.fork (leaf 96214716899367) (leaf 56711925))) (.fork (.fork (.fork (leaf 866625126424957557949212508190) (leaf 53762445)) (leaf 52232238784583)) (.fork (leaf 4424105) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 445120127705)) (leaf 114912858317001)) (.fork (leaf 31339638497305) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 47832447000599)) (leaf 69826975162423)) (.fork (leaf 4309317) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 58384753)) (leaf 46732801122309)) (.fork (leaf 62125695672361) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 4563499) (leaf 106115557138605)) (leaf 54122937)) (.fork (leaf 53959077) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 625)) (leaf 47833655336967)) (.fork (leaf 68727060930605) (leaf 4243813))) (.fork (.fork (.fork (leaf 4571585) (leaf 7129)) (leaf 113811198828687)) (.fork (leaf 69826572574767) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 66528037642341)) (leaf 693292364427837485998026178568)) (.fork (leaf 575) (leaf 53401953))) (.fork (.fork (.fork (leaf 56367819) (leaf 132506252353737)) (leaf 54680061)) (.fork (leaf 4432411) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 139104664461493)) (leaf 4596271)) (.fork (leaf 123709085556881) (leaf 51272843340))) (.fork (.fork (leaf 123709622493337) (leaf 172)) (.fork (leaf 4424169) (leaf 4391277))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 466060649233)) (leaf 57645927)) (.fork (leaf 42334217707533) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 35736342732825)) (leaf 4424093)) (.fork (leaf 58399683) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 72019286745091)) (leaf 4260177)) (.fork (leaf 53008689) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 450892194535) (leaf 87421711769627)) (leaf 35737416605713)) (.fork (leaf 437603017411) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 35738356146207)) (leaf 69823350956063)) (.fork (leaf 4571529) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 4506057)) (leaf 69826438291503)) (.fork (leaf 101716973494325) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 48933166964805)) (leaf 101717107974313)) (.fork (leaf 4432411) (leaf 132506252353743))) (.fork (.fork (leaf 17043571204103) (leaf 114912858317003)) (.fork (leaf 35736342732817) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 50064736314)) (leaf 124808194449539)) (.fork (leaf 444985893593) (leaf 4555265))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 693292363247137775041065943048)) (leaf 455590388467)) (.fork (leaf 56908557) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 62126769446957)) (leaf 851768033450251791294591041608)) (.fork (leaf 58022805) (leaf 58384765))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 30239724199943)) (leaf 1124119076506712518494186946630)) (.fork (leaf 114912858284177) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4489713)) (leaf 4342049)) (.fork (leaf 99515801968661) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 476933612333) (leaf 62129454243913)) (leaf 4309293)) (.fork (leaf 665) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 56875785)) (leaf 1049843277800734667185996464168)) (.fork (leaf 110511187435657) (leaf 53188935))) (.fork (.fork (leaf 4374801) (leaf 4424117)) (.fork (leaf 58186665) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 708149458509379421723259224078)) (leaf 29140078370853)) (.fork (leaf 4243837) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 53598585) (leaf 4440501)) (leaf 18144022437905)) (.fork (leaf 132505178595533) (leaf 4456937)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 46574649350)) (leaf 4588001)) (.fork (leaf 99516339658901) (leaf 478410187567))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 51129505521691)) (leaf 122606218076311)) (.fork (leaf 635) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 57730333745221)) (leaf 105015105675311)) (.fork (leaf 4473239) (leaf 4374825))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4588033)) (leaf 1267728283084220674327277207680)) (.fork (leaf 140204713140347) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 140204578889967)) (leaf 96214716899343)) (.fork (leaf 69827109511271) (leaf 734096635537178628))) (.fork (.fork (.fork (leaf 4440533) (leaf 841863304062557166928214392852)) (leaf 68725718491165)) (.fork (leaf 615) (leaf 56629748359175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 119311441764563)) (leaf 128104447402121)) (.fork (leaf 1010214688548219814063071363096) (leaf 4424073))) (.fork (.fork (.fork (leaf 4358521) (leaf 443777786579)) (leaf 4473301)) (.fork (leaf 583) (leaf 4538761)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 822053844696854088489839919116)) (leaf 4210999)) (.fork (leaf 443643552467) (leaf 451160662759))) (.fork (.fork (.fork (leaf 40132468775) (leaf 106115288703129)) (leaf 96218744414255)) (.fork (leaf 4309265) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 140202833862863)) (leaf 35737953542169)) (.fork (leaf 1134023806189555049689116655690) (leaf 4555183))) (.fork (.fork (.fork (leaf 54352341) (leaf 130304812884013)) (leaf 831958574674898568059919368264)) (.fork (leaf 48933703852101) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 141302345490649) (leaf 4563499)) (leaf 30238650343447)) (.fork (leaf 52212482138) (leaf 4555189))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 61029808365607)) (.fork (leaf 5014110) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 990405230067978467210733617168)) (leaf 52229017165851)) (.fork (leaf 4358513) (leaf 4243715))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 86322064891931)) (leaf 132506789159081)) (.fork (leaf 16079734143533146123) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 43435608825863)) (leaf 1158785629363639204299945443412)) (.fork (leaf 131403384741935) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4571561) (leaf 54499815)) (leaf 673482905652448238364382052360)) (.fork (leaf 4243763) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4489645)) (leaf 4555181)) (.fork (leaf 827006209980988204657079271438) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4325659) (leaf 47380054034)) (leaf 125909315919971)) (.fork (leaf 4342047) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 649)) (leaf 56628003282983)) (.fork (leaf 464449839883) (leaf 4243757))) (.fork (.fork (leaf 53565813) (leaf 48185458718)) (.fork (leaf 141304358772929) (leaf 713101823203226734181090525200))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 139103322218709)) (leaf 40669405231)) (.fork (leaf 58203051) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 643)) (leaf 123710025162911)) (.fork (leaf 46734143692805) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4424089)) (leaf 461765157637)) (.fork (leaf 53823291506) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 585)) (leaf 4555191)) (.fork (leaf 134705007239381) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 107212249784323)) (leaf 955748349207967563039883952259)) (.fork (leaf 137997233119323) (leaf 4227345))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 437468783299)) (leaf 55433817)) (.fork (leaf 4391247) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 1049843277800703140339202981928)) (leaf 95115071070253)) (.fork (leaf 4407711) (leaf 57252663))) (.fork (.fork (leaf 54663675) (leaf 18143888220177)) (.fork (leaf 62129453998121) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 762606125262424593148619816980)) (leaf 4505993)) (.fork (leaf 1252872095844639916863203786938) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4243781)) (leaf 599)) (.fork (leaf 4538777) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 14844950634499)) (leaf 46843117578)) (.fork (leaf 117111747322053) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4571523) (leaf 99517815234611)) (leaf 121510062301261)) (.fork (leaf 52883652708) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 4243717)) (leaf 57088803)) (.fork (leaf 4276505) (leaf 47245819920))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 69827109511223)) (leaf 470758843163)) (.fork (leaf 130) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 1242968575382764907675556167798)) (leaf 58383297)) (.fork (leaf 128106594902153) (leaf 463107498759))) (.fork (.fork (.fork (leaf 4424109) (leaf 4456849)) (leaf 136905641074869)) (.fork (leaf 24740152582149) (leaf 48930482233367))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 841863304062557166928214507588)) (leaf 132505178546321)) (.fork (leaf 4210971) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4260137) (leaf 141302345474265)) (leaf 4440493)) (.fork (leaf 99517816021045) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 53221707)) (leaf 866625127531766708720460546126)) (.fork (leaf 45636067449) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4538769) (leaf 85218258296859)) (leaf 4506063)) (.fork (leaf 86322065793051) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 55630449)) (leaf 1084509830362490931464203714614)) (.fork (leaf 1168683104938148213610415063128) (leaf 4243789))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 836910939368709853920291733522)) (leaf 132505178595473)) (.fork (leaf 85214231748619) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 99509359386645)) (leaf 4571547)) (.fork (leaf 4588027) (leaf 55417431))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 18144022437911)) (.fork (leaf 139100905971885) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 1109252612881106658073752371264)) (leaf 99509627953173)) (.fork (leaf 623) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 141304358904033)) (leaf 4210991)) (.fork (leaf 85214097530891) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4358445)) (leaf 58384685)) (.fork (leaf 4571549) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 58384741) (leaf 4260113)) (leaf 4506089)) (.fork (leaf 4538783) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 62127843434573)) (leaf 1143928535060736335292688089166)) (.fork (leaf 55528894341157) (leaf 4440517))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 464584073995)) (leaf 87421577486363)) (.fork (leaf 4276533) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 44535522664463)) (leaf 111610833232003)) (.fork (leaf 4456905) (leaf 58384657))) (.fork (.fork (leaf 31339772813353) (leaf 4489627)) (.fork (leaf 822053845287203943693542785036) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 85222151577731)) (leaf 98416693764227)) (.fork (leaf 44535388905489) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 119311441272983)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4424129) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 16084304263614980227)) (leaf 123709622509769)) (.fork (leaf 96214716899371) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 473711993635)) (leaf 4522391)) (.fork (leaf 72019286728707) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 1267728283084220674327277469824)) (leaf 4530727)) (.fork (leaf 127008828317795) (leaf 4571545))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4358455)) (leaf 4211047)) (.fork (leaf 4440461) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 990414902064898750246649167888)) (leaf 250)) (.fork (leaf 713101823203226734181224742928) (leaf 4334095))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 65424633258007)) (.fork (leaf 141304358985975) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 51132727140421)) (leaf 66528440279095)) (.fork (leaf 4473317) (leaf 44532435656717))) (.fork (.fork (.fork (leaf 4506097) (leaf 121510330736797)) (leaf 911196409186092209084383756336)) (.fork (leaf 62127843385361) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4227369)) (leaf 114912724066449)) (.fork (leaf 1079557465668652625655670014100) (leaf 4407751))) (.fork (.fork (.fork (leaf 48453926946) (leaf 62129856897071)) (leaf 1064700371882249584611865968782)) (.fork (leaf 123710025162959) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 56154801)) (leaf 56171187)) (.fork (leaf 4522423) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 4465183)) (leaf 89620063739907)) (.fork (leaf 4555201) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4342041)) (leaf 48933703852103)) (.fork (leaf 99509359501333) (leaf 4456929))) (.fork (.fork (leaf 66527500754985) (leaf 4538755)) (.fork (leaf 139103053652125) (leaf 100617327796375))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 124807791796355)) (leaf 98)) (.fork (leaf 673482905652448238364382035976) (leaf 4424141))) (.fork (.fork (.fork (leaf 58384681) (leaf 58039191)) (leaf 57731273269289)) (.fork (leaf 4210975) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 105014032031887)) (leaf 822024830477183337389646970892)) (.fork (leaf 44535523123217) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 980510172086854270676569718796)) (leaf 61027123585039)) (.fork (leaf 792339658304644129070137081888) (leaf 4489709))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 438945358537)) (leaf 114912455172233)) (.fork (leaf 4440475) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 34637770743847)) (leaf 72018749874179)) (.fork (leaf 44531361898509) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4407755)) (leaf 990414901474535384244131266576)) (.fork (leaf 95117218521101) (leaf 41743278143))) (.fork (.fork (leaf 120407060602907) (leaf 452771472107)) (.fork (leaf 4407759) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 51133264076869)) (leaf 1015176725534081272640691126410)) (.fork (leaf 105014032031895) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1208304440598833875863278780520)) (leaf 136901614280857)) (.fork (leaf 655) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 454113813233)) (leaf 4309351)) (.fork (leaf 141304358969569) (leaf 466194883345))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 123709085573321)) (leaf 5218911)) (.fork (leaf 80823433846787) (leaf 53614971))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4522453)) (leaf 4587989)) (.fork (leaf 57662313) (leaf 4325687))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 125909316690019)) (leaf 792339655980340863884071403552)) (.fork (leaf 105015105871919) (leaf 30239992635415)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 30239724216359)) (leaf 103915996995637)) (.fork (leaf 4325697) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 67626206978075) (leaf 990414902064898750246649135120)) (.fork (leaf 68726792233005) (leaf 648721082183211673325238550535))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 35736342749209)) (leaf 52822711)) (.fork (leaf 131403384971431) (leaf 4391243))) (.fork (.fork (.fork (leaf 55450203) (leaf 140202699514015)) (leaf 53582199)) (.fork (leaf 935920755438411884356153589818) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 673482905652448238364382052364)) (leaf 140200686117039)) (.fork (leaf 25840603750407) (leaf 51129237069837))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 86322065875085)) (leaf 85221614641283)) (.fork (leaf 4210967) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 61029808201775)) (leaf 136904835801289)) (.fork (leaf 58384725) (leaf 133))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4489631)) (leaf 41877512257)) (.fork (leaf 1059748007188411278803332268172) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 68727732084829)) (leaf 61029942616163)) (.fork (leaf 4506031) (leaf 141304224751857))) (.fork (.fork (leaf 123709085573265) (leaf 467805692693)) (.fork (leaf 4407703) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 39058595863)) (leaf 645)) (.fork (leaf 130303739125805) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 42817151055) (leaf 65427854876743)) (leaf 103915996749877)) (.fork (leaf 69826572574823) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 87421577420827)) (leaf 45631544647683)) (.fork (leaf 95115071037453) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 141303419248833)) (leaf 35736342700049)) (.fork (leaf 66527500755017) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 57072417)) (leaf 4522397)) (.fork (leaf 4391295) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4440525)) (leaf 4456945)) (.fork (leaf 58384761) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4538831)) (leaf 931005867666333555936184696888)) (.fork (leaf 122609976598687) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4489665)) (leaf 827006209390692394298373619726)) (.fork (leaf 55401045) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 26)) (leaf 54876693)) (.fork (leaf 123709622509781) (leaf 55777923))) (.fork (.fork (.fork (leaf 54696447) (leaf 4366867)) (leaf 473980461859)) (.fork (leaf 4211023) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 767577834835439091427274276902)) (leaf 454248047345)) (.fork (leaf 56187573) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 49796268086) (leaf 105015105872015)) (leaf 54335955)) (.fork (leaf 132507057627309) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 53286355050)) (leaf 1005271996146377638875499642902)) (.fork (leaf 99509896388629) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 137997098901595)) (leaf 732911280207620468745741565960)) (.fork (leaf 1163737994057491022556762914902) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 577)) (leaf 62129856913457)) (.fork (leaf 136905641238745) (leaf 4440549))) (.fork (.fork (leaf 107211712913411) (leaf 742796666782183246296282071052)) (.fork (leaf 1010224360840251973481320841240) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 47830836387863)) (leaf 68725718556749)) (.fork (leaf 4571573) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4260209)) (leaf 96218475782191)) (.fork (leaf 96218744217647) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4440571)) (leaf 4407719)) (.fork (leaf 911196409186092210184164016208) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 56515293)) (leaf 4243739)) (.fork (leaf 68727329169461) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 443375084243)) (leaf 443509318355)) (.fork (leaf 53795217) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4407727) (leaf 120406926254107)) (leaf 139104127393965)) (.fork (leaf 4325725) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 457335431929)) (leaf 653)) (.fork (leaf 4374813) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 42682916941) (leaf 132507191861423)) (.fork (leaf 4309361) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4588003)) (leaf 57731273482279)) (.fork (leaf 4489679) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4325757) (leaf 66528037642313)) (leaf 25839664226311)) (.fork (leaf 30238247673863) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4292891)) (leaf 141304224555201)) (.fork (leaf 4235779) (leaf 437737251523))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4473333)) (leaf 15976151900248694787)) (.fork (leaf 58384647) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 67626072694811)) (leaf 1138976170883411369896697167948)) (.fork (leaf 48051224604) (leaf 4276553))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 633)) (leaf 4268551)) (.fork (leaf 35738356211759) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 46734412161093)) (leaf 58384743)) (.fork (leaf 437334549187) (leaf 130306960662733))) (.fork (.fork (leaf 7194383321030331514884) (leaf 5021748)) (.fork (leaf 105015105904807) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4506059)) (leaf 4506061)) (.fork (leaf 51407077454) (leaf 460288582399))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 5021876)) (leaf 112713566560333)) (.fork (leaf 931005867408065628105368862776) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4538849)) (leaf 4276521)) (.fork (leaf 14844279480323) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 1129071441495734758279226654792)) (leaf 57269049)) (.fork (leaf 35737953558581) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 136904835670185)) (leaf 66526426865737)) (.fork (leaf 457201197817) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 99509896421429)) (leaf 136903762026697)) (.fork (leaf 4243835) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 96211495673871)) (leaf 85214231765019)) (.fork (leaf 4522497) (leaf 792339658304644129070137147424))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 4473257)) (leaf 38655893521)) (.fork (leaf 767577834835439090877182820374) (leaf 100615985504407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 688339999733990172990103502854)) (leaf 58384717)) (.fork (leaf 461496689413) (leaf 53746059))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 124806046703747)) (leaf 118211393167559)) (.fork (leaf 101716972740661) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 141303419347177)) (leaf 436126442177)) (.fork (leaf 1143928535577249675705230868558) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 33538661785629)) (leaf 141304358985919)) (.fork (leaf 80814775779332) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 970595771292620742025836265480)) (leaf 140202833862815)) (.fork (leaf 140203907735727) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4587983) (leaf 141304224768237)) (leaf 58384669)) (.fork (leaf 458812007165) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 34636696870927)) (leaf 42336097181701)) (.fork (leaf 118208171548823) (leaf 69825364353055))) (.fork (.fork (leaf 130307497500845) (leaf 117110136316053)) (.fork (leaf 54303183) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 451026428647)) (leaf 4587977)) (.fork (leaf 822053845287203943693542834188) (leaf 4235779))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 812149115899509319876720754696)) (leaf 56138415)) (.fork (leaf 458543538941) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4555237)) (leaf 4358525)) (.fork (leaf 66526426865689) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 732911281978543932467369508872)) (leaf 106115691372703)) (.fork (leaf 123709622493385) (leaf 119310501748873))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 61027123585067)) (leaf 61026049810447)) (.fork (leaf 136905641205941) (leaf 42414448713))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 4374849)) (leaf 46440415236)) (.fork (leaf 1223161534459014884902752075886) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 85221748859011)) (leaf 134705544077493)) (.fork (leaf 29138736029701) (leaf 4260119))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 127008828055651)) (.fork (leaf 35737416605737) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 52642485)) (leaf 139103322218701)) (.fork (leaf 4334095) (leaf 4473289))) (.fork (.fork (.fork (leaf 4588005) (leaf 66524279119897)) (leaf 970605442699177659059233914888)) (.fork (leaf 55073325) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 461630923525)) (leaf 673482905652376172523805573128)) (.fork (leaf 1005271995260933923337441165334) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 44964896879) (leaf 138003542139035)) (leaf 43488321625)) (.fork (leaf 940910596906454227163330347068) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4243741)) (leaf 4325661)) (.fork (leaf 1049843277800734667185862017064) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 53926305) (leaf 66528305913909)) (leaf 24740957888517)) (.fork (leaf 473846227747) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 72018481422339)) (leaf 4596271)) (.fork (leaf 4210951) (leaf 12645390409731))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4227441)) (.fork (leaf 54494462076) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4473305)) (leaf 53778831)) (.fork (leaf 4292909) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 117110136348821)) (leaf 123709890928845)) (.fork (leaf 105015642808479) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 127008827564131)) (leaf 4260161)) (.fork (leaf 50601672770) (leaf 4522487))) (.fork (.fork (.fork (leaf 4538779) (leaf 119311441666201)) (leaf 4391281)) (.fork (leaf 455456154355) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 131403384938543)) (leaf 4309253)) (.fork (leaf 1124119076801860423673539772486) (leaf 4358465))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 57629541)) (leaf 67626341195803)) (.fork (leaf 4555177) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 58219437)) (leaf 105015105904687)) (.fork (leaf 439213826761) (leaf 4342033))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 140204577906811)) (leaf 472369652513)) (.fork (leaf 4522421) (leaf 4358503))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 139105067032699)) (leaf 48934106603603)) (.fork (leaf 4473321) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 113810124972175)) (leaf 139105067180253)) (.fork (leaf 861672762837928402911926845516) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 130306155323469)) (leaf 629)) (.fork (leaf 69823216672815) (leaf 4424081))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 458677773053)) (leaf 476799378221)) (.fork (leaf 56531679) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 66524279136309)) (leaf 639)) (.fork (leaf 4530727) (leaf 4276487))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 58384705)) (leaf 4301323)) (.fork (leaf 4506055) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 141303956119769)) (leaf 56892171)) (.fork (leaf 4424133) (leaf 24740957921293))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 125907840344261)) (.fork (leaf 124801482793059) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 881482221023039860632889884708)) (leaf 4497955)) (.fork (leaf 53205321) (leaf 475322802985))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 62125695688749)) (leaf 85218258313243)) (.fork (leaf 122609976598727) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4342039)) (leaf 4522491)) (.fork (leaf 57105189) (leaf 442032743119))) (.fork (.fork (.fork (leaf 122) (leaf 1188490447982663666200514658400)) (leaf 56351433)) (.fork (leaf 4374791) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 76424849481731)) (leaf 58006419)) (.fork (leaf 4587981) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 29139004465157)) (leaf 463241732871)) (.fork (leaf 138003407855771) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 4571575)) (leaf 53942691)) (.fork (leaf 120406926319643) (leaf 95119232573485))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 57731139264581)) (.fork (leaf 66526426767385) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 40266702889)) (leaf 55253571)) (.fork (leaf 100617059377319) (leaf 4440451))) (.fork (.fork (.fork (leaf 51809779796) (leaf 43433863536647)) (leaf 31339772813337)) (.fork (leaf 48856629288) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4555241)) (leaf 4473241)) (.fork (leaf 693292364427837485998026178580) (leaf 470624609051))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 4243805)) (leaf 55827081)) (.fork (leaf 52232775721031) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 119311307448473)) (leaf 136904298930377)) (.fork (leaf 990414902064898750246514917392) (leaf 56498907))) (.fork (.fork (.fork (leaf 43756789853) (leaf 110512261243017)) (leaf 56630151028807)) (.fork (leaf 56628003266567) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 55040553)) (leaf 841863303177095435342177665044)) (.fork (leaf 68727597867061) (leaf 87421577519247))) (.fork (.fork (leaf 4489697) (leaf 139103053717709)) (.fork (leaf 4227353) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 140203773255855)) (leaf 827006209981051255601953816590)) (.fork (leaf 453979579121) (leaf 681))) (.fork (.fork (.fork (leaf 470893077275) (leaf 53025075)) (leaf 112707257376845)) (.fork (leaf 4473335) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 123709085556937)) (leaf 4391289)) (.fork (leaf 139103322218653) (leaf 55990941))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4309321)) (leaf 141304224751809)) (.fork (leaf 970605443289509498214958530568) (leaf 53689057392))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 45099130993)) (leaf 45501833335)) (.fork (leaf 647) (leaf 58384695))) (.fork (.fork (.fork (leaf 57285435) (leaf 18144022454287)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4506001) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 15971647750865510403)) (leaf 55958169)) (.fork (leaf 136904298930329) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 55614063) (leaf 52228882915351)) (.fork (leaf 434515632827) (leaf 4211039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 65427989127267)) (leaf 4440531)) (.fork (leaf 106115691372719) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4489723) (leaf 4268551)) (leaf 118209782210711)) (.fork (leaf 59928820162629) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 141304224686305)) (leaf 141303419347153)) (.fork (leaf 124805644050563) (leaf 4456873))) (.fork (.fork (.fork (leaf 4407791) (leaf 53975463)) (leaf 4325657)) (.fork (leaf 54532587) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1138976170440675999679115264076)) (leaf 439079592649)) (.fork (leaf 464852542219) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 1158785629363652716749034913876)) (leaf 4407803)) (.fork (leaf 101716973658265) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 4522395)) (leaf 55056939)) (.fork (leaf 631) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 56548065) (leaf 14844413698051)) (.fork (leaf 99517413531813) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1049828770395719859609753681960)) (leaf 464718308107)) (.fork (leaf 141304224751841) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4227393) (leaf 1010224360840251973481320742936)) (leaf 671)) (.fork (leaf 112711552868493) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 42334217674757)) (leaf 51944013910)) (.fork (leaf 35737416622125) (leaf 4456897))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 931005867666333557036501762104)) (leaf 141302345441489)) (.fork (leaf 1129071441495703231432567619656) (leaf 4374817))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 69827243663455)) (leaf 69827243532351)) (.fork (leaf 4473267) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 54843921)) (leaf 4522465)) (.fork (leaf 48934106505241) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 827006209981051255601953849414)) (leaf 99513654485013)) (.fork (leaf 4358441) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 55024167)) (.fork (leaf 812149115899509316028228730888) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 911196409186092210183895384112)) (leaf 35736342749201)) (.fork (leaf 141304358985951) (leaf 4588013))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4456841)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2163392811492445440261135065858036871672676356)) (leaf 445254361817)) (.fork (leaf 641) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 56924943)) (leaf 440690401997)) (.fork (leaf 1119166712108040132263515553860) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4211019)) (leaf 4440557)) (.fork (leaf 44) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 4309255)) (leaf 1178595087991454503742496538716)) (.fork (leaf 61026049810471) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 48934106112023)) (leaf 4571537)) (.fork (leaf 141303956250817) (leaf 26941055115281))) (.fork (.fork (leaf 4276601) (leaf 141304358969537)) (.fork (leaf 457066963705) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cca5cecb3309be2cc25cdcb3303062cc25cccb3311ca2cc25cbcb3304c62cc25cacb330e7a2cc25c9cb31082a2cca5c8cb3301522cc25c7cb3312962cc25c6cb330c662cc25c5cb33059a2cc25c4cb33130a2cc25c3cb3304aa09fa5c2cb330e5a09fa514ca2916652e0e599827116612e062108b3296ff02cc5994b7d92ae2cca5bdc64316652de616d8b3296ef1ec45994b758cfa06ca5b9cb311666183c20a84df054a1cc43424b718c46133c28d870d0456213409b87f510ee0ffc0334b6f967604225b6c791050d2dae59887d506de20643048b69801e2d4619f84b696532ca429182b8969f0c845498a8f169e1cac4ac853d13ae2d0c3308b5109092d965a38b4109ae1ff44a080a10a7a25e45974b6790c619042738b630a8a10445b38b2915e22d5c174841f05720cc4291825d021e053c5b24b6785620dec15c4b658bfa2d6a5b1caf10b162d725b0c6f901b62d6a5afc58b15e62d763b38b5b94ae0e125abcb25134229e453b823902e21a245954b59968228245038a0116b2281c5008b4f04e62ab45588b570bb12d664ac8aaf156a09cc2ec869701412d5e4e98697042e2d564a08b538a7a25e25a8c8a5079d2d3e5a0832101421cac34b853d0bb225e455b8b4d842e274a59ac8e30b9609da4e9c90f13a627344e78889090a01cc21e49d3964620ec068876100e622244e9848496972d1c5a08b4b09ae250429e87fd01422cbc4bc821700e62cd424289fb156209ca59ac62b09ae250429e80a10ffa2cd25a5cb41168e1ff426b80a113fe28145a4c273155a17625a3c62b168307645a2c7d7042e243c5a18b45139e274c5a04b45968a0a4437887d705e6085c4ac8073151612125a2c0d1087a20ec59189cd11112d0e4e889d516832c8c4448b3f8ec220ea59ec2b106f6104259dc407064203ac38889990ac202e447b80cb10612ce62038ab9156626bc01585bf0bb227ec1394b37879e121259ac5d9165e2adc4bc8485042e01ca598c90b16612cce2f98b318e1e0fa2597cb2f13f6280c1398aaf12b12cbe2ec8aad156a09cc4fe8958965b0fec53a872096570fec5838720965324b4593c8c7164b26841884b238cfa156a590c7ef09e92c7e46484f4963b16ac27a4b1b847e13d258cc71909e92c5e1fa84f4962b149c27a4b13806213d2588c96b09e92c3e32884f4961b081427a4b0b89ea0a040cb4b0989ea209c0cb4b0789ea0d240cb4b058aa61782581c1eb0bc12c061d185e095ff01242f04afd8cb21d3a57dc0c70e9d2be6352874e95ef1d3c2ed842c95eb1d3c13a842c95e71d3c05b842c95e31d3c4ae842c95df13d40d580be95db13d41ab80be95d713d400980be95d313d44dd80be95cf1d3c3a9834495cb1d3c218834495c71d3c061834495c31d3c416834495bf24842f04add86fa178256dc5e1005e09fa56cc5e112d209fa56bc5e1040609fa56ac5e10dae09fa569c34501161d3a568c34512561d3a567c3450c2a1d3a566c345055e1d3a565c8ad017d2b262c480be958f087405f4ac58dee02fa561c015017d2b064de80be957f107405f4abd817e254c4114abb817e0b5c4114ab9817e12044114ab7817e220c4114ab5817e15544114ab3817e07b44114ab1817e0e944114aaf817e012c4114aad817e26444114aab817e1d5c1a24aa9817e10d41a24aa7817e03241a24aa5817e20d41a24aa38d2a1782550c31f0bc12a7e3fd85e0953b0d1426a80be95370d140bc80be95330d1446d80be952f0d142de80be952b0d1408b800095270d1443c800095230d142a68000951f0d140f18000951b0d1435d800095170d141ce80009513117c0cb4a8790be065a542c1cb032d2a0e0318196950323f40cb4a7f832e271c27a4a7d832e1ab427a4a7b867a065a53cc19704f213d253bc19712c613d253ac1970f7613d2539c3dd04fd29c603e827e94df181413f4a6d854209fa535c77504fd29a6481842c94cf17a42164a65886610b2531c82f0859298627e842c94bf062c2164a5d8bae10b252dc42d110e1d3a52cc42d0ab21d3a52bc42d07ce1d3a52ac1970222208a529c19710e6208a528c1970a8e208a527c19703ba208a526c9ab04fd292e0ab827e949322c413f4a478b2209fa522c22104fd290e37f827e94830f6c13f4a3f922e09fa51ec60104fd28ee14f827e94731dc413f4a3784fe01842f04a358bc609fa519c27f05061782518c27f01821782517c27f09f21782516c27f033a1782515c27f0d561782514c40904fd289e4758822944b173c4114a238832208a510c0ad1045287e4a78822943b18e44114a1b8d7a208a50cc9891045285e3378822942b0c044114a1390461c0c05f4a11904601ec05f4a0f9046246405f4a0d8c06208a505c8230ee602fa504c82301c202fa503c8230a2e02fa502c82306ca02fa501c823003a02fa500c823134a02fa4ffc823062a02fa4fec8230fe202fa4fdc823099602fa4fcc823090600024fbc823023600024fac823110a00024f9c27f05da17824f8c13f04fd27be44f827e93db15ec13f49eb842209fa4f4c6e704fd279e1e2827e93cb0004035882293c700042f7882293c30004145882293bf054400049dd8df600024edc00110ae0d124ecc1c30001275e00087bd0689275600088910689274e000856d0689274600083b50689273e000805f0689273600088fb0689) (ReplayFast.packedGroup 6 0x306c40a4d3b95c22b8c35f4d399a4210442a2886296b72bcc6598b5a9a6f13840d04d3589461d52698cc391a6134ce5b184e69a63195c6474d2f8b2e1ddc1054ce199c2218a696c8310eb213ba695c09307f62c9430b4d298dd22f92693c529067e028a692cb5f09cd348e22b87210fda0fc2690c4c504720ac41bd82b89a131114684858a9a07311c2c584450662190420f84e705d2210c68186f89a3f11cc56d810a995714046554ca9832232a266dccdb002d2ca659485c696cb08c45b24cdd99ba09ba659ccb30bf9347615c878f06f61cd268dc63b067e07da595c4c5165534664a389b50571345e578838510c60ae406d89b50df2251c35b4d059a0a262a68ac2871a2714c43724d11867e14a2687cbf30c12207c686c7e31a1711d40014d098572218c683c37b19c1341620d8ca311f1340e58483fb0572218c2d386b708ae26d44a34d018fea0ffa67fc0af19fb04841a34cfb98ce1eaa65ecc29197933e621c859d03a533de19f863a99eb115c595c3f10b4e1fb45954c9d97ae3272679cc230d852f3654b8bcc988f311c15c4cf1988e0ae2677c7350f1d33b6069878e99d70aa434b4cbf997e0ae2674c4b90899339e3c286cc999f1a3c6674ce584ce2542671c6b70df13386208854498ff2d9411889990ac231fc05c4c7d98fa23da5a1cbd51685337e154812300ae168a598c12300ae2302599cc1716652a264aa8992950b2a145448b3387961bbc5998113166133764df8cdb852e32ce0a78cb31652097266cc68f0e45335e20383210552331666285a299ab1a3c1d38cd38b2e1132668cb5d102200da667c24b00cd2c9e1bd8b270125333647487a299972fb413d4cc989c219d25f1c96f17c6194a663c7470f69331602b883102461d6427784229987108c091805699830d840a94cbf96120fec59ec863164a2cf42a24cbd95562b9c576819e9977036c4784cb991ee32de38880b90ac2266265ac76709cd32ce08788629963054c1b08334995f071456e4c9d80d2262c64e86e2995b30e42204cab8bbe32a64af81f90d020fac5b24ca79882114c38889990ac202e447b80cb0dca073c2988579086e1d6419d84ef0e8e108c3da8123075e015c0b485a312520aa40158697080e2504084853d165e229459b895912f2085c63b8286994b21343fa4ca389c20662650cb85182a2eb4532c99b14ca158a64fcc1509b22eb42b14c9d8f0a0b5264dc475021932665ea8192992f048407b4c95845e324e41881a30eb2206a643cc87139a222421e8b4b08a61c444cc8561017223dc0658830992329f41dd4c8f907e28bc1494c8d97ae2bcc57883350d3e0b444a687a70a4a2f1454b8a9b15b9322e4f38c0d061a32260b18a1f0459321e591883b01a22d2c22987111332158405c88f7019620c2642cb4712b1320e38888311332032c2b088f70171319660d8adf138a0d3c4a682670a4a00246324c818a7a1cac1394c7f91ee31f6065883098af315c4e54c75868e31d40c74c7b948e30341e8822c98f30d34090888a96872fcc40f4b3793ae2cdc5a14b2f864219841c8853d12821cac34b8b2e98d3306c6344c77951e274a63ac8e9034931c655082e118e2318447a4c7395420b846388c6104ed31c65508b0508760b843d04c6f867e272a636caa115ca2b8447a8c6110dd31ae3c2894298d3059440a4c6786c20fb2632c815098e2b72631c8e9069931864a187851389317e27084fe98bb192c3d04c5b8f0a072262cc63b18af0cfc0074c55869e11d40044c5393960cfc4e14b4f95262a3c4ac89d714062d0c2428b4f079e2cbc452869718a219825aac9fb13fa17644ac869716a931464a0853c968f25e410b4b658a422d94429817b168d2d965b2818d042e313e54689d296bb162c5ae4c4d87f60ae45928c4b85620dea624cc430e41311e11c82b106f610442a28862988b115c2d383fa988726843444b25964a05c2593cb27011931063fe8b46968302845a04b4590da2d1261fc67d117d30f630782a498771de42274c3981ca213a61bc51f037530d61b8802498670c743fc4c3189a605da617c8d90b7530b612787269857100c04e4c2992721892613c2bf0f2d3096233810298470e2401f4c2192e6196a60fc2ef0fa130762538142983722842be4c19842a1bb260bc3c900dd30560668836982714140d44c1193721a62607c3291005303647185ca9817098439d4c0989b62cc2603c181166130164708b30980717145984c0184b62cc25ffc67d0db92ff633e83be97f72cc41f285e097f32cc404185e095bf2b7c5984bf78a3a2cc25fac1b916612fce1b78b3097e3008c5984bef93522cc25f6c69116612fae3fb8b3097d313445984be782ea2cc25f2c28d16612f8e598875b16652f86598850316652f7e59881a716652f76598835116652f6e598832516652f6659884dd16652f5e59887170bc12f5659883ef0bc12f4e4838b3097a317ac5984bcf85122cc25e6c67d13592f2e33e886a979319f429d4bc78cfa0e3a5e2c67d08f20d125e1c39316652f064bd8b32977f198c5994bbd85ee2cca5ddcb33004e09fa526ca4d16652ee6599869304fd2ede49d8b32976b189c5994bb385822cca5d8c79916652ebe2348b32975b04145994bab90ce2cca5d4c53716652e9e0ea8b32974b0e2c5994ba396621a6c5994ba196620cac5994b9f900a)) (q (ReplayFast.packedGroup 6 0x26642b080b9103635044318af116c21adc1f08381068218a40498ccb066a2fbc6cc822f06ba068c6f483e106822bd45788bd5182a2d0c27889771bd937a619b8a2911ba28e42b14ccb8e8a332c5738ae11bd22f0414d84c3012234726f4c137019e2f8c5e98499185e0e6c5d184c30e3e019a665c33717aa332c5568a9515262a3c6f4829b16f61e2c07c8a1d0bb2329c0c64de997f2283c5738ae1026e033c5f18bd3073606c454f8bc89997332c57a8af115ce2b8461a891d1bde04dc067839b17c5369e6f38a9516aa1b9401d8623099e146c04086771566377c17482d911e2345c22b8d510d620d0c410896710c62c941588d0709ce25544c9870d109a1fd404b81cf113a15e41ff831b01c608ac30b8af116c21adc586856f05a20e0431688b9155a368c5a58c77042e2a4c54787551772369c54a8b55039e22743aa8d1708ae218c5788b610d6e37a468b84571886169c1fd8bb91bc21d7c6f58a730dc1378668b84571886169c1fd8ae715c237845398de31502104c09b8de517c6024c6178bb11b6d37a662185a707f60ae41bd873517722b9c570878f14da29246f58de9150233b420981371bca2f8c0498c2f07362ec4261893300cd33b63c78ae515c21b8468f8c270fd233b4360820a9b4f1c8415c883106f61d6439a84ef0846048c0c6805708a6335c65385a3021217641548da708a22d3c4bc846f19e22e846e58baf17621d140498df317621f7c0494df3979e0b3c3c7860914921f541d6843f0c8937c66d18b4b152a114c0c64def97820a6c2614ded986a24726a0cbf9174219ac0498bab034608bc6a04deb9862033c6488bc3026d35466a883f098bb2b945708c5c9bd3310c6f185a707f629b468e4de7952a2d54372803b0c46133c28d80810cee2acc6ef82e905b2218c59282b11a0e204401b4de595ce2b8409b8bd3180612626f1c3f115ce2b8462187ed0b4e1ac41fd8bbb19222e8c5e1813717a612626f0cae515c21b845518b0103b5377e5568a9514ee0fec5aa86e50076188c267851b010219dc53c88310e42377c62188f10b4e115c68b4ddf95662ac455787af05b2264c174870d140e063442685d90fea025c6534ddd98562b9c570811518061f0263fca9f15662f546068c7f07e6268c40c86a7138a0b444a6856f0a4a2b745888b0c98ff11246c5cc1517aa30346c5881896772a344e98217152225644bc8acf167631fc237833716861d126edcc0d001e21c42ee8299008537662f6833a988f29e453b8c469baf305c4514b41968209ca6eacc11045133c65dc80e7147607d26dbcc3d0986298c3424b4d81d60c842038109157a2cbc5a64da594762ee41d0876303ea359e6b383d296bb2a541438b5d01fa29dc53c87231b4a2d7c6db8721188633c26d2cda50d1d374e5678acd036e2fd42784ca9819632a26e8cc3d173a2e4c4cf4dcf941e07926c1c9711b0537363858bdd123d372e38889990ac202e447b80cb0af222743ac875509de2eb45984dc994aa293c53784eb0959371e4bc85809b8b05b4537821a9b8724bc36c8a349b83014c1d58c3e9b7f01d46dec567091536ee24585670f6536e63e583e29b6f35ac5af4db58f5e264a5accb59106232e40754db38e1a21326d8ca2903f52c9e59382b89b5f19f40eb4ca5812e1c346524dad984a2b8c57282aa9b5711845c9861c9b1330546c44c5d960231726d4c9ff140a2d2407587111332158405c88f7019620c26d3c0410956052459b839112b12d8e2c58445066202c40f78161054600842db88650f221c8c143868f16c6369622684e70b2e19041d34da381a210f441d8889139a2c8a623cc471b4335ac6244b5d952a2bcc5ad8287066203f4391868f089a165c1d38641083e139c1748cbf16b9367e37a83a8965714c41074b5788ae293c5298a7714f22d5c595861704fa024c5e0819a9b3b13bc661ccc30b452d2619089410e561a5c5a44a65982a28a45324d9b982a28a40e68bb503f5341e15c8d0716c5366656f8c1b10292d4e5728ae1160a17dc3d04c4b96ae312c15c4b55990e0632597cabd15762ae45598321165e2d544528273166e1cac5a989589b2f016c5ca87ea965b2c2c5848b2584722c946218b2c9973032c65c4d95995620c26c9ccc10d4d364623a834e9b1f27a42fc87e49b1b30345678acd0bba362e62b881e9b131f545a14d8780a2203c2c64d85982a1f546be4d7f98362ee46bf4d838e2a11026c0c78b0bca03e26bfc83d175e15726becbd5103e35ee62b8b349af335bc62c8b3499cf30ac5738ae117c6265c67381c89aef303451e853302c535d644e87549ae708e430b4d7195be047440a4d6f95c22b8c0f34d6d82d224a266acc1b15be20525b6c2e919ba07bc0b082a3004216dc4328b6d0e462d9c66a4d6b960e2cf61fd8b3d057135a61d48d678dea0b726b2c1651a7931062298c410bb1358e5a889c29ac3007c2f3898a997f218c2a28cbf08212cc62118b31066d34fe60b8d3e9abf1c8c07e4d5d9172356e1b0809a997f2c2c65f4d5997a221dc3044cbf997e29d439082b91886355e1bd8239056135565e189c89aa313146a84d5388ae0fc46a8c5a70fda2cb26a7cc2303d135363d2891e9a972c7c2c64d1794ae345a6a4c70d01c5351e135858c9a8b0acc0038a7a9a87210c2734d419836205269ecadf1a7934fe3e587949a7b) (ReplayFast.packedGroup 6 0x3c5e49182de9e2b13ec1098be49e2713ec3c18adc957f13ec2728abe9e2313ec0c28bc49e1f13ec1284f0d89f6235a785c3610ade2c32732c36105f23992784c3610e862afa783c361035d3c161b088ec9e070d843464f0186c2124a77fc36107f93bf630d85751c85387630d832d1c39283630d822514193bee30d82fb0fb93be630d87ce9def186c1914ef58c3621fa779c61b07793bc630d874a9ddf186c2544eed8c36145253dc573069629ea775c57300222e7a774c5730b2628324ecc5730c322762773c57304122eea772c57310f6373a771c573108a2dd2770c573136d3b7e2b987509dbb15cc3324edb8ae6241276cc74504a60b1a76bc745080e11ba76ac74512822d126e3c9590c8a0e440a44da392b219146e38da29da71e144498b0c95f31e140068af89da31e144848be49d9f1e142928adc9d9b1e141368abe9d971e1431b8bc49d931e143e94ec78f0a10ba762c7850ca938561218e149d871f0c5dd4ec182662eea75fc6b117753af62798e429d77081c51a4eb9892a28d275bc3591c393ad623d8dce9d671ea46e74eb18ad6373a757c8b314193ab60ac8a0c9d5701143ee4ea987661f72753c76916e93a9602e8b749d4704bc5864ea185ca2c3274fc49716193a764198af89d3717c45f24e99878e2f9274bc85915b93a561ca8e649d2725f47324e91830e2afa747c5d5157d3a364778abe9d1717345e24e898fea025a743c0eb06413a16203810896cb26645b24b2389562c8a741c8a516470f3c5914c2b981a18ec20b800f09d9376e61c8dda992f30ac64b4d79984235e2638cc0d18e131ce6068c729bff30546ff4d61984235826a6cc111a9931b66068c6c99bf2f0466f4d81982236026f7cc3d1bdd363e6068d8e991330346444d59982235626aacc2b1aa93a066158004984b30941554e7f984a115273ecc250efd39ee60889309cf330bc1324e77981a13b273acc0d11e939ce60685dc9ce3303440c4e6f946e2202736cc350c0d39ae61385689cd330bc2584e67982e0402732ca110fb5398e60687e4985b30b400d4e61982e14d272fcc110f15397661e84c29cb730ac24c4e5997f206c272bcc2b0f81395661581309ca730441f14e51985a0d8a727cc21073d3936610898a9c9730840f34e4998221822723cc210a9d391661e899e9c87296c36f4e4195a6029a71fcc17028938f660880f89c77304415b4e39987a0c2a71bcc3d0d0938d6610807e9c6730841ef4e319842246a717cba30ffd38b6612840e9c5730e40694e2998721432713cc0d0459389661087069c4730e43b14e2194b2205a70fcc0d1179387650888089c37303425d4e19981a166270bcc0d02c5385653f87889c2730942e14e11984a237a707cc2504b1383661287329c172f5c0344e0998421afa703cc3900853246606818e965f2ee45974cf1983633c26e7ca4d1b9d2d5e6158b569b6330546d84d3d97de34f269dcc211a7535be6108d6e9ae3306c6b84d31860634c2542cc17150932865218ca0968730545a14be398562f8a6e6cc111b992dd65c28b7497772eec6484d97987a365a6d5cc111b5538166158825173a13da647cc39191d322e5258c8a98d32b7c6344d9b947213646cd4d6597de35926a8cd510755380e6158a4f14a60ce45c084f69c03309449b88990382170a6ffca291766266a6fec137117621326fdc73916bd37e623a85a496bf29bc479871507a9337e61588f308962722597cc1b00a931866308d1e9bbb2f446ee4c9795ce2b845f78d3d17a20d3464b849896932cdc29e8a9516920aa40c64b39982e1e525a3c64b15422cd26f3cc1708c932e665c86e51062073c29885791bce2d1c59c8759042e04242778b2f0846337c0c64d9d960221ba59cc83116721d646ce877c96b72d6c1988641083e139c1748cbf16bd37de4e18df5867e1c926f9c36b0495372e4288a3b1afd33b63af8d1e9bcb087c14e8b249bc7127c42686c50e1937ae5578ab1166a35e46f0c6a718872f141b087a6994f30940764da38522368a6b6c7470f6a0ebc6b64d1d8042335e1518b2d82c234260f78cdd99ba02c41988d0905622cb42228cd70b1532ae65588309bd30cc420f4cb9906232e45a64ccb8cee2d860408d418a362db62678d958c46344e68983c31b292d8e09e8b4f969e2d8c6238b6c99af311c1744b4f997e2d8a689c03b0dca0e1c6894c87990e1b942988a93050d2d2e5a58b4e990f321c5a7ca910319344e5aa8286968f31dc14349db93b6344c5a349db951e0a1a59fcb3f1697368c2298b4a968f321c59fca8d03192c8e59f8b229b53369c6d4853c9b4f369c5a389db13a5369e4eb8d5112b1379e54a828696ab2a545aa4d519aa2379c05f88b50689379e6f388230fe602fa6f3c001119e0d126a8cd511bce00042d983449bcf208c18c80be9aa302fc0ae83449a2f305c15388a29bbf16bc11d87b71a0f28e460a8a2911ba2e9c2b14b3798ee085c5498a8f0cc225e44528b3712b12c964318b250562341c2738a9516aa1b9401d8623099e146c040867718ee085c5598b0d0ade0b446ef82e905b223c468b84570c2e25544c9870d045621343fa809707fe073c2bc8d511bce369c418875909de108c09180570b4606341548b4f12f2335c2378343025a080441889831be219ac2888335039e15e43ac84ef0846048c02b88c10e22))) (q (q (ReplayFast.packedGroup 6 0x40ae4b384c51e5631146b98bbd1d8540a60078b510d4e3bfc813cbcf155a40966ea8fef2025408e57990231977295c65d502399c633d667a8d18a0433db480fc98d1b053fe680189af1412281c5008ff9203a40127fccf7b140e28047fc501d9dae3ddc5568f72a037302403285071ca93fb652a8a4f1fda3db27fcced5168a2ab467550199412281c7fb901914022ab45a08ab514123de47fb8ff8a03340146205017839e34542bc9015998a3f9a809cbcf1c9140465008b41200628245038f7319022cdc8028cd919d615e4662500f998633647ff4fbb955a2fe45fa8bd5179e3754724893505c63eec3e68ed0a01b400c5038a0114261abc6378d0b001e1f8c7398b3515322a7c3098f731d9a2d14805caa5154e3752804ca7914ee401e6b98d2b160e3122802ca911ff12a2e5a78d2d1986281c5008c511fee32dc63e8d7516ba3f967f28cea9b47368c54586450cc20522545ca8b13a5400e6ec877d1ada330c800cb5d1fff15e46964ffd941228045ae8c4f0af2371c6968b2b19861df44d74ffb979e2a8c5a18d850d5e16147e64ff9990a313a7fbcc51140e28047438ff59fc63dd27f9cbed1f193fc65568f731dae2f3c6ea8e491fdf24d47dd4fed829628cc4544feb908e39fa7f4cbed046e08bc7c68c531b313f9e5038a0116913f967bd8fe3955a32027f0ca0b1412354436481f3187d33d653c8a77098a33d27efcfdf1412281c5008f7b19d62adc55a8aad13a632046424fdf941228046288b411fbb2ac45578c8513a53f6e3be8a071ee63a145048da31b8e31446278cea9fb32a843418b349a0b30845ea8d049647014c242888912b21914129879d0d662c8a687cc1517aa343a64eca591842327261fc053187d2dae6088b6a9faf160c6068a471afe35a43f24d8d982a36326becc151af93a0e0298485111225641c88e829fab014c24288890c8a01045914db998222fac6dc4d8597e636127e9cbb918360dcc2ae4d83987229bc6c14c7b93d231ea717c33f136638ba72cca0f09f60a5472c4e219712186c023866c970f2e1c2b986a11c413f465c48573073219b2737c78508fe39ba7e7c7850e6e39027e6ca0f0f0a210472c4fcb970e06547104fc98f5a39ba7e3c63f1cdd3f1650785111cb13f0e50787651cb13f0650780d91cb13efe50784431cb137be5db8dee9b931c544f78dc898eb30545fa8aa117aa303432f848d109631d413d4c9f9452290464f4fbd954e303c15d4fbb954e303c07d4fb9954e303c3104fb7987605ba7dacc1f15c6091a7d9ca29182a1b3a7d8ca29182a266a7d7cc1d018933ce52a8cf29a9f29546a74fad949e30c44004fab949e30c41934fa9986629442524fa798622ba42bf49f5981e27d44154fa59772306c3654fa39772306c02a4fa19772306c1d64f9f945230544cd4f9d945230542b14f9b9772306c0fa4f999772306c2ae4f97987623127cacaa7181e118a7c9cacf18261b4a7c8cae3183e16c27c7cc3706b53e365ea8c15103d326660a8c989f1730545ea827a9f1330545ea84f09f0f30c4574814698472b946118aef0e8127e65728c2315de09a2614cc2913f225927c2c053090a22243308e82979b27cc3c283751799374e60a8dd297ff30745708bfe97fb30745708bfc9f0728dc3f087049c172964090889b1c153e0652c833f041a382a7bfca590f0a1b8c7054f7d94b204ec7054b639062068c5b185ed0d5132a64188ca9034537664188b631bb1331e19b8cc7075e12fa5b2c33716ca02e42b04ceb831a33ac2ec4c41988206326b6cd6d03193dee0c682a906413de60c6845309ad3dde13987450b7e11ba5a2c2730e8a1cac5a24b2b84e616fc0844d579aae0ae2659c385006e1d9c4084de9870a0ba46598de89abf0e1401b8cb30d3932d665a8384997732ec1c24b6185d2127c5b089550099336e174803719b6107a684c2e9088a37a2544ca8905d1332e66582d905d12db609b820b16da22ec0714d419a8208ac09b4ce9826e34246744b2d965a182c1054d49841635245b64cd7850e1b8466b836b1abd347614380671a3a234c07e4cab850e1d545958caa99b30a1c66c80fc9eeb176407586969ee700ac2ec4d739ae6024a66eccdd0aae127a7b8c6c5093d37ce370806719ae37ca7b7c6e100ce344c4d383fe9edb1b844d380969b2b365418d86e09a03019c6808d129653218c3c78b290a89338e67188629ed700dc222869c9a6b00dc4218810969f2d3c69a4a358dea15c451a4f698dea25fc3ee4b758dea111c5ba4f678dea0f027b2c6f507a53d8e37a898e9ec31bd43db4b9f8ace0d545cf4f5f8ace199c3ee4f5d8ace03745ba4f5b8ace07fa7acc56713013d5e2b386729eab159c1224b0d82421efc5864d29824234a256ec12108b22b727a9c1210c613d4609088b69e9f04842dc4f4d824219a27a5c47501e62b725e2c4750e7e2f127a4c47501ad3d1e23a85949e8b11d44054f4388ea0d9a7a0c47500653cfe23a82fc9e7b11d42024f3b88ea102a5f2c33f00da2f9279cc33f01562f1279bc33f061d3cd619f82269e670cfc4034f31867e0922797c33f013d3cb605a83970fb9373e05a82d31b9d3cae05a895a9e5302d43244f27816a1e7a792c0b503e13c8e49187c71c853c86491889514692eee491849b17753c7e49182189e3b248c4ba4f1b924604a278cc9230c8d) (ReplayFast.packedGroup 6 0x347c7b650e7882643965e18ebea1c72ddc4f88eb0a1c32ecc0968a3914c9437e5bc81f2a1bb2e4c75850db96162c246ab90d9a1a2313280acb3718a22a5486a50d7a1ae2ae480a8a88a1af2cdc6288a951a5a330c86acceb13f64172869cd2b1ae6434653a8c48a19f26bc7bb8ed7219b27ec7b950cb947237fa864ca3b10a23e82863cc49188943166598ce11a42259c5248fa2a1872b945708b010f4143066de87b31f4542fe3608caca17b03fc70c4cff99fe3e2a85dd097197633d485a50b999c2348436a8a471c4d42de62686fd164d42d65598d2119c234b46998ca58af22a2465281cea167330c7bd50b1952a2ab459b8c5119d634b46614c8b940a280c5498c8b1d06074470c50af95ca2b8458087b90f4142b65498c772157371c4e889d513ae3f52854c88f2149429e7bd8d2d1985357e5788d5ea14b339479e8ae315c235bc851ce47058a2f2a850cb67074e2d546a08dfd205b40b4544509f947a03fc70c509d8b1e2c92659c58b212e2bc4659509b948a0fe47145099966e37c454a8cc316623dec52283f91bfe3b5a84bcb551b6a332c6d9902ca12b2b9c5708c071cb5424e2758ea4a1233f344e28e7099772bc465d508f94ae32d2846c83d175e3e8c845ce7b21133d543d95087846e3e22842d019196e2d8c6498cc30af22d747ef5083956e2ad47655081a00626bc5048a0714023f747b98ab7156a2ab44e98f77190941fe5bd8e5ea0fb35ac2c5507b988e162a83cca451492277459850778daa28f475c87871c2d41d672c905ca0e726c471f4fad95622abc5e24fdd9dae3f745a2501f947e407a59dca01140e33ac5a0506997422fbc5f589dd16c6417e51d905b86e63e6a4eecb4f1a593f1e5f987d515b62cd40078c6f1f162bec62f8b1111563f1a7f1cab91e1539065c4833f04be39025a5cb091d192cfe6f88b3f16963b2a6f0ccb716ca37c459f8b4b17e61f546be8b35159e37827c1ce871f0640146288ed71eea24447f14f839ef2310476a8aad12222d02835cd011b66190454483a71972334c6674b7199d62d02689cb711a25418e4ed8d151b5232ac831904b190e32144e9506f860e2ce2838cd5b16713a065e18e809fef2ebc71e50639b522ee465c8c8718a2418c4b382dd090e1ecc79584c51a423d846cf8ee116de31f465b8e871fee3de47fa8ccb19c23494544907113fa27ec4f48f7518f641bc4f4903119c234640b68cef206641ac53988af188941ae83585c9115e3112835cee5173a3b9c4578c44a0df41bc63e8cb713d227f45b78ff51b522df474185331cc541be772906f208241ac4f489fd1b6633845418f831862309c567830d20663eac680905913ba3b5a7c1cf8314be398c7ae905aa0d7398c299878720d61b22838cc5118fa32dc7fa8e8719022ab47ba907112ce047c24382dd1ec2367c3d98f5520be2ec461e8c7d196e31447438c81155a3dd45018bf91b662dbc7bc8ff7199640c46908d19159a2b447fa8f5b1dc23d942628da9146628ac4f989eb13ce3654741885101fe41b482090691dda2c1c69183770aa206d2834cc4520562ef48348ed716761abc7678b01208633ba59dcbf3159e2cec7c48977186a340472e844b1f5941c616e8d9f01fe398a831d06318a231f465b8ff51f462e445c99071196e3fd47fb8e87155a32044f48bb901ea039c4658e630d8e26547908ee5150629ea838c8511ee9418e7d08ff518fa32da82dc5331d0541be731871b20c32eb47ce50598f4a2fcc4bb8f8d1946342c24487e3132e2b246a649dd9eaa2ebc73d8e631c7a277440e8f5d0d91417e63e8cb718a23a1c6408aad1eea3de47fb8ccb206234647fa84c51ae6417c6288c7d196e3de47fb8ccb2062348468c84c51ae63a1c6408bf91b662b4c5668b9517422e945d68baf1952410476b8bcf20b2311453a8d2320c23b9c8378c31179e104c6ca906320b541be6a08c031da2100458e8ad8a0bf32046d990311a4203fc5fc8e6314062b345688b6f1dda36a451589f313d6279c6ca8e8310a20ddc0da8a61131a36c4677904120be374a836c17d1f3941ae5c28dc2a0bf2c0482f50699dc203fc8338e6316f627ac7d650679406398c73d89e703123a0a832cacf127e1abc7c68f89058a2f22831caa31f9941865fc8acd15a228dc5368a7319de36546e98aa320bf31bc74b50599a4233842628a7d2062346482c9032a0bb3dec640505b880219ec56c50599ae6087c6224ff59d0e314421f83d11fe9415e73188cb1f41415621f83d120a1414e0be8ea8a0a33dcc64050499ef64122827cc411ef227ec5a05049968a412476a504d9d0a26bc7b989fb1655412e4e889d51f0941264fd8cea999736d46658db3208f3a2465c504590c23f2a821c98d0cae388a5ddc5c91775410663e8b64a07f27bc5c08ea496b719045ad8c471a4940f66d98d491b2a07046804e9b810a39d256ccad3159e03c46f34ac397e22b0c58a8ad9146e2ba48178c3115a62b3433585ff1e163a6c5d1903d19c240ca6a9c4c51aa540f66908ebf189930a681790331aaa311c5444d5595e6357e52b8d5e9d033a046aa8427185140e680c8cf520722cc281dcce118fa34845b29039825a341a81bce87206b31f465b50059b4e40144e889d51f0940ce579858b1967295c659503195e632ea817cdb5199636cc5ac902d9d12405a65dcce31975)) (q (ReplayFast.packedGroup 6 0x457665b8c5f199239cc6dc87d522ba324a89ac9f1226945ae8568a3d22b52e664f88a3b149a259c2e48a731d622e645c98eb901ea3e628add0ed2159464e6af8d3319c22cdc54a919322b6357c6998cbf16ce0e9c6698ce11a42259c1008b55166e2a545728ae122d6357c6998ce11bca2c9c8af9187165145ae6f2915f22c22c9c594907513ba35d466181cf1ef63a247b682e10ebe33b48b58256a3274174661916d231e27728c8c8af122a43628c7cd3319c234844b38d57147644647d08b2701ce0a746244b6996d22cd28c6c2371af9462e51d87d5198e2eb4830808f1f3146266f68f88a2d72a7c72c8b8317a62f3c6fe8ed7053645aa8c3ca6f1a6633846908821147e410a8c2c71522c5460e5e08a6f08263afa8c0c8f31c6145fe6998b29147e32fc5b383a719a633846908821204143f6410812d195a09047d950699a6632fc5b383a719a6338469088212042333a8bbc74922f71e941788d78a2cf28b48a6c08502d6317c73a515b9abe34cc6708d2112ce43dc4d78b37152a456c8a68d331abe456c6708d210daa43dc4d791671abe456c6998ce11a42259c6f2915f164e2ca48b0907513b9459e59590ad13d6459c5948a4b02da389a8a6d14d1a663384690896722f645848bb517ba2de2ab46998ce11a42259c87b8b371dae3dcc8b090c913b9453682e8b2b215a459c594916d13ba45347bb8a3d1a6634b42bc81cf197e2d9c1d38cd319c234844b3911922f62c9c66782cf20d145b68b68d56a0d334cc6708d2112ce376488c90691f462c9c5d690fd198d45f64258e4ea2f70c3451e8d3319c234844b386d522c63e8451988cb1c3d45e651e8e891a6632fc5b383a719a6338469088210daa309c44787e9199e34bc3c986c11c3e28cc4b88caca2ef44fc4ee51759d12309c3f48d2f22e71e4c70c51719a6633846908821197e2d9c1d38c270fd234bc3608971191d45be6998cbf16ce0e9c6698d2d0af2073c7b6875f15462b945708bcf215e3efc5948f3b147e33b40ed8c27146e458a8b6c3d9096643628b5cbb71c7945a67cc88cb1cc54536524914ca2cf34cc6708d2112ce260c3ef89dd164e291c88c51639a66338469088211c5629847144c8b94de34cc6708d21104238ac5308e28a2ab041c73e50759492446284fcd6b08263afa857caa30ebe42bc8b2cf3b1f7d456e6998cbf16ce0e9c6698ce11a42259c36a8b3718a22d5454a8ae515c2330c7bd905d1d0a2ab48568ceb22b6432451e80ff22ca304484f911d184e30bc8af8b29061a41d43af8d1f1e1e333c8b09154a0eb2d547b681cf22c235d28b2ca9519863dec74290ad1a66456c51e8ce11a42259c59b8c5120ba2ab467590c910421b5465f8b67074e2b945708ed7179e457c594916515461d7c83a825719da076c613888f0fd228dc64591631a01459665f8b67074e334c5aa8f6d039e45846ba51639c3634ba8b0c3d909662c928adccc3152a2cdc8ad905ca2bf22bc48a8b24a2bb341c598515b99862a5459b8c51155a33ac6708d210daa27ac8acca3d22af03fc7315155839e35d28a9c51922a31e94727514f9a5a15e40e78e891b662a245848b0b218d44e65fa9138a29b2ebc7d15047a05a34bc823514b8b9235aa8a4c07702aa0bfc869511b940a280c67f8dab16f2446a8a3d0db220d45165028a03223e07cc5bc8ff6a1632cdc54a8ce121f234846d989671d12073c2bc8d2d2162330c6e591439ef63b5a816c641074e2d546a48d2f205945065828b24945b2b8c5728085145944fe51d8baf1f4536765508ae515c2192c6ce513d82aa3b4a89dc6d5147a27a47318967147a232c7d05139909634ea89bca3d166e2a547bd8b491dae03fc88e8d2119c232ca88eca0514061b54100911d1cc544d65bf87391d6144ce2998d8ea26319041d38ae315ca36cc6978a8915d639f433f8c24a2532acc894512f9ad2432286bcb55166e2d3c6ba8a8b039e3a246d98a891566435a896d0f9220a34b2895d0f7135e2a547428b2b1ef62acc5568cc31ee644a6503910699ff2ecc71e4d3b99fe34ea893c23716c544966fb8e60a2472de4890c9ef2125447e0c48daaa23b36ac4f3911b831207ca88ccbb11f45445e55c9107951234b4882cdb3222a15e2888cb7714022a246d989fd18ee2a4c6e389e9184e30bc6708d2122223ac48358c311e1e441c8825111947a444288ace89039d444e61885071d622dfc6a050b3952a3a1469690b2a20737c45718ae11c96391c4bb8c35220544464f486d513fe27f454983691cc614cc7418b7d1d49443e66781cea1bb259c52389e921ba3e8a886cc310a0e3ac45bf8dfc9e1f2b8c5708f0ea2173384690896713fa2cdc5498c771d0a3b5c6e38baf148e3e8a884c62d18ce39f2693cd2717c53c3e12b8f0f0145441e6708c47184e30bc5738ae102da08d45948d5f21f241ac852885d17c6350414d82ff164d428e56e872e9e1f3c3c67b90a31c9544165728ae11a3e3652881cb31175a3e7a880c6d5148e27ac07f8e62a1d32b9457090e8a1ff3c645d78fa2a1fb212c87dc9771c9d43e66238cbf151143de54a8dd91ad943d674490f3951236ca516c5d31cfd393e5718ae119fe393a70dc6c11c55386670c8a2d1c3543c684b8cbb1a4233d46708d2d1a6615e40e78e891b662a24877cb091616354a876c9e91c4d43ae2e490e2a1d3) (q (ReplayFast.packedGroup 6 0x454e5f99152a3cf466486b8a3b23d240546618641074e334c8088b3721ee259c8f38f7319022e648a780e71f41444e5748a892225479e8cc90d712ce43228f4d097197634648cc90d723d22acc8798aa3155a2cdc6288a9515ca2b848f38c27216a309c8cc8ab321e62a8c55690f7166e2b945708967238e2ab48cc8b3718a22a5462591471986432467551c799c232cc3af8ced04ae39645e791c5198644a47b9913f1dad42d62628d2119ea42d46708cc319663dec675875f19da432412b87b31cb23d6c5e98bcf21423b5c5d78de51ae62f0414d8db6a3cf425c65d8d192332435c8f491e7156643cc5518a3b155a2cdc6288a95238e425c65d8d19141e2acc4b391cf169233846f28cb2a38f13146908cf5216a33846618cb31ef633ac6f2875f219235cc16e87b31eca3d548d882571cb22e0c5e98bcf2142471c76b51b1956643cc3af8aa315ca2b8467681db111e1fa451b91c9205a1b044b88caca39f259c8cc8c4b228e330c8e74b49947646648648fa316922ec46619009220d479e51d91e7196633848d88d2112ce4462879c641074e334c5aa8f6d1b2a405c87951b199c22ca48d88b26a3d3466486b8a9523d2478c54f91c3184e1c548e490c52332435c8f491e323861c548e48ab310aa40b46138c391bca2a7c54a8ae315ea2b945708af1010a39d4353800f18ce33dc79a8e7d01d237ac723865f1cd9431665990c520ea0bc431a8deaa163259c7d18fa1172a2ec40738ebf200d470e8f48a6f212e32ec68c8a49155a2cdc6288a9523aa13146908cf5216a33846618cb319d637948648d7305ba3d9482151db8736339a83acce11a422c9c4b39074a3c7466486b91e9149229bc507912b212e32ec85689eb02da478c2628d2119c232cc68c8de51ae6476c5d886c71e3247828f4caad1566466459b8c51152a47a48e190b1228a06b42878cb319c244b45948d211aae330c8d891cb12ce33ac59390a117622f047d28ebf08a236828e1d199141e44ac85691c3148e33848f38cb2a3d34664507912b155a2acc59b8c51152a47a45178a47217128be8569145196633848968b291a42355c66191b12396259c6758b27214244645d88bc1145e3e94228909f189147a68cc8a0f225642c451d90b9215945165518aad1566466484b8cbb166e31446f88cb7152a37948af91e705c233bc5208d2118962c9c10089671512451c5d88db319862cc47d28e891ef633ac0de81cf0af2324c5f482371b0a35f476b865f228a4722858ca3b23ce32cc67090b1165142e64f591e7217232ca8f3d097197637948af8cef1a422c9c4b38bb11f4547963ea8ffaa3c7292436a89671042387c7d085ad1c5543168cc8b37152a43128f0ca491f45431665990c5225a2ebc8a151df8eda23cc70251dd8cbe35e28edc16d13d6389a8eccae315c2223c8ebc7a51c954756524896710423e840b98e2aa3a707f405d902d239247463608d82a39f2ab459b8c51152a43246754d0da02634345a151cda25233aa8e5cbd3121a2a8c8b28c5ca39319041d38cd316aa333c80b906aa38f0a6c7fb514587ae45128e2cb3718a22a547bd8ceb1b963b5a8a9c97722a5470e5568a95166e31446259199228e330c6758d21141e44ac88090aca32742848c98b26a38329045d68b2e95ff37c43ea8b3114822eb453250b1953e2acc8cc8c4b151236cc74481cf0af22ab454a8b3718a2451c6618ceb1a42259c5fc8df1196e42c451d919b10a22f3c5938f9917ee2e945d68c93166208dc5ea87d51b0a36246c587490d5e0c4c62d8ec91f9a3b3c6ee8afea37f355c0aa807721b146f65ee8fcca37708bc6cc51b99a66338469088211aae46e45368d6b1a6231228dcca3f1a6633846908821208546de6ab85ff0b1e436284ec5ff213946d60aa8077164946ce6998cbf15262a3c6ce864b1602095c6368613157d46c637e876f164944562bc8d2f222943b659b8a951ef6417474290eca12b17dc84a51af965642b28d6c8f3207d46ae5508d33197e2b8c572808518da39d458286a718be3a848d4cc67234f203c73f51099b2239c28cacb51202545e6732833495ff2bfc7c3519397a624348c98e5908b944366318fc2a31f3dcc742519395ce2b845e98c031cad46666998ce11abe45b48cc9193141e348465f8ae515c2463c4ee8cc3202a44348bc8aa105c2184c6368c711cea28dc62686a7138a3c2c635829d1a3e2c9c6189194a2f344346998ce11abe45b45aa918f1aea073c7449193169e42cc4ee8cc323222ca48cc90ad22f244228cbd1971aad46565de8ebea21b34cc6708d5f22da2d548c78d75039e3a248c88b292332464c65f8b67074e34845738ae113e244d48c3910d232a37f45938be3053a087c58680f6a34b29bc2e491a3977a3afa884ca0f19c2348436a8cbf16ce0e9c54a8ae315ca2b847bd90151d0a42b48b589e9010e44346978d1f020e168488451439986450a8d0cd911d3d467e62f8488a29727c451f89671f463e845c980e71d62452c62450eda15a292c0b690eca33b42b411a916aa33728ec88c51999abe34cc65f8b67074e334c6708d5716aa45b48c78d75039e3db48c88b29230e2c9c8cbc29d043e43628c8d1911aad465661791931abe34cc65f8b67074e3384690820116aa2cdc54a89dd1aea330c0e78f7b1d1237f435c81e1164e3b5c5db8b771c79) (ReplayFast.packedGroup 6 0x39d451b86a7138a3c2c6358d1f18620a7481590b11f4613145d88d72a33732cc6708d211aae259c8cd913f1f463e845938ed717422e945d68c1901ce324c5988c490f9603c411b8e61049a342c6c4913b215945f64f4919921ae28ec36a89671f42232c731515ba24e2ae47d28a012332479c87990d71476425c65d8ae315ca2b848ad8613154243ac1708c6d18e239d451b86a7138a319c7858c6b14fe11ac68f8e7d1862141c81690a121ca33bc3608e2b0bf6244c8a28d44a2b746648f49127157232947d28a0121ae28ec5dc90ad22b627a433c86c7132a467478c8fa3229e3e828a2cbc31dcd439669090e51899453e5c880e701ea370c5418d44a24f3e944fd8a01212e32ec68c919921ae28ec8f48bb921ee40547b98cc31d0a44b48788cb312ce449c85689e91f463e8486e8b9101ce03d475c8a83229d449e84b8cbb1a32330c8788967233237648f390f321ae28ec59b8aa105c244fc7d18ed717422e945d68cc70faa449c6be4fa5a12e32ec68c919923d22cdc54a905d198644b48e08fa51965462e3ea8d8a9c3f38ac5198e1e9f4b2cdc8f48a9520ba330c878896721ee26bc595919923ce43cc84b8cbb15ca2b847d28c27231645148c58dd91f4a2cdc8f48a9520ba330c87889672332435c51d90f7135e425c65d913f1f463ddc5d08bb1175a331c88b9009059e1f7c677830d239225dc8be5145a15a184c8758aa12289462e59b91e9152a417466190f112ce43dc640919921ae43247b950f38c820e9c6698f6d197243ca7d2cb3723d22a5482e8cc321e2259c87b89af165632048f39199212e32ec5728ae11f4a2ae4879918b166e47a454a905d2332330c87889670daa435c51d8fa1119638628c5d0ad0c2643ac55082e1228b31c46778e75228a3f8c3534e0d8f261b047064fa5998643c44b3919921ae43dc8648f72a33b1b1c4ca8f19233a3b92880cb3917b6375288cca09222d479e84b8cbb1a3247a48cc90d7166e2a545718ae523ce309c88c8d2121e233846618cb31ef6417480a8e8513e22ae488091191a42338465990971976470c68c510199de29bc524885502da1c5481690ad2392249c0838e7d02d6317c54a8cc31ef62ee459b8df11ce60bc432f8ed7166244fc51482dd146a3d840e39060a1db3c647595119a332479c88c8715239205b442a90d7149229bc4b38c27212e32ec68c90ed198644b4659910114023e8c7d08fa501ce453a880c96723d2466487b89af166e2b8c5728c81165642b48808ab9205a376449381071cfa05ac62f918aa1db46648f391190e2a472442a90d714921b5461391e9166e2a547bd905d202a43b455c90b7205a249c8a5913523322ae4850812d166e2b8c5728107073639f46738233186233dc87191031dad452e6598ce12296355a8cecb931f452e668708f76a317259c09691e92332435c87b89af166e39cc8c5865f1eee43846635101a332435c87b90c91ee544668f39097197634648cc9119198644b48e08cb319de44048cc8cc31402435c51d89671732453c0738fa0a233466486b8a3b12ce04b436a91e7184e47a459b8a951fce3dec82e90151d0a44d455c90b721422a2488c90ad233a03bc8e4902d23aa32cc670910b1a26466c8818b271b420b52880cc2723d22cdc64090f7135e2cac88090ad21722ae48cc90d70c26427c6ec90f7135e2cdc5d68baf198e3ddc3ea8e73122a22bc8d0509f92ce28ec7d150b9a332435c4b390f721923dca880d199184e03bc8808ab9145e40b2880d0f723d22cdc640919921ae44047b94a2f820e2ae45718ae50b4239f438988af122a3b4a6d0cc5b1bb9475655c9199226a42841cd810719ce30c486e51e7a12e32ec68c91e92332435c59b8a9523ce47548788cc320ba27c484b8cbb1a32292453791cb1b420b747b2898d1c5536864f884c5149247847d08b9301ce3acc69185c9160e31127d2c5c913e22e545c98bbb97763aca8e5ca4917723c6478f91e11f4238ac5c8885b1e4145168cc91e921ae292487b89af166e451423586131cea1a9c0288e6514921f2c5b18ba51f4545167bb8baf1f4541d65d78f98a3ab47548f350b7957242da8ead19921ae29bc8ea51e7a12e32ec8f38d2119c233bc65990971976470c68c50c58e722dfc77251c3922a22bc6a950b79fce441a875c2e115422b94570861318e239d435389151fc5479e8f39097197634648cc90eb223244b465991c119de466455c90b6a1d7466486b8a3b23d2479c55c8ca50daa42b44f58e26a16f34b42bc81cf1d1236cc5448a7714f2457648a88af218d475e5718ae123ad47066259146a233466486b8a3b1572259c09691e9166e2a546618f7b20ba27c489a90a122322ae48cc8cc31fce2a246d98e89039e15e489a90a1152a3dec51d8967025a425c65d8b371be2184c8e08cef0e9245744b3913ea2bb3b5c5e881e122ba24544578ea0a23332cc6708b2922322c9c85b85c921d63ac476b8b83022a377457f8bf7238542de6708967223242da8e1cb491c91478e62b8f8ca3832ae48cc8cc31fce2a246d98e89039e15e454a8f7b1be232dc59b91c1165e2cc45d88ba5175e2c9c6498ed70d721f2c3ea8ddd1b9a2d26664845ca39f28248834ca5a1ee26bc59590b3140232928e3cb37152a3dec82e8e8522d5479e84b8cbb23ce34628add0ad148e456a85ac7d51af9))))) (q (q (q (ReplayFast.packedGroup 6 0x3c3c6778855208e1c548e48c271786197c74680091b2247b2746d199226e47bc80a8cc32382425c65d8f0f19de1c548e48fa517862fb4613865f1a76212c42a90471bd634648788d991ae212cc8698e8d010a47aa8f8d11b198d47ae6c88e72a2372ecc5228a649bd70bc43d28d6f0836317c8f6c0851ce547be7d291ef1f4a46648f68cc3225a458465951ed825a08045e18a9f226e309c8cc8b3718a237c454a8ae315c23dec675912923da46646138fa503821c548238deb17862a7c8b34deb9652458465951eda39247b484f8ed71bd600246c88ce5166a197c598911b185e391c61a90ca9bd746648e4912904022f0c7d28df11bd630bc88d91eb166137ae7d28bc323324724894812d153e37c454a8deb0cbe2cc48b08cb323362ca28f7cd2119c2458465951079566282c883509f953e3e945e78bef05e22cd48b0909d138a06947e68c631ea6427a8f6d1b51f4947ae56f8bed0cbe46866cc8d7118fd427e6b88b1310e942e684e8fa49b432fbc54f8449045e40a47384b739ec23b0289bd0971976346489b90f1198640546908ce11f4a45846594e3b94de208451f898d1c5530b65728ae1079a2c143d04f97976629141fc8f9ea3772f9c8dd51659f4a2b945708bcf17de35c45928b11162645943d04fb9953e3e945ea8bed1b3235c42248b251cea2c4463250df9b562ea419990df1c7944de8cc9137202a330c8968cb32382425c65d8f0f19de29bc80a91991986470484b8cbb19de20848894e8d8d0e157c03c85b5166e43dc8678bb7202a330c1a182011f4a46643208ae315262bd45738a8f045e3a345b18fb91f2e2ba45758cb9185a265c7448c2f1b663dc44e08b731c75442e52280911f3d44c65718ae5186e1b0482380851cfd444e51f898d1c55447651f8641074e334c05d91d32392408465c4f0f93063e928cdcbb3148a29928c9cc2f17862a7c559919907ae1db48c95137a26e3e948cd88211e1e3e928cdcce122c232ca8ead1991be2469c1788b3107f24722787d16d213a32cc5938b2914de28fc8215137a36a3e92881c0990dd6046471651a78faa36242898e70a14b2ed438f8f9ea19b2a54742912b219a3dec5009117198544466b881551aa532965be84eb16ea3ad2893c6c71e3e26347154ff19fd23fc28f4d1e91c8d411e32083a7208d473e55991ce97873e948cc8b37152a2f0c613912715722ab465290ad222246648938ab9155a32948568bc3184e3e9484b8cbb15ca2b848528fa5212e32ec0b691c6a14b43cc852919921e6309c5728ae100121a7c79d8df9234e347a852cd6522da260c1ec84b319de3f8c74f830d0c5a472468f8925214944466598ce1225a348466182011ef641744f4911119c23e940b691bf165144460b29111233243cc59b8aad152a44b4661905d19c2348455c8fa515ca2b8400483351e76347c6188eb1173a2dfc85085f71fc6313403b8ebf14da2ca2888cd651b323b5c5d08b77222238f2893cbc3184e46645728ae1219a42b48939103196632fc670912d198640545078aa3226e440c6598ce1237e3e9289bcb2902da0c348e4913b1a3e095c72c8bcf226e30bc787513b98620f344868c4d214229b48725103a12e32ec68c8fa52206449c8cc90cd215a2f0c6138fa50c820e9c669909719762b9457086d52276475489d9199219a42b45e19097197605b48cd8cef2382330a8cdc6d5166e314454a919b19d547566739011202a330c8e08cef061a021c8e4866b07b212cc8ea8a3d184e43dc59b89e906da32047b9911d21c6157c74f8ae915d6265a8ead1d52226347c3168f3b18ce44c47448cb91d3d475687b8b37190245647b95103a1e2330c8b09014a1c72b8c57a8ae115e233947a38e471ade0b147364ce7a2c23e9289dc9831f49449e8cc90cd215a2f0c59b8c51152a43cc4f591272332433485690f302da3e9484b91c71975449e6598ce1225a330c675912722b1471e8b6898319dd2f0e84b8cbb1a323e945e186d51a4233846e78cb297872f0c8cc8ab9155a329485691c7198644648f38a3d2275452e77b909719761ee43f4888f19de40b48e487930d8215dc707518f89663b4a6e7c3d90966354a5e1d199166e314454a90cd215a28f45e18fa5212e32ec68c8dcf233243348568a3d1f4a43dc59b86d5231e458464090bd1ee5373e8788cc322c240525e1ccb319c244b46908cc30daa42f46755147986a3e2a8d3cc27155a2ae47d29199212e32ec21d8ed300ee469c816808719de348462591471986466459b8a951fce41744f49112a34f2b8c57285a1234d45f65009116a277389c4f381f30a6638628adcac71a99479e5059116a23b27ec87b89af166e30bc3d2911d1eed466e8cc90cd215a27ac8ac51278daa3482866d0f71d0a433489551e999ca00228edd1db1bf945ae5278a5504352e3e5c88b8f1d71463e87b89fb231e45aa7d2cfa51402466486b8a3b23d237c465b8b37152a449c55c9117194a2a246618db31ef63a240e78579233646648f491271572329484b8cbb1a32479c87990d714762b94570915b184e44ec8ad8c271f4a46648938ab9212e32ec68c91e721e62b8c5728ae113d245f42628d2117863e948be90971976470c68c4bc399de021c81681070b4239f43898c6b1a3e30c4283843b214231145bf8bc314da373c761513ba15a184c5508c6d18e2) (ReplayFast.packedGroup 6 0x2acc57390a11f2635142bb9102a24f33ac661912d1a3243c436a8e170f26411c3688cb2a13f427c51e89eb212e32ec64486d51a4233bc5379126a13f33ac66191c11a3233bc8788a6f12e21b544108cad1f97132470b4a7194e23f2a573cae715c2033c0f08be29e1f357c699919119c13e4e4798a7308260f525a4cae715c207847248b4917c544d65f78a9f0faa36847f48d992052002468591a6a333466489a91c91f263c3c84f91ef1bb22ab45e19097197634647d290f7135e2cdc56b90f1216e45f40968f771f72446c6634ad7a3de2f0c3099199226a47247c98f0f15ae29bc84f8aad166e37c454a8ae315ca330c7bd905d1dae29344f88cff1ce6197c5988a3f17662fc40048df918c213146908ce1006a339c42a904722aa32ca5f8cdf11786466489a91c91f4a427c8f7861319fe39cc32f8b3114523c3c51f8ab919863f9c5448db31d12073c2bc8ad7166e2ab454a905d13e229347c98f7b1dae29bc84b8cbb1a3232dc6348bf117ce438464984c51a0e35cc0928f290122370c2c38f969f73184c5f6865f18d231547394c61945204b475c81c71f393e5e15a8e2299ff47bc55c919919863f9c5448db31d12073c2bc8b37155a2a5482e8f931ef63b5c5bb913523923c3c61c909f1f4a37c465b8ae315ea2b84578800f034a33dc79a8c6318d22fb45f88be7166239b46498e47185e33fc4668f171a0d44d67d291ef1bb2466489a90b71e1e2cdc7c98aad21ee26bc8be8f77212e32ec68c90f1025a3e5c6638bed104225c456b871514de427c5e18c69001237e451f9131195944d67878b371f262a546618f7b1dae2b5c89a8d2119c225c426291ef1f4a2ab482e89f1149a1c545378df1147e339c6348bed166231847148a29056a370c4894ce79e1e28fc59b91ef155a2a5482e8f931ef63b5c5bb8ad713e229bc84f8bc3212e32ec68c8fa5233200246fc9131195a244c77285c9196612cc6224f939e1e2b5c537909f23de37645568fa51786425c65d8d19233228fc3098d651e0200244f98d911bf239cc89887d505e2472438a8c6121e242dc4b890fd198d318651f8b371be22a546618b3120ba28a41fc8a4d195a244c03a8dc31b7a071c7d94f018c26359462a8e7495af427c8f78ab91f4a2f0c8cc8af521e605943098aa118da39d456b8b050d4e27146c88ed31e0233046308bed17ce2c647c9858c9e1f3e9484b8cbb1e1e33846738b289e1f32cc787898319dd427e613909f1f722f0c8cc90f305c21a0c823848d2392474e3608cb319c234844108971191d3ee65e191991f72472484f80bb1872309c8f78ab91966338469088211786466405d83b1196640b459486c114de28fc7154d6397de35946b18d589f733ee484f909719763464878882112e229bc6138a3f131a32b288ec2e122393ee684f8a3f166e47bc5568a95198641747bd8fb91dae2ddc55c919913e23e945e190971976346489a84c51a42338465991d312263b942e484b3188944d68f78fa502ca2cdc5568a95198641745bb89fd13fe2ae48cc8fe7151236cc74481cf0af227c46108c391be232dc57a8ae715c22bc4100812d226a3ac47cb90a118622cc45f68c6900121a7c4e18d0b1e8e316c6fa8be3185e36ac86f8c0f192608dc8438e61025637b27dcd09f147e3e945f78b3723de2ab454a8cc320ba27c46108c3915722f0c84b8cbb1a3246646f88af515e23594004869f1a163d1c62d8fb9098a34846708cb323a6244c03a90c51b7a42846ee8ded1ae645948528b309f733e948f78d650d3e316c0048f471a16427c51f8bef166e2ab454a8cc320ba27c45268c2114de30e46138ab9178646646f88af515e2208489a90a11bba37b48b28b3114520fe475c9099856a32b28b2c7d51f15427e5e191f11e1e339c5944f0f9f4a45b46594ce7a37e3e928f8d097197633846778749196547be5e1919923de43cc55090971976346487b8b37226e47c48cc8bc323de43cc89b8aa1166e31446f88a9519ce32cc6238ce121f244b46908db3198604b47448f7b19d6073c2bc8f0f1652427c5028a03152a330c7bd8d21104204b41008ab3178646648798aa11f4a37c465b8b3722ca426476b8bed1f72464c00489c321be36ac79d8df5192632546078813185a08dc73091d516c1427e8e4909f1dae42e40048d91166a197c8cd8b30a17334840968bc31be242e47dc8b271662024486551f1a02a3764661912d21e24704659812d104247c44c18fa4a3e333bc8f891c922f6433c5a58cc7006a432a5a5d19921e62a847d28a93151e2fb432f8b351b222d2c63051f19bb240547d290f7166e2a4c547897123e22d2c6308bed17de331c7cb90ce98c300248cc90f315423e945728ae11ae236642248e9f1cea2ba463051f1947e46648798aa115ca2b846c88f3b1bf239d4437913123e147560448b24a2cb28fc8cc90f315422b9457091650012364479d8d0b1bf22cd473a886f226247548f8c085146e411c3c08cac9e1f46d47d25137966e314454a8c2705c2192c341848d1966411c8e48ce1225a2ca43608d211aae330c51f874d104233ac2bb8971220632b46248a6d1ad547be8cc91ef202a330c8968cb3212e32ec68c91ef202a330c878812d233247046ec9137184e2f0c87b8b371e1e33bc38a88552392411c6f590cf23e2466489b91ef202a330c8e090971976)) (q (ReplayFast.packedGroup 6 0x277284bd0cd225a42b42c18cb322c2435a573cae7233243dc84b8cbb166e2b9457091cf233243dc59b8d3319c242ec57390f7166e314454a91af1abe44ac6998ce115ce46648c190f7135e2a547428ed91ef645bc6615183a15a10fc8c1916d1a662ca43af8aa3197e2d9c1d38cd316aa2cdc54a89dd1aea330c0e78f7b1d123b5c5e790e31f7e333c79d917121d146be7b98ceb1dae330c8b78d5ea177405466190bb1a6633848cc90f7135e27ec59590ad087e46ba85dcf731d0a320485683d1235d473e86690f3215a473c87b8b3718a22a5485d8ab321e6466459b8a95225210fc66190d71ef63b5c5e78bef22c232cc6709141236a44ec59450bb9ee633ac76b8cc3217644b48e0882119662f3c8798aa3147a425c65d875f215e3efc8718cef1e76472418691b0a39f40548678dd9198644b48e091cf1986425c65d8d1921e247048968dd921e646645728ae1087e435c6598bef18c2466421f90d7225a260c6594c6199de318441086d5147a0c346448a332225473e7b98c81142e0f4465990d717de260c6778c61212e32ec68c90f110421b5451e8971061a385c2648c8e97e30ab470b4c61a392223c259912708360b546728d3718d635c468f8ae91d3d449e3d28cc3212e32ec68c90f1025a28f45718ae123ae391c4bb8c35198e13647d9514195462b945708fcd1f7e1a7c79d8d712282076a8d7c9dd22da357a895d1991a6632fc5b383a719a633845738b55152a3db40e785791a5a330c7bd8e85215a10fc6ba916d1abd2b9e8cc8ae723de330c6458a0f22562b9c8f78cc31a6633848cc90f7235e330c6999199107a27748938d5ea35f3dcc74290ad0b06357c8b689dca25744ac89690ad0b0632cc8b090d69917466487b8b371916466487b89af13f614248d74c8b9ee63a1464091038bf242b2893d16d19c146063b6918095cf2cdc6288a9515ce4334856912715ce43348569103212e32ec59b8c51152a322c630910315ce43348568c8b13d6425c65d8bf1219a42b48cc843f22c2435a5f8d0151986470468c8cef21e2292c0b686d5191131866758cc3238233bc537816d1986425c65d8d1921e220845258e2b14c238a2893d12713d632cc67090f91a4236cc36a8e89039e15e46968cc3202a31845948a4b02da3222893cceb198644b4659503f801640fa630d199087e46d486b50e38ebe2a8c5e78fbf111e1e946f290e29917466487b8b371916466421f898321ad322e7b98ed7215e32041e8898321ad2b9e6af8ae71a66460c5948a6f02da292c8b14b2392ee18d472751839a66464467050af979e42ba573d0f7135e42b476c8d5f1a662a548568e851ef6330c6968579039e3a2488190f7135e3dcc4fd8b2b15462f3c65f8b67074e338469090af0ebe2ca47e08e591a22095c5738dfd230634cc54a90ad1d0a3dec6618d2d0af2073c7448cbf16ce0e9c87b89af1ee627ec5958bcf22062a8c8cc875f1f8234445738dfd215e2ca450f8a23140a280c613888f0fd234cc65f8b67074e334c54a90ad1d0a3dec6618d2d0af2073c66788f31d1234bc6708d210e9a02f487b89af152640fc59188991c5a38942718c8aa30730b46269183232e2c9a881d19921ee2cdc88191ef1986318488191ef1986466487b8b37224e17e42c185091abe27747b991611901449e88191ef1986466487b89af215a3a147b989fb107a2cac4ee91611abd3186866912d215a17e42c185091966435c7b991611901427e51e8c270da233fe70b8793208d47be8cc8b3718a22a547bd8ceb1d0a14248565103a1ee2cdc54a910323de440c86690ad212e32ec67f9103213e472486690ad18c244b46598a95166e31448938ceb22a62fc44c190d698c343348568b3718a22a54661901519d6466421f91b521ad33fe67f91c119de05b484b8cbb1a3243c45378821222533fe51e89eb23322cdc6288a9519864054675843f21ae45846598ce1165234840b686d519112fc684b8cbb1a3243c46ec8cc7025a327a893d12d233210fc659898321ad427e88190cd215a28f44f5909719762cdc6288a95046a427c88190cd215a08d451e89eb224e43dc84b8cbb15c62b945f88cc31a3244b487886d519fe3dcc70b8d771816278c3c990470ba639fc3898c5b18c2425c65d8d1921e244b48cc8b3707a232cc6408ae71566473c85091ad03e5318686b898319652fc688190cd215a466459b8c51152a4054675843f236a435a67fc9eb046a322288dc82112ce38ac15a8173171e3e6a56bcc2f1bfa2f0472e4fa59a5e3c3e3c98e16a20734cc67091031e1e357a881cb29230e2c9c8cb8d5e97872ed45934f0f9a6646446705127a1ee2cdc54a91271e1e34cc6708b291abe461c8cb8b26a24f433485691ef13d6309c84b8cbb166e314454a912723922f0c51e89eb184e466484b8cbb143e440c68c8fa5233232cc21f916121ad3e9680a8cc321e21b5470b4bc399d6330c8e08d1921e22f0c66190971976346487886d5147a309c02c90470f26385a5e1ce3b19dd47be8678ed71ef63dcc8948cc2a20727ac51e9199143e309c6708d210daa385a893ca3d13d6309c84b8cbb166e314454a909f147a27ac613909719762cdc6288a95224e28f44f58c272332425c65d8a07087e322486b86d50cf226545f78d211dee3b746708cb31a321b448789111208e330c34f901518b6) (ReplayFast.packedGroup 6 0x3d8e5b28bed241635043b68d8104020fdc2d78eef1ec6298a844d00518a231f465b8f7519162a8c5fc8b79212e332c8188acd15a232e45449089200a314463e8cb71eea2a8c5bc8acf091a48348028c5118fa32dc7ba8b79159e30449018ca9240a40a4820520d995628ec6e5885105ba3d848fc8c7d195229945b2865f17d235f2844d06b211240146288c7d196e3dd45bc9097199640c46089203195213a43bd91fd205208041fb85af16ca3bbc7b18bed14c63462844ccab1b9642244b383d70eda13146908d4119c22f4c48690331a3235cc72c8e8d053a3a82905caa317f22b345688bd3121a466c72c8e8d1ae23a82904c66b1ae540ee8ea8aa3212e332c8188acf091a4814820903b1a0e40cc0968dcf1a3138ce6088baf175232ac9018ca894c700b459985c114d2298c6918d710d3e47ec7198d40a40f2b3c6be520597da197c6be520395a62b3c1178be72376270c7988df51bce2ce404a8fbca40336a464389db235a42ec4e9519fa33e265a8ffce3d1cf623fc4fa4e5b9caa20a472d51fd975213a473d4fd781fe21447eb4e338eda0ce471951fb95462f4c4868fcca0532ecc68384e91e2e233473d51f9907a13a48455089975e372c8448d80a1172ebc8458f989f9f04b47cf50afa15e3f3c68a91f69f9f42bc8a08fcf190e276c6d78d151b5247e44e98fd51a2a32e464591d51d4632ac8148ba117e62fac8208a3b23d632a41b98f9aa05328ec8028c5120521f548208bad18fa32dc7ba885123d63e6a814ca3b17f22b445668bcf1d1a2a8c5ac902919ce2cd417091fb18de47f45d6906b22e240ba8fed1a7208147ee5518bf91f821bcc74b51f99a2a36a464389db235a42ec4e94dbb975a28e46838dbb1fa547de4fd919318fa401465b8f7518a147d655082e1166947ce50190b8a3d70b747b08c9e9fab371c4e889d51fa9339e2468b34a0532a8c5e78bf915a62b3457986a7138a003c8148d5b1e163f34768867b15b2339a884d1090011382e58185e71c15450668a9141200a40dc76b5141a2823b527e7d0af1f9e464c68a89fb200a31447ba8c7d196d3f3e65c8c8b1f9e34547518d151b52321c4ed91ad2176274a82bc3d112ce1b544f48a3d20ad47b64f48a3d1cc61e1c8aacb7d170a29347708ee51f2e370c78aca831f55464e4fd8d1523253c4e26c80351f653a8e5698acd15a22bcc5f78adf23aa2f3c551919b1ae23a347508ea31cb23c4c8aa8f149d1b2a8c1e68b0516972b747e1519b95462b4c5668ad115e62b7c004869f13863d2c7e68ed1160a45565618ce7921a38ba6d7ce851a2a40da7e7ca3d20c52e265c48fcea06b40d489550b998fa32dc7ba51d5990644aa8d6cc51228340d47bc519399063102857d1cf1a2a42bc8c98c7d196e3a1c8a08d15235a475461091ad1aca270c6fa8b5100123cfc79e816517de27a44fe8a3d181a32e468a90971512332c6d48c8713b642e460a8bc51b5e2b44567903118c232a481d8d07025a049478b8d210d8e339c50a903321be35047cb8e831aee0c344c18ceea17330848d68d6500123d1c79f8d0b02ca2fbc68a8c7d13d227f465c90971512332c6d48c8713b62d945ea8bc515e62b3c57b8f892172332c5698af715e630846b280091e8e270c34f89e915122df48aa8c2117de2b7c59f8ea517ca0ce46a08c03180e37b403b8ed2a2ab348467091b1206542e674191b121722b3c56882ad061a40cc6a48b290b42455285ccd770daa34846709032a3ab425c8358d65138637d40048d0b0d3e2fbc65c8ccb190e276c5e28acf18c232a46ee903b206612cc1ec8ed2a3272ab489591ef196d37764bb8ff2a1bf2f440f08e489f2f0ce477151558ba616325f8c79317e1339e7318e2718162354186858d1a92174c67751ad947a418a630c3071a7d45be5d28fd29a7f2b4c5678d3ea363260c3358dec967f2e0c5e88ea506723502857d1cf1a2a43dc63e8cb71d0e450468a8c7d196e36a464389db215e345463e8cb719162a8430982e11cea3c044e28cab167e184c55082e11cea317c244800f16a21a9c6ad8cc1138a31f46f08cb9212e2b44567918323622eb451c916f175a28e47cd51b1a0d60bc43d28dcd15922b1c4cb858d08762d52857d0af19162a843098d1519722b445678af72362184c5508acf2316410484b8ccb206231843098aa1159e462c8208bad1472425c8b88cca98c341ac24682f11cea1a9c0078d5b16a2460c6308967023e0b742628f611a3246b47779097181e1f2c1758ca916c223740bf8b32a35b373431a8d9b1ae531863098aa1091a39d43538d5b23062b3c8c59041175a28e47cd51b1995635940b28f010012192c3418f3f1e92163458c8f8ea15f3de462890bb13a5450676a8ed7200a3de28b8d03319c23484096852d1f3d2d5658c8ed2a2df0b747b0852d1f3d460e5698acf18320dcc65487cb17d62ce2895cb411d0e3de46409004a3172fcc8c551af9d9e1a7a85dd04b1909473e68a8b6ea1ef321c4ed90f713fa371c4e950f79a2a36a46d18aad19023a1c8f78cb69b47412c6d1509799064062645c641074e334c6ca8f6d1b6632e45449019196e345463e51ef9a2a31f280ed003135e281c500901c96932f445a44ae7a3322b9c8f78c8b1986425c5738c8b23de330c8cc90f7239e466441e89dd22c2357a8e7cf731d0a42b42c18d5f22c2))) (q (q (ReplayFast.packedGroup 6 0x28ec46685af1e32367c8b450f7984e1fa47d24fe59fca31428bcd17919a93c3684b8a8919062d3290fc3d7206619ac8694a8193863662844ca3d13ce03fc2848e62a2af28f44f39156a15f42bc8448a81159e34545b78c7d23ee28045bb89ff13fa32e46438c8b243e32ac4888a3b1e1a422490f8cab147642bc4888a81159e34545b78c7d23ee32e45008a8916ee322c4f690f7147624445bb8dbb1e9a38cc7a48ff6a1ef2d9487b8cab1476418a87bd0f70c2638cc7fb8c2f1fa245bc16e848716ea3b9460e8c31103a350474a8f9720d53f465008ca91fa22fa48f1906a9e1b3a0c7868a3b12222ebc90b8dbd0f663e8a786cb651e1a28ec48885331b1e43fc3634f0da1ee184c5508f0d14760ccc1b9908a9e1b32a45f491e31c660c1c5d78acd159e2b447fb8e7b185e23fc6078b6120de09342008f0d1e7e3d0c380858d24422bdc590880f163e3e4472852219da62fec5828f4a9d2b2a84246865f23c632445ee8bdf138a316c72a4fd1939a24445d78b7713f63fdc73d88ff0eda27d47e886daa3c72a84246865f23c63242719c91121fe23327a4c911139a28ec4fd88ff13ea43fc44b4f4d94762ebc8458e7b011e233478b8f9ca43f42bc8448a81159a2bdc5678ad115e634545b78c7d23ee32e45008a8913fe27f46438c8b02ca487c8448d1523ee059456f90af15022b345678ad11402332c65c8c8b1e9a2fb47a48613154231a472180091cea342c79f8f4b184e192c1708f890b1a28dc61a8c37206633845948d21147e38ca7a4cc8b215e42245408ad1159e2b347a68d1523ee3d245f68165159e483463789c31b313d265f6816518223cf40048d98a43f3a0c90f90891a2a47dc0b28a01199642bc5409031159a2b3c5688b6f19722a246459217025a3ca46908587243243dc3098aa11c8639d4613864b0d0612346778d4920d60fe481d521f96ca2fb490f861315423d8c6348e4320d600244e18c631cea342c79f8f471e9237d4613864b0d063e242c68ded1a923e3c61b893711322c8456c8e951952303c4d88f2d06f218f46a78e0ea43f2fb468a91f702ca2b3c608921d241a3cf40048d98a43b059463789c31b31486e5d483331cf540ee3608c8ea433485c78b86c7147244ca719c8211959419e4e18d9894bb1b541008ea51e47389c1b48e3c9e7b2b3c6858f3d1cd32f247f9520d97da48327a6cd1523ee059456f8b6f182232e482091ff21ee184c5508e431ce239d42468bc7127e1ca479e8ecf1e9a39a2721cadf0d4e27146c88cc11d9e39a62c68b0516323a7a540cd1518fa32dc7bc8c5113fe321c85d89db13a5455607a8dc29f2f2ddc51d8911175e27b45c28a4d06e645bc84582dd090e1ecc5ba8ee11dca3e5c8aa8f551f560ad40e38e3d150223444248e690dea12747214e698bea3baa7e8c9ed170a27f45268ee11dca3eac5408fd11dd52e7e1af8b609db7328c7be4f59970a20747ac8ee11db63c6c7d58a8115062e7c6e185f50eba0ad4734884911a23c8a734cfaf1cd2297472251ff947a17e44f68b8516ee29345d991ff1a0e049478b8edb1dca3b8c36388cd1cc647b471e8787103a419c6e151ff976628f42fc89ed139a2ddc4fd92011cc61c6c7ce888d1e2e3bcc46691fea0cf297c7d7520196ee27ec33c804f1de63d548ff50899a2a4224556912b23de32da844d089240242bc6d78da9190e401462891f31d06322c8ea8aa3159e32e484b8a89182231f465b8f75057a06248338e33243240147198c5118fa32dc7ba81891916425c6659031182228e40be8f9d025a223478b8dbd098a348477788cd0f6633846e58cab1a32480c654877b1c7e2e2c6c09033207641ac33583d71ae548665b29219107a32ac5f68f632406482c8358ca91a8226c43b6907f07ee1f2477d5219a00a314463e8cb71eea062415e8c8b212e32e45449219200a314463e8cb71eea062415e8aa3159e425c5448c1117da3d8c901920b20d632a46a0877b13622dec8fe83f71dde3be477d8e1d094222645428fa8a43332ac51d8dcb10a2259c08f87b31a4238747aa8ce1199630cc8458dab16f630bc6a0890d20660b844cb91fb0d99419e63e8c8b1b52425c65c8a89200a31448f98c871d0632dc7ba89db13a6371c8338b65147a32e4831900518a231f465b8f750a12062415e8c1117da480c9058ca91a821dec4d88b7b23fa0fdc7778efb14d22cca58ecb1d1671485e51c8bb320d941ce5d4833320e548563af91bca41b48347f950678a1228f415e8aa317f22b345688ccb1972321c5d9906d025a3c5c6de8d210d8e23343d98ce120ce372c5c18b7b1956350448690331cb23a341ec8ea0a1134224556912b23de32da844d201215e36bc844506f95a62b3c8375213825a28e45d98a64a423342c907cf8d241b0b147c451bd966a35f48de89c494c72f947e04ddf97da41927b1c48d2409422680291d513a231444ed89d31972425c5448ccb1822321c6458c7d196e3dd48448c7d15462fe45bc9097199640c45668ad1182232e46068a3d13ce03fc2848fd71cc632ac36a804f098a3d548fe8ca91a3208bc5f38f6317662edc5b28d7320ca3b3c58285ff1da53d8e5f38ad3159e39ec6078b391ab60cd466a50899b8e38cc8448a21143a20f46559203195240ec8358b79206234647b18b791472341c8b88ddf025a360426283d72411) (ReplayFast.packedGroup 6 0x33bc69787930d82387a851d0a30a7d377e2468aa1159e35f2911ce891b6636d48188d1916ba15e48028f0d24462acc55c8b0916162d346a98cb71a5a259c661877d219e377c5988f6316ba15e49118d2d169a3a246d98f0d200a36d48188d1921b62ae45598cc30efa433c6ef8b3116122c2c6a9896715de2bac5748f4d1d8a2a846d98db521f22bdc5678af3240a40cc170921f19aa112473a800f18de3cd48d88f889d8b35d46e58f731902244489f4f4da09a401486789670daa2a344e98b5d152242ac7a68a8d13a62a4482690ab200a433c76285090bf24142762cf3d0abe00248328e891b6643e45678db50c820e9c7628d990ed611247448db31b6a40c4819834118ce3a248ba8983194e33bc697808722e53b167c6920d1f122f243948f51206631ac7628af715e645d44c189971a3e390c6f64f4d9aea2ebc6e585831ee63d247a64f6397d22fb46498d7506e628ec7b1521f95ee2b3c57980091a163d1c8d88f88a3133dcc5bb8c809e9327a46404e438d722ffa6efcb091616354c0968a39176629927b1cdcb20ea42067b989111901488e9118e891b6636d45ae85791e1a19041d38a892032408c8408fe11a5a32dc09689671986485c5988f6316ba15e46d98d2d203242047f08db5204604b490b8b3112ce1b5451e85331f22398c4f98ddf181a2b345688adf17da3cf483280091d9e2c1474f84bd19a9377e89f8d749ec73f6c7b18d75175e28ec6ef8be919260dcc7cd4ddf95423a246d99081159e2b441d38cd31bbe28ec5d78aa116ba15e47448db31a5a40647f08db5204604b490b8b3112ce32dc8188d19074e390c6148f4914f229dc8c48c4518921d7c6698ccf1d12487c8fd8fcd1bfa2e0c3b6829d16ad487e33d8af7159e2bcc35784010e123e2456c89151bd93d2664983731f35377e808861318520b8473a86a7138a33047ea8ed300a22c642c64fd5959a2b445fd8b051d9d273e51b8b0119de388c0af8e2aa3132fe45668af7159e2b445798b051d9e087c45786af0e124622721caa1159e197c2468d7c9ec72a845ae85791d1236cc69690191b6a408c0969217166220841008cb7189640c45668acf15a2334c5f68f631c86480c66790111926482c5d483331bfa41fe3b6907e9a972b4c5678ad11982356c8378de7158a352a911d22315662ae45ae85791a5a330c3be904d200a433c5bc8b091d1236cc6da90311a322c2c6a9896704022d3465b8a1315de2bb457489cf151a274c5488f0d1faa4014661877d219e2de44b3812d0daa2d746068a3d13ce42247528f73183a48846408b310bf2398c71388cb184e41d468f8d7518d6377a7eacfd51aa604b451c8bb314c93f565988fd51e922a848028b5d0af234b4661877d219e2de46d98db5206243e468c8d5304022b3c32083a71ec6480c8358c931752487c72f8d8113823dcc7b88c8113da3a948198c1d06720b846fe8d1f0446349a7a4cd75175e28ec6e58f73190224447e98e3d1e9239ea902caa1091a2b3c902521fa062487c68c52239d1236cc786864115122d742bc8e891b6634b46618db52046259c0969019196e401480e83a72446401480e8b791d1236cc6da902312ce04b410086d5203232dc5ae85791a5a312c8188d1915a62b3c1d38cd3181a28f44f38ea5183a48845988f911c4e398c6828a3d1d1236cc5ae857915a62b3c1d38cd31c4e398c61388cb0f2641d46978d7517da3944906921d068230bc6ad8b1ea43b2fb45ae857915a62b3c162920d0682328c77f8d5b0836391c2958f7116422ea46498c95243a3ef459c4e519d1236cc6da9031199e0c34614898319dd341661388cb0f2641d46978d7517da3cf47f9824d0012328c20d8d0513ce2de45ae857914ba2ea464a8cd49a0b333c6828c2f163d34167258d050a56212c7b88e512011488e9118a3917662992911cb311fb6488c6ba8baf1476380c5f48c9306e63e6a701ce891b6630a41708baf15422de46da902304fa259c1009019196e2d742bc8ad3159a2b3c56883a719a635f432f8ccf1c0637f49138c2f0446397c7b88c0f1382324c914850717f22f4c8fd8fc51d1a100458e8f0aa4534044309922920dd489e28382e114762a8480c8cb7244e40443098e750d4e317c7cd8d5b091230641b9899719262b2459c522b86e63e6a914ce751b220932913c50717f22f4c8fd8fc51d1a1b347858b1b132d48964b3913ea4472a847448db31b6a408c410827d189640c45668acf15a2334c5f68e432022482c6fe8e031ec6333a701c76d1c05390e5f68adf1542184c0b28c691c86002473a8d0b1e7e3d2c613864b1f12163451b8cef186a30dc7feca3f19593f6e5488fdb155a3ff2728cbb716413e466068b5d0b0635d46148bed20ca3cf4004918f9ae2463a79ecacf1a16483479e4b1f9b5638f46078ba91926325459c4b219c7a23fc73d5221976629928f1c3731f35418e1b48ea4a32b2a8c3af8bcf232a3f0274ac641074e334c74a8a8915762af44e990bb20c633642bc4f9799b215e285dd0bb13ae321274acfdf198634b466c8578a0c731448318a0113f634b45448cc3157233aa831d0631512281c6968cc31fc9418e5598cc520b92cee7e88b3b156e2ad48314fd195622abc831d0bb13a527d62d7871d1b3e47b2779ca3b0cf21b1c7798f191fa627d27a6ca3b22d31b544b391689b77)) (q (ReplayFast.packedGroup 6 0x17248768eb501ea28d2892d1bb17ce4492740c4131d01487627589ef243a1b1c4ca8f191ca23b8a913c6c71e2e29927cccc051efd3bce5d7804f1eaa2c847798e7aa1db43b47cc4e03975a2df44f784eb1dc604945324d35817610941d88d351a9148165bc8ea49d2b3a546d98e8913b6321c4e99205217548764f7921c9f7b28ec8b74b1fa1a62ec47d14e1b94de28fc70d521d846a389a728cb931f31466e85d89d298af315c64c509b94de1c5484d4dbf94de29141fc909b1b7e3e7a56ccad91a0d403679485871c5542c685d89d2a17f2de44f790be9acf26347114d359a4234d46718d1919de348c53788550d8233c46b38e2a9d7728ec6138425076233bc6a48a6f1c3548065f6920d18de2a027ceca3d16fa2e144f88a4d0bf22ecc7ce8bb3139a1b1c9008f171a0d3e76731871b0f0e3e7475d8ad99dc6049272ace5908ba3952842c88f0f4a265a693c7a5132d27b65d98a649e931b1c78c8b2e970327bc0058b811dc53c3e51e80ef1e1d46563d29194a2eb10fc8ab4e43947a214421f8f989ad32eb451e8851087e3e646b49156a40b34548d650bf89d62dd263ccd1518f93aee51e8e271cc60cbc38d8ebb1b7a3e72706cd1523593fc636a89f11fe1415e36a8b7d13e217e451e8ea51fe33ac44068e26a16b27ac11a8c88a14729cc75c4f0197de35c2513ce63144e3e6287bcd3912ce33c462452239a2a2e9c5d68ca91956166c69e50af97da35c2645cc8b215e3a246d98db51e1a488c87b8ad1159e2a345668a9116ba40c44e985791a323c045598ab915d22bbc5848b0b169a436c6a98d2d025a330c3be904d21463a2478090b515662ae45ae85791b6634b4661877d161236d481890f91a322c2c6a9896721b6284c5758ae9200a3c347f8905717e636cc6da8acf241e328c24490330f4a265a82bd06b20ae2c248188d191616354c41086d5061a25c47e5505799de40cc4c18d7520ae32047b9843f219142d65ae85791e0234b45a68b31147a2d742bc8e891b663c046968cc30efa2c246da903121f234645858d5312ce04b45a68cb721b6284c5758ae915722acc8028f0d1a0e324c5f590b51d1236cc6da90311a0a33bc3dc9032a16b42d451e8bad1c1a418285acd75216a04b46838db31b6a2d742bc8c9518f240ca85ad06b214a34148a48ceea14742ac55090a315422d742bc8db31a5a36d487c8acf206642d46d98db5206234646828d52a16b0b8485a50a399de2c04325853f2146095c3978adf18be328c6668d751b1228ec5988bad1f3e39d461a82991c0d43de8578e891d2a36ca85acb3117e642d27e5ca3d1c52323c5198fca9fe336cc6da903121f219041d38ff1184e28f46d98db5206234646a988210daa049c2608fa519de34bc5198e1a9fe341ac7f88c27147a36cc6da90311a32354c41086d512e240cc87b87e9146642fa7f8ccef0f7240ca85fd0bf1a5d400e5848b0b1aa604b46cd91489d8b325463c4f4d974e3d325aac6c1191d383604790551f3131e63d28cd518f2265a780ce891b6643e45ae85791b6a40c45678c111e1a19041d38cd31512294452a9023189634b43a68cc31e023a246d98db5204604b480c8cb716ba15e46968e0d17e62fac5988d07192538367068b5d074e2d544f38a3d1d1236cc6da902310421b5462590311a3240145678cd31d8a400c6678ff119de0c3470b84c924092d566ba89e71d1236cc6da90230daa2d742bc8d2d189640648188d19159e2b446698ca11662487c6148b55199e390c18691749c8728f441086d51896385c2648e4312e2323a721d15d19dd38367f08e891b66312c6da902314aa29448188d19074e334c7068e431e9228cc4f989ed0c1a349c51e8db31b6a408c4b38a4f200a2d745678cd3241e400c35783411aea3f546ad916f1da6421433d8ad92161349e667830d1852457467749ed874e3a246d98db5206234645288a552046312c7068e431e9228cc51e8cd313da333c614915d1a4d3c067ed8e111e022fcc6c487d520193c067448db31b6a2d742bc8d2d20322cc46618fdb1542408c0968cb7206240e46498beb193e35d48dd8f0120222f3c8cd4d05947204b47894e119d12334c613864b0d0612346778d2f199e1b042bb8e109a4f408c4108c4b206233bc4b88e2893db2b3c5688b5520653d267448db31b6a408c36a8c4b20622b3c5688cd31aee30a45aa8ccf061a45d2721ca3d1d1236cc6da9023025a2d742bc8d2d189640648188d19166241b40be8bb5175a3ecc6ba8035229233ba706c533147a1d3436a8e891b6636d481883a719a6309c7068d77199e28cc7098d2f061233bc613882112e226346564e139132384a8b9c17d0a5a3eca706cc27024e13046778e0d1a5d45d68ae8cee9b0f16846c3515d94f229dc8ae4b4b97f22f3c5518b4a96ab25dc90787a50d5e0d04685919519821f8c8088dcd20b22b1c562843b16aa163290fca3d1b6636d487b9032994304b46504ff194f229dc03b8c4902aa3112801d003140e30446ee8977068231bc6858eff13861f8c6b28ff1202148164b88c8e9d8b3a246d98db5203232dc5ae85791a5a40c46699039192632546cc8c291386318c6fa8c6120222f3c551875f1f853d3646e8db097e328f45f84fa5947a309c2608fa49ec713642968fb2a44742bc6459223215e3a2474a8db29c3f28f461381270982) (q (ReplayFast.packedGroup 6 0x3a1c81b8c8b1d2a332c4e68daf15722a246d98e891a2a2a344e98a91239e42ac85c9005155a3a1c6d491d50d9228f42998d8f225647bc65b50379956291c2c1903721fe1b1a81bc5331cc5343e5d78b771c6639ea8eac9fd23a942e68028aad1d0e27ac81886d51b3e131469c8c7d1a3232dc89585f916ee3ad42e49033096631126d7c9ef19861df44e68e95151a274c8028b5d1522322c6d78fc5209a1b5485589eb191242e468a8e891a1e36cc54490f921b627ac81b8d769a1f35d452390550a66398a85ccdaf1e1a36cc74491f6a06f332c818816d2066260c6774c89a00a32247b98c8113fa27fc3644c89940628143644daf939a3a548028c51151a274c5488c8b15662a246d98e891a2a36bc6d491f321561b24644903721722f3c36a89eb199640146288acf147a14cc6bb8e63184e08d40b6906b1a1e33848df8b289a1f40cc6878a0f15663a8a687cd0f2082289c50e87a517de2f3c0968bf915a62b3457b8acf15e6341c0be905319523ecc60f91bb045e30d4004869f13863d046728ed116a237d479b8e471ca6379c5fe803918060f647db4a279eea31f465b50b9995627ac36a8a47200a14cc7318ff518fa32da81bcc8912ce1b546458e95151a274c5488ab3151236cc7448daf215627ac68a900518a2450481b8cab175e289c85c4c7b948e2eb48364d0f8f4a30444bb8d0e9913322c74a8a8d13a62a445598a891b663a246d790ab13d6273468a8da9200a31448f986c918fa32dc7ba81d11912332c8188d391a3240cc25983d91aa532266558a471fea398c3638f19200a31f465b8ff518a243247ba49ef9d2a2d742bc8d2ca43b14248ac4fc59d2a332c8188d1921de2a246d98e891a2a47de8fb91d4a06f322c4e68e95199640146288ab3141e2a246d98e891a2a36a48f990370d923f744f5900518a228f42998fc50daa398c2848f7518fa32da7e2d00518a234e463e8cb71eea14248ac86c71e2e485c8208f3d17da00248329033231f2acc8c749cd9d2a332c8188b5d0af22a344e990051522322c4e68fc51d1236cc7868a8915662ae45848b0b1a32354c69686d519861df482690cf215648745f78e891b662d742bc8a891a5a330c3be8641074e332c81890f91a322c245858d53207e37f409686d5169a32dc86d8aeb15d22ae455989ef200a2b3c6698f0f1a5e32247b98c8116fa424c6678ddd20662cc44ce8d071d8948766ba921d190245d47b94fc59d2a40144e68d151f8a2ab47438a8d13a62a448e790ab1972322c51e8c7b151227bc5698acd159e2b4456f8bef1aca002434f8f3f17021b5481f8f0f1a8235245e88d8720a23b425c0cd6500123cfc34f8a3d155a2a244f78ccb159e2b4469c8c7d196e44ac5be8b811e1e35248198d8709663b4a63dccab18f63fc463e8cb69fe327bc8958ff516fa3fc263dca3d155a332c81890051a4234e463e8d19196e44ac7fa8c7b155a31f465b912b16fa332c8188d391a4227bc56786c7132a3d247728ee3175a30c406a84eb101a410481991cb20d635a482c4c7b98f640cc0b691c319dd487652389ef16fa0f447f84c89947a27bc8188c89206605b44c18cee9ad325846774d5d97de2b4c56787cb0b362ce46ae8e52a0a3301c7694b8197de2b7c4f78ccb159e26545c08ee31a8213ac5e8906b20a237748204c8382aa311403b8c489d0f3b5c6418e869f8b3a544e68a8d13a62a447e28e951a2a450465c8a891916401462891f723aa2fe45e78d69147a2a248028c51159e48745f78bcf17f22a248028c5115a62b345678c7d196e3dd478d812d207e341c6a08ca9237608bc34f89c31da237d46038de7162e3b4a78dcbef179e2fe451e89ef199640c46908d3920a232240b69033130633ba90ed041243a1b5481f8d411bba41ac85a8f7518fa32da90ecbcf147a332c8028c51159e34e463e8cb71eea487466590311a3234842628bef147a27bc56786c7132a013c78d8b811eae35046ee906b09d608d47718b9d172e2e4c7128f1f13de2e14537897121323c82712ccef222200246858f891ba630d46b98e2514d2391290ed0b520d640cc4bb87a51a1d35a66558d690daa45d47ba8c7d196d35a651e8ccb206240146288ad3159a2b3c2628c7d1a3232dc7ba8ff522ea35a442886c7132a410490e8f1917022fcc8358e431a82483c5d886af1fae35ca513ca47087e289a7f8cff11d4932c6658858c9bbb2fbc6ee89771a161f8c6ac4fd798063b42828d0311a3213145698acd0d8e26548288f17170244446a0869f1da2300c6cd8d72a0a340c436a86c71a423c5c7898cee939b3a54665903116ba15e454689d3200a2a4464589cd1d1236cc5448ab315722c245858d191aa634b436a8cc30efa413482890aa939b2de46088c8b139a3a546659031151a274c5488d151fae2ab450891cf215631f465b912b20ae3e742fc84c51a4234e48208d191de605945f68f3d00123662779ccab175e3bcc7288c7b206631140b688af19dd3f5e74a8a8d13a62a447e28e951a2a32e464589ef200a31448fb8fd71d2a401451e8c511766489c8448f7518f232da7ebd0411fae47545fc8c1115a62b345688bed1e7a41940048d711da62c445878ecf15823a627ebccab1fae320c7ba5051a0ae42248284fc59b5e42aa73bcaa10a0e467c73b5229955a320c8954e5194762ee44f78b8514e6) (ReplayFast.packedGroup 6 0x32da8e8c1fd0e9235248e88ceea3f327348608e95199640146288c8b098a34e47e28ab3151236cc7448d151b5247cc63e8cb71eea47e45598a89153e2b3c833906b200a31446658d3918fa32dc7ba91f3098a480c6548ba9159e2a7c8338bed1b522bdc5798b8320623464904903297072e0c27485af217e1b2415e89b10f923da25c1cd8117062dec8198d41231e033c7c48fcd0e1246c28fcccab23f241ac41e90311a322a7c5fc8ad3159a28ec6e5885105ba1ecc85f8f550d92062488f908b07ae1db45c18d731a8240cc5fa8c03019e298a8fccd210cbe40146288c7d196e3dd48f98da9153e332c8188a3b1b96214408f82dd1dde3d9475d91f917162de43649073240d485654f9214a3f32a7c8fc920799522fa4903520987ae4822833cbed0cbe48346c58c6f0892419a860d0c11d2a489455c8a891b663a2468a9041200a3a1c910c12d14724882860ce95200a489455c8a891b663a2468a8e8718fa32dc6459041176628448608aad18fa32dc89589f1149a332c8188d3924260494794858720ca40ca860ccab14823e0c8608a649b5f184c7394f918e2a36fa85cc715217141966909065147228a453780351b860ad47115065930633ba909ca3924412c46309816515be2ae473a86a7138a3304767858d16322c447694fdba00a3f6c6284d3d93de2cc48208b4d21ea34528fbcd1523ed48964f78cc30efa3a549128e891b662a245598b4d1f8a2cc48028d3d219d48966658e951a2a4504820922524263a5468a900518a231f465b8f75206234e468c84c5240632a43bd8d0709d223744468eef166640cc832894507b2348a832c66b1ae548966559225208134f60968a39244148965208bb3200a314463e8cb71eea372c16e8f6114c946be5668ad122222c048d7518f8d5e31bc4e1918ea0b72e9482d4fdb9eea27ec89549cd9d2a2d742bc8c8b0c820e9c4e68d2d19863f6c9128d3d20322d742bc8d2d188e284c817902319863f6c4f58ff920ca2cc451e86d5206234645ac90171d1236cc6258f911c4e05b4819915d19dd273674a8a8d13a62a4464589cd1b5e2ae45568a891b663a2468a91cf1b5242ac8ea86c9206e431481b89cd1d2a36bc55c8a891b663a2468a8da9155a47543648a8d13a62a448e790ab1fea36bc74a8a8d13a62a4455c8a891b663a248e790ab147a36bc74a8aad15722a246d98e891a2a47546d49037139a1b246458a8d13a62a448e790ab1bba3a5466586d51a7228445568ab9151236cc7448d1523aa19e46d48a0d132a322c8198b7f2062346476f86c71e3e3bc469084c5159e456c3638f171a2a2fbc683906d1952488c2cd8df71a7d456e820915b20d608d485c88f319de3a044578c449bbb2ae45448d410daa1b1c78f8ddd1a822f443638f171a0e45cc6548d131ab937768208ccb206234646908acf1bba41ac11a90b919de055403b8d529feb2fbc74a8ab9151236cc7448d15191627ac6658acf1aee08d40b6906b1fea04b487f8ca91a0e4104907915b0d5e31bc81989c3165235c489e4ff5a062348469c8cef130640ca862ccab148e27ac55c8a89200a14cc8628e631fea31f465b4d3d93d6284c81790230daa40c468c8b59202e3a246258c47206634f481f8b59202e3a24509902f20461b546239033085640c468c8c4b14aa293c6e281e117a22fcc4f58f0f1a5e041c57b921f0a0e265c2af84890d9a3d0c6fc8cc91d8e316c72990df05d62b144bb8cbd1f6a2f8c2858e7c9b8b37148ae8ceea07f37f481f8fe11aee05b48ae8cee9a7b284c8179023200a34f45458b5d0af234b40969019141628245988c7b19421b226e2c9eb1b8934f65ac901713d6284c81790230daa40c46238b5d0af22b4c5678cd31a7a3434509902f204610ac8188d1916b2405c7448c4b14f229dc5678cd3207e37f46ee8ccf1b92320c6774d0d9fc235dc11a903322b6333a69ecbef1a5a406465b903919261f2c2cd8b391ab60cd469e5225874e334c8088b5d0af234b46618fdb13d6284c8179023025a1b545ac90172032311c8028acf074e334c9128d0d13d6284c81790230daa40c468c8c4b188e46545f78a13205e408c2158b59202e3a245678cd3207e37f479e8ddd2416333c27582351fd93cf65ac90171d12284c8179023207e37f45f78bcf17f22d742bc8d2d025a40c468c9019196e2b4c5668b312072324c8dd869f1da2300c6cd9008a32b3f846bb816d206645746774d0d951640cc6868a13205e311c811903316b2405c21590311a32312c80c8cd3232a284c8178ca120454656598919522ba33ba686cfe11aee31ec11a8b31199e2fcc4bb87a51a1948965ae85791a5a330c7ed8a13205e408c5ac90171d1236cc80c90051ff241945988f3d2449287652189eca32b2fcc4f58a6f02da37248b58ccf12ee4652912ca8b0b064892832ca3d025a488279ecf3d17da4194004918f185143165238aad23aa27ac6d48a11199640c436a86790d8e26542628d211e2e3c645068c7b1a320f4482090c522de2fcc6a08ca917a2289c6b98115143a374c6778a6f02da472a50ec7cb1a161f8c7294a2797623e8a87fcbef0b3634fc6ad83351a79456e5f7920f12ee31bc68589c30fc6456c69e50b994de25c44c68caca06f273474a8daf15722a246d98e891a2a36a455691d50d92322c54689d31522473c85589eb200a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f54637800f138636642248e731d7641ac8c7898320653aee05d9032a3ef36243ea8d7d0d5e229c7674f0d9e1a36cc7448ebb23ed439e53990e69eeb28a40968a6f006a3ae40e38db09d472eb45208a649d773c346d98e891d2a3aec65589cd1d46401462890c1153e2f3c5fc8ad3159a2b3c5688c7d196e3dd46f0885114762eb48f58f9a9bc334f46f08bf31b121f543578d0b1d923f347678ed10fc62c5472483b90c223e1a75dc9cd1d7641ac74a90c1153e2f3c5fc8f0d1b663a2465c8ccb15a62b345678ad119162fbc89a8d3d147244440968d07195246ec11780090d3e270c7a58fcd1bea2c546f38b171da544465e78bf920622b3456884c51a3244445da8ba71ae632a48dd80090d3e3d2c5618fcca22340c468c8bef179e3484262911117f22b4c5668ad100121a7c7a58fcd1da228dc5618b1518622e8c6b98c4516e64292888d11119de1c546df4ea39d7641ac74a90c1139a3c346d98e891972332c5678c8b1d4632ac8f28d3d14822eb45a5812d14c92d2e8188d21159a2b445d68a411f2233bc5808b4b0ebe45c275dd0c1139a2a7c5e78bf91d2a2b345678ad115e6322c1788ebb1b1236147fd8fc89d773c346d98e892182273474a8d3d1d76259c6d08cab200a31445fb8bad147221447cd4bf79eea31f465b4fc98d5e31bc2128fcd1d9e2c547e44ea3941e3a8a75dcf0d1b663a248608e95199640c44e6900518a2322c2628c7d1a3232dc7ba8da1147232ac5d688511d762fdc6b98f9b05ba3d846cd4ebb999640c468c8d21159a2b447cd82f1153e2f3c5fc82dd1eca3aec59a89c5001e3f347678b51186228dc58a8e490c6a40aa6d0c2f1153e2f3c5fc8ad3159a2b445798bef1b423664004869f13863d2c7e68ed116a22c545618d591c5d450605d8d8ca0cf2a7c83350c19d2a332c81890c122822ae45568a11151236cc7448d151a6a41ac6e98bed17d22fd46558a3b1a323a1c4b38ffd1f0647bc65b4e87a00a3a1c2628d7318fa0f5c65b912b1f062ddc7198ff69ba734d474a914115722a246d98e89142227348608dd3194a35246558f8323de32da652cdd32182450474a900515722a246d98e891a2a3a1c69a8ca51a1e41ac4b38201139a184c6658ad3159e40cc6a48cab147645bc83a8c1919522e7c59c84011bea3a4c7694ffd947645bc6544d498c262ae457b8acf15a22bcc0b28c6900121a7c6858f3f1e8e3b4c7c4858d04d617fc6f64dd39d2a332c8609141200a2ae45448db31d1234547438d35194a343c5088dd31a9232ac7c191ef196d374e74a8ccb1a1e2ae45448db31d12259c6a4913f1955352625990329a1f3a545568ab9151236cc7448d1518fa32dc8958ce123aa36a4645906b22461b2441080bd139a184c57b8acf15a22bcc68789111956059463480091a163cfc7a38f890b1a30d461b8d491ba62ca453787151ff9343e74a8aad15722a246d98e891a2a31f465b912b16ee47546d48c8b22461b244b3820115a62b3c90d8ca9060e2e7c59c8d5b066a31a489f8caa9d2711ac7494d49986a37b42e98d491a1e0f5c5934b9f9572303c2978b9f1b5532968a08d3520d63a548028aad15722a246d98e891a2a3a1c8608ccb206234e463e8d19196e44ac6528e95200a450455c8a891b663a2468a8e8718fa32dc6458ccb206234e46908d3520d6284459784b320652cbe6558baf14763e0c59782dd20663d9485c88af19dd32966a98ca5122232ac1ec9032994b3a545568d15200a31f465b912b1916131462285c91aa601447438b7713e234848ea8da91422329477286c9090e1c7490d8ca91a960d0419a90af19562ebc5dd91e11ba633ba5ddce87098a31146b98c7d14e62ef465b912b1f0627c45bb85c91775343e0e088991c692b2e55082e11ce93f4e0aa8fd2995f2b7c5508ab91da63f8c4e2869f195e36644538acb1ce93f4e5f68af7159e2bcc7ea86af0e123e242c78dec9a6b3a548029141155a2ae45448db31d1234547438a11139a43045678c8b18a632ac69a89671fa63e0c8f78cb69fa728ec5d78ad3159e3f4c83a8c1918fa32a465b8be92256483c6878341181e41c269aca3b200a2ab47438baf0c26197c55c8a891422332c81884c518fa346465b912b13e22ddc7c18e331c7a2c846178b611a6a2c1c62285c91dca121c7d14d3593e240c469c8d191476348c07390ed186240cc69a8539233e39ca629cbed241a314c63451f99542339a8a0c9ef19861df474a90052282273486089ef19861df474a8ccb191647e45c192091a2a3a246d990f915124624661877d200a2d748f98d75217e40ca8c4d06b21b62c2c584900516ba46248918c892062346486d8b0b16120d0c05e82012066260c3358cef21a61c544b88bb707ae38d472e89df173a397a8c4cd7521022ebc8918c89206234644b38201200a3aa4677903323120f5c3ef90d2a3133fdc88f9188a283433c8a08ab321e9463e4108cef147e408285fcacf241a31bc4e18bed0cbe02ec66a84491b193aa65248fa2a3e72ebc4b38a3b1b963dcc6408911165d420641e9080a4133a545c18fdb18fa32da5c1d1f9139a430474a8c8b15662a246d98e891a2a2e0c54f8acf20ce41ac8028c512412401462891f31b52448c36482bd0312193c9018ca90ef626c45998a691d5148267ba8c7d196d2e0e655900518a2259c6e58f7518fa) (ReplayFast.packedGroup 6 0xdcc7cd4c53942640bc81188210e9a40c45ac90171d12312c80c8a5514a22b3c5688cd324422cc45f68c532032284c817902315a22b349108b3117da334c3a6903116b2405c7448c4b14aa2944550912315422b345678ad1091a2c42891cccf22463f847088e011a5e3f4c4938caf1cea31548574c5398a6333c309816518d2448c0048fe11e7e38042c68d2f0ba633bc51f9020a4072d742bc8d2d142640bc81188210e9a10ac096903116b2405c7448c4b203229545289005159e334c8088a9f24062a2c5468fed16ba15e46968a13205e408c0969019159e47947518b309fdb28ec7f68bcf153e2fe45ae85791a5a40645668acf15a22bcc7e482f114762f3c54f8bf9142640bc81189672062346480c8cb718962d742bc8acd15a22eb483f8cef084a2cd44e2800f1d923f347678b51162a45747c391e31ab22fac6494fc9966236247e48d849fdb333c7519021166233bc6c28565184e34bc7f68e0109d63f82546d00524062a2c6699011153e2d742bc8d2d1986284c817902310421d348188b59202e3a24625901914aa294457b8a8d1ff236845988f0320322d742bc8d2d19a640445fc8a9f200a480c5458da11662284c817902304fa1d345ac90171d1236cc8188c4b14aa293c5298a51159a2b4490a8ccf22463f848ef8dfd17a624348fd8fc3138a2b744538b011cea33bc60580850e2a384c6974f0394763c0c5ae85791a5a330c7fc8cd320222a7c509902f206234645ac90171d1236cc567865f185202ec8de8d7d019e2fd46fe900916f60a6c5ab4f03999e448c7f08e011a5e02148108cef0aca174c73a86a71e063c1463389f91cfe329c18b8fb4a0ff04b401a8fb0a42b2b3c246865f242a30a26d0ca13205e408c0968a4113d9480e669901116ba15e46968a13205e408c0968b59202e40649018da1226a333c5988a391ec5480e6699011153e2d742bc8d2d1986284c81790230e9a08048188d1916b2405c7449019196e29e453b8a5514a22b3c5688ff92406324c5d492211662419c5f68ccf22463f841998e0120fe34bc6fe808519622f4c5fc8ad3159a01c46038a62996331146248d71097a203c6584d4780a2351a8fbcb0723ee3382849c9f116fa424a562cac51b99460e5208bad1f36460c81950b994822eb45148bb912ce04b45568b2918fa29bc65b912b13e23ae47cd8a41175a25b401a8db0a3ef2eb44b38cf11892355a8a0ce951e1a2ae45448db31d12345486089cd155a332c8188acf1916348469c8c7d196e44ac8a0906b23ee184c85c8a3b23a240c468c8d21175a3e4453991c319dd47468208bf31b121f546c68d0b0fc640cc4f891d10e92437c4898cef1a823b746fd50b9939a3c34309914120d6322c74a8ab9151236cc7448d1518fa332c8188d191a4243045678ad119562fbc0b28d650012270c6858f3f1bea36242c68c6116ca32a451c8d071e52161c85c8cef04d605546a951f7a28241ac74a8f0d15722a246d98e891a2a43044e68ccb159a2b3c5688c8b154247dc5f090311a3234845d68f9119de46bc69c88af206546be6a9891514e547de4e68aa11d2a3c3455c8a891b663a2468a90c1159a2b3c5688c8b19562b7c5f791f7191645048358d211d2a332c8188f0d15722a246d98e8919562b7c68c89cd1a2a2a848608bef235e33bc38a92230d3e270c7ea8df51aa61f9c69f900d1b7d488e38a92231b7d2f868208bf31b121f548c58d7d0d5e342c56288a71d9e1f8c5f08dd494e734e481951f7a3ee4102806cba71951450674a8f0d15722a246d98e891a2a332c69c90c1139a322c17886132282184c1788c7d199634848188acf15a22fbc62981651aca2d9400489c31472364479f8df51ce6163469f8c27084a30dc6548cef174e23745378035201a36c28a0ccab2282184c1788ccb2062346469084c5159e2b445398ccb206234646908da52386332c69c903294e7348c5838051188a29cc7b08cef084a09ac6c98e72a28341045f991412065364e6c9858c9ec329045d68a29155a31f465b912b13e2293469c80352066460c7cd82dd1ec23d9451a8db106fe388a8c1d18306e6356c65488b90f962fac6a64da581ce2eb460d8cef14de00d46d24f0da1823a546659031139a2d745678641074e334c7868d151d1236cc87c8a8915662ba45758b091616436c68c8fc5068637846ba8ad71d2a2d747868de11aea34547448db315122acc7e2812d199643e486089cd159e27bc69e8d890faa31bc00791f520652b5e56b812d13dd2b5e69e8bf31b121f546518c6f1a1612244a487e315ae2b3c6c48ca309123aec693903295af41ac8c78ad70e9240ca56bcfc71bb630d40db90d303be2ec44cb90df15ad47ae6d8808f1f3527be5d68a4114c9349e5758ae91a4d378674a8f0d1a2a3a246d98a8915663f140968ccb206243e486d90c1139a2b3c32083a719a62fbc6f090c117de273456f8e951e1a34547448db315122acc7e289ef159a2b3c5688c8b154247ac4e68aa121823a547868d151d1236cc5448ccb21f22bac57482f119ce317c2449085206547ae8f5906b19861df46d98a89156628e40968a6522e62e4c8908c88a3d747dc69e4de19bc236cc54490f9199628e48f58b4d196e40c468c90db15d62ba475d900314722fbc5ae8579006a3d347629032a007400c67751eb9ec641aa6f0cd3d1b12)) (q (ReplayFast.packedGroup 6 0x3f746698cd9206a369c6d18b790a1242240278f5523fa334c66c85791a5a27ec5408da71fa12a068958cb71662324c64a8bed046e2a047978c6f17923fca81acd751fa240d27b4cf851fa2062481a912b19b235d468a8cb70af2333c6968b311cd21dec4d88f6907ee3bbc77c8efb1c3a22642508a851f513da68fe8dab171641cc32e8d9f1ed2133485e4e6997da324c64a823715023cbc6378e689c7f369c6d18fdd19a638fc90d8e3f1fba334c6208cb71ffe334c66c85791882369c6d189e716f22e146108a3d191648046d38fd0a40348045d48a87149a464c2fc8d2d1d122cc46d98e6b17da106c67b8ca31e3939ae73585f9149a2ea44f38b79170a308451e90ef0daa08047588e631c7a1e1c40e8eb91506297c7b350ef983a36cc2fc8a4d1752279c5bc8b85147a350c2628d390b1643bc5268ba916f21b1c4ca804f1dca3d5473d8b211eb238f2877cfa51cc61e4c3c38d2f14ae32d400f8ce31a3243bc684921d119a1c747908ee5150631142598f6a9cd73a947718ea7098a34e44ca871d0922162c7d28e631c4e1e4c3c38e6b1a5e3c845358a6d196a340c2f3801f24392a1e7cb8b40a4373e147e88c4119b232dc2bc8d8f24023ffa6c7c533147a3e5c5a085f916ee363c90d8f55009d3d9e7d58faf9f5e3d9c1a9521d964238f47b88eb7985e14ac7234f1d950229a61ae920ca403310465b8d2d24022cc271fcda71b4628f47ee8cd313f6142407f8e3f1b4e27ec7ee8cd319b229a46d38da316f21424844804f1eaa47f46698cd90af234b44fd8f1d1b4e3f4278ed12b196e48045984a699aea3f4481a4e3f9f0a3f440c49035225633646ba8cb70af234b4598920117521dec4d88e3f07ee3bbc77d8a69166538fe6d591fd171638fc32e8f1d1d6e1bd406f4eb79b3e3da401e8eb7243a42f41db8a2b0a8206d45438fa8a403324c64a823724013e067c080a29fbb334c7ee8cd3183e334c74a8e89139a32dc60a8fff201e486260fced519b215e48538c1f1dae369c8258cd319b215e461f4fdd9fba334c8ff8c511b02334c6288d1118a2334c6458e0d1ef233647448ccf196e15e48539217183d34467cb91ad13f6403c688888d024a3c5c36388cd19b215e46968cc320ba2ac455789d31a2a333c5018a3913b2429c15e817d03123bec7428dc70a1242f4266911e9a2328e44f64d819ffe32dc7bc4fdd9daa33642bc90a71f2e3b5c6d3904b13f63f7290bcb79176627ec6408aa3242e04b444681251e2e34e477788cd0b163604617876d1bfa3dac5e9890d1f823f34688869f203646ec65a8c930c3e1a8c27488dd1c7e2b645c68a33170d485e5d98a3914c947fe6d38da323fe485c7e88b4119b215e460f52179b4e47fc5d992172052422290bc0ff0a12369c51c8f851fa2485c0be8189206a223478b8d151df61b1c4668ccf217a13346d54c3f93f634b46618f7b1fb940a63638f1714722992807c9ff140a403c7f24fff98fa33646ba5219a43231446698fff1766334c50189fb143a223478b8eef19b215e46968cc320ba2abc7d680092376324c274877b11ba2ccc71f8b8b205230fc50f8a691d553e5e7cb8c1e943b485c68380531aa23a0c5e28e8500123dec8dd8b63198548666288bb319a6322c6a18b7919b215e490c812d1e2e131469c8c1f119a162c4fd8d811a5a30bc661905d1546295c65a85e719c6346450e8dfd17a624346048e54a4332ecc51c8a64943b0a6c7b5866b1ae5307e6758d2d19853ffe6758cc319b23ffa60accd3139a32dc74a8e89176630546d38da3209647fc60f8da71b4647fc82592191439307e7c28fd1242e05f481a8cd9111a3c5c6ba85791dde283446686c70a6614240c48e191cf636ac7558c2717162dec6178c1f1bfa0a1471f8c9519262f9c5408f2f19ee2f2c7254e3f8ef638fa90cc88d1e2e1b1c8448a0ca3ff47fc90c8f84939b3de46208c5113f628147e8912a9d2b276c6438d15235a42ec4e94c8b8c820e9c6458e95159e2d748028579139a43045099019205e32dc81189671a5a480c5ac901d20622a2c51d8c61200a40748188a8b142640bc811812d193d31865988bf31b120d046ad8c6119262e948f150c1939a3a545678c8b21823c3455c8a891b663a2468a9141025a259c81c8acf17de359400489c31a1637d46c48c612082341c6545039995628ec81c8a3b025a2ab48ea8da9199648a44b38acf15a20bc485c91f705e2259c8c150b9a172184c55c84251ce61a9c6608d471e1542e685c9182a45341ac830817d0d92380c9145039a0822fcc6c483411ab631846548ba506e63e6a818cb5d0af234b4509902f2062406465b8acf17de359400489c31a1637d46c48c612072324a5acd20316ba15e46968a13205e408c41090311a322d6480b8e891b66312c80c900519a6314c5458baf204240145ae85791a5a480c6298a8b16b2405c6698c29175e2d742bc8d2d142640bc8118967203232dc51d92211662197c6ef8be92456324a614cccf16b2405c7448a13205e408c6d98c29104240c468c8c4b1476315c537871512e238a262bd15d19dd408651d92210c262cc48108a13205e40c46258acf0cbe315c509902f204610ac4b38a55149e2d742bc8acf14de2b346c68d8b184e27cc10d4c5799de109428c8c571ce540866679021185245746774acd9476406465b8be91926) (ReplayFast.packedGroup 6 0x2ffc663909713aa2aec64289d2a34729b48d149d195d62ba44cb4b1f948e2c7a5ffccbb1a322c2c5848bff15762af44e990bb1916363c4e88cca97ff434c51c8bfe93a332ec65f90db0b1627448009097198632fc2c58ab915663dac33589dd20aa3aa24e8ccef0fbe3daa665cccb157a2aec85589d297ff2ed4822812d14c9363e55e8d8f1986425c4ea8abb190a274a4ebd045104226346474d8f9976363c65f8c8b1a32436c2c58b0b161234b42bc89d719de2ffc4b88d1d13a2434c23b8f6a97ff275c69685791f022ffa4e8ccbb21b6195c6774bff9976436c6778cd714de28fc8228821131a388a7c0ccbb21b6275c677904510423e045ff8cbb197e34b42bc89d11a3a322c2c58a57196a2c0c5d48aa121b6275c6778d2515de2ba455e8abb0e2a14fc788825697ff26346474a598592365a5dfc82114da405a4e8cc8b197e162c52b8cb516062ea46928abd1576179c4e88f1104ad3e0665d8c8b197e162c52b8cb516062ea486d89d719de34b42bc8d1916162c2461a865712e2434c68e8c010bce3e025d4ccbf1916162c1708f6a93af32ec69685791b1e32fc6458d191a4a162c5858b09157a2aec79c80a313ae192c58089d11ed62ea435c8bbf21a52ea665d8c8b197e162c7b589d71542192c55d8d25157a3ce40518b0113a2310c1738ecb138a363c68c8b0b16122ea452c8bff02b62cd25d4ccb50bce260c5d488e721a52efe60e8d8f197e322c86d858b00ca04d465a8bbf1a39275e65f8c8b0b163dac65d90011a5a15e466b8abb157a274c85d8cd91b1e3464822896716162c2455c8ab30fbe434c4c189dd176247cc67890cf1892078462290e719d13e067c089d0a14728ec5dc904512ce2c2c5848cf11f36312407a90a31889363e6c789d7130632ec5858b091a32275c3ef90d31be62bb455e8abb1752330c84b89d5190a274a5d4d045068634b44ee85791762336468e8ce908962f046db4d8f991632fc2c58f6a97c72fcc7c549d799762bb465f8c8b21b6162c67789d71542295c65a8be31b1e33a45d48cbb160632fc68c9045104234945858b0915de2ba455e8abb13a63ce485d80a3212e1e848738cc30bce31146968c490af20c0c68e89710e2a323a5d4ccbf1916275c52b858b196a2f8c5818aa11a4a2bbc5748abd157614fc78882569b1f2af455d8cd90af234b4661909713aa32144e94be3997e322c2c582e11ed5275e65f8c8b0b163dac55e8abb13ae32ec5f190db19de25c46f98d1c93af15e46968cc3212e275464289d29be702ec65f8d2515d62ba455e8abb132e2f142af4be39976436c677898d147e41144108e231976436c6778abd157629bc66b85791a5a330c84b89d5190a274a538c3a11c4529ae5228f9e977f32ec550904515de2ba45df8a6b0f1a33bc538864b160214fa576cc8b197e162c7b58cbb15da436c5f18c2705c21d246f98cee97c72bac5748be3197e349455e8abb17892f8e2af89969be728fc4c69045104232e46478e2b12e229bc6f949d195de2ba455087a09d5341144b38bad1d512bb66458cbf0b162bb45758ae913a202ec52b8cb512022f8c62d86cd132d274665f8c8b0b163daa84bcc51197e349455c8ab321a9411665d8b0b1612354c68c4a6b94d62efc8224e1b90aa386a80bca3f2085368e6d38da2a0e731447ff8cb71ef142ce85990ac9b833424670858aa3fb2814501877b23fa2e2c5bc90731b8140b64ed8c8713a642ec68a91ac96c32fb46138d5f1966338487c912d188e32fc6d98cc318fe41ac7258ae7202a2a7c5b08d95237e2ca43c0902d010a39d463686a7034a318c5828d711e152d8665f8c2703821c5481691671651392e6238c7f20d643e48668bed184e05946cc80091b2237e47258ce1061a46fc5944e4ba15a184c73a8aa121e640f438a8a2d165131fe87c8db31d12073c2bc8a95225a330c7bd8d39068632fc62390cd233237c465b8ce1166e2b8c5708bed184e31fc82e901502ca3ee46cc90ad001217e46858ce51dae48344bb8d63046e34ec72590a1192630d44258c2f130e2c9c5b08bc117561cc471c4c7f97da2b7c5568ae70cbe2a7c59a81a518c635c463f8d9899c72fb47e6869f1ae1350e68c8cbb9b6a32ec6458ce31a85332e55c9001156641326b6c9af20031df466190011bb235b26dacdb51b663a246659017212d43368668c8a93ab27544e889d71f093da66708d25952a34946454e3f9fba334c6d38da31c7e3da46c78f691c7e3f746698c41196e3ffc6698da71b462ea46208da72096443460b8a0f15462abc5598adf19a633642bc8cb713ce2de47578c7d1a5a3d7468a8b311d12333c5ea8bed067237f45e9890d23f639647e0869f1c8235c45f28b0f1d4144366d3904b188232dc5078aa319a633642bc89e716f23abc63e8c931eba34547448ccf067237f45e9890d22192ea65d48cd319b215e46208cb71a5a39a45984d8f9f0a3f446c78c4119b232dc2bc8fff188232dc6968e6916612ea65d48cd90af2310465b89e716f22e1451e8c7d1a5a34546618ccf19d62d0452685f913ea38f43b68e7b1dc63a9c5ba899506a63ad47318fab0f0e2a0c7904e7b96f22ea42fc89f51c7a2c8473d8a4d13ce28f479186c7132a013c7ac8ee49e47279c5bc8f22a21b44348dd4f699c7e369c6d18a3d1fba334c4fd850901fe3da44fd8e3f1b4e))) (q (q (ReplayFast.packedGroup 6 0x46dc5e14d9d9bb2331c6ce8ce1237e46dc5e18b289b3b32ec6da8cc315e234cc8e08d9d1bb232ec6618d1921e234146634d9d99de260c6684b99997640046b68b371732367450990b7208a330c68c912d21e204b486d9011213a2ecc55c50459976284c85b8d9d166e2a547bd8ed7176641148db8d8ea08b33848088cb31a3204b46e74a139b3a34cc670916d1abd36766ec8df1166e2a546ce8cbb166e2a545228a131dae3dec6618d1921e204b44ee8bad14c936765988cc71ef63b5c8e689dc93db32ec68c90f1025a435c8968bad2021284e5228a13025a27b2509ccbb1a7234cc68c90d721e2330c8e65143966e3b5c54a90a6a1b732ec68c8b37152a2f0c670901121b62ecc8a14bc39786363a86dcab31a6640445da9009151236cc74481cf0af234b26c7cd21025a442c59350119a6642dc01a8a6aa1c32acc5b383a719a6461c7b64b999bb22e646998ce1165237c48708b31166e2a546638f7b1dae47348df89dca1c32e646998b2919c246fc59b8a951a6634e409690e1147234cc69c812d13d9438676b8f7b1986327c4ee51cda3322cdc54a8911107a3f925ccd199166e2a5485b8b9921f233845948db31d12073c2bc8d2d19863dec76b91cd155a417448891bf21ad47366968cc323322cdc6288a95202a33ac41e91b521ad42de6ec8b3718a237c454a8b31198e42dc8e69014973332ec59b8a9517323dec76b8d1921c232cc69091c319dd2e666618b99197e2acc6618b67074e334c8088a891b663a240e785791a5932fe65d9001173234648788b3722523dcc8708ed6973332ec6b68d1921e22cdc556917d17314206800919921022cda55cd0cf22fa3dda559ccbb1bb22acc55c8cbf1b1e2b9c699901521b6284c8798d9d187241126ceccef1b3a192c580872f18da3334289829918ba381c6638c351472444a822cdd91572363c5738cbf1a66284c8798aa10c820e9c6698ab3202a330c822812d19722c2c5848aeb15d232cc89b90e904ae1cbc6358c5f1a6e3d4c3668e75132e11244738549237636645b18bed1a0e331a509cdd91b1e2ae45599015197e34cc5738ae315c2284c5858b09212e309c8f98c35214630e438a803520d6331c32f8e091a7602bc5fa8bed1ea61522851ccbb1bb236d465f8d8f21b633bc55c8ab3202a2bc48519097184e417c71d50a3998e428c66851f39bb232ec84b8c271b1e436c55c8ab3202a47cc66389f120022ae45598d8f166e2d248678ae7212e309c65f8d33142630e438a918f20d632cc550917a93e333bc82f8e3a969332ec6ec8ab91b1e2b9c559901523e6331c84b8c27197e34cc32083a71a3241141a18cb91d12284c5858b0915d62ba46598b4921ae2fb44f8871520d6197c69d884b21a637bc8ed4b49a002363c8cc8b3715722acc84051f3a002363c65f8d33166e41140968ab9156647cc6da8cbf1b1e2bc45a48cbb212e28e46138cbf1b1e436c6998ab915ce284c8898cef0e2a41ac65982f11a4e346c8ec4b49a31e30e48518cd0a3e7433c6598dff148a29044f890d6a147363c65f8d3313e2428c86b518f99762ae46c78ae7212e309c65f8d330c820e9c66990db208a32e45098cef231e21548358cb31bd6411a889ccbf1b1e34cc822812d1f3e2eb488990d6a12f36d465f8d8f15e2425c668511399763464822812d22922ed47cf50979bb22ae45598d8f202a425c6638cbf1a66411441091131bb22ae45598d8f202a425c6638bad148241140968a64a227435c4f88a4514de00d471449f19976436c4c18ceea14728a45d68a41197640046c78d191572466459b904512ce2acc7cd8a211ee632044f890a2a12f32ec86d90971c7633bc53790451042444a71dcdb51b1e32fc5788cd11b1e32fc6998e3b1976400455c8d8f15ce1d2462e8cbf1a6619041d38d19166e41141a18cb91d12284c5858b0915d22acc8f990cf1b122fcc3ea8fc722a62d24637906b1bfa1f7c6ed90d3186a2ec45e0844b1cb938ee4c190d698bb40046c79199197e34cc55c8ae7166e2ba45598aa118ba095c6518d89219e32cc4c1908121ad425e84b8e3b20bf36d455c8d8f156640546618cbf15e208dc5b1905f108e144c55c8d8f15ce364464d8e751ce62b6c2148e06a0bf157c6688cbb197e363c68c8d33208a259c5858b0915d62ba44cb88e71306434c86b8bab20bd38ee65d90db19de38ec82250979572363c57390db23e238ec8224d8f9b1e15e46968cc3212e2af44ea8abb190a274a6c7cd8f199632fc645858b21763daa713c9e7061a389a85dccbb21763aa46618d19208a259c5858b0920aa260c3ef8b1f13b9415665d90db19de415465d90db19de292c85d8ea919862ffc68c904512ce2c2c58489d7186a195c8698bf50cd627748b78d2516c5275e65d90db19de3aa46618cd919a634645858b0913ae309c5d480090abe0b2c7c0904506862c2c5848c3d0a922bbc4e84f819f02434a82acd1d12e20c344eb4d2597fe32fc6928abd1576421c76586aea177400465d8ea919862ffc65f8d1921b634945858b09157a2aec55c8ab313a63b2c85d86af0d3e41544ee8bed0cd63354869898319de195c4eb830d14d23472577cc2f096a46ec6cb8cdd0e622d8a5d4ccbf1a4a2af455d8bc49f0332fc6928aeb15d22af455d8477132e2f142af4ea9957a2aec84b89d5190a274a5ffcdd9157a) (ReplayFast.packedGroup 6 0x333c296909c9f9f29045d6912d1f9e02ec659509d9f36023c6d84b99966e2e6484e9045216e32fc6b7909d208a42dc5208bad17322cdc54a8ae515c240745568e0314822eb45718ae11f62184c739800f19ee475c8654fb199862f0c0078cf723ae38246598c351a7204b47d84e039f9e330c82e8c1b1c062d1c63986a7122a3f8a701cbad148247247e78cc3183643cc7018cd102fa418409691c31a3140766b7909d208a42dc5208bad17322bc480e8adb153e4054661912d1f9e34646da90f123ae04b44b38cf71bb630d48f5501d9ade427482290b714822eb45cc901d22ee35e431a8cb31a7233840968d9b164d407660d8fcf1986457c80a4cbfa39a330c65f901d1a3243c40968bad14823f3c8cc8ae315c220f47b98dff186a382420d8c5f1b5d407680e8a891b663a240e78579228532fe8e68cc323322cdc76b8911197e32028e6cb37152a3dec8e68ed69f9f472468c852d1f9e43c260dccb31a7204b453250cb95e244b46da4d6fa08a42745cc8b37152a35bc84e9045216e29045d68b99166e2a548658aa118363dec8e68ed71e6a4054736812d1b7a3dd46908d3900ea32cc66491c92136184c0b98c6d139e32ea736d045216e00d484e9045216e29045d68f9e9adf33bc59491c119863dec8e68ed7196641ec8eb841b18be2f0a664d1d70f4a30ac664841a9e6b2cdc54a90b714822eb48cc8a0f1fca288401a8f9f1eeb36f43d98f9a93db3f9c5448db31d12073c2bc8d2c9837427482290b7183627b46614ab99ee63202865d09d208a42dc87990cb213a411485b8a41175a2ee45cc8b37152a2b8c57a8ae115e22ae44f98f7519863dec8e68bc31dae003c79a8cf71ade382431a8e6ca197472438a8bad1b7d3dd68798d191eea43c2822d09d16ce0e9c6698df1166e2a546998d39104241145948a4918ba2cc46638d2d1ef647346af85791dae073c74490cb166e427469990451652317466391cd152a3dec76b8d5f17322b8c5708aa1142630d476c8e0921c61e945624a139a6637c484e9045165231745988d2d0af2073c7448d3910422d9c1d38cd31426411484e8d331652292462e8df1166234b42bc81cf16ce0e9c66991851b1e333a509d1ab131a34bc6c78c8f0f02333a865cf6d1c3646146978deb199d31766998ce11aae292469c8821025a2eb401a8db121ee35ac5368a671c4541166998ce1208a43645938d331a7204b46cd50459a664114670509d973237c484e8c5d213a432c5cc8a12a197432c86b4c5d9662284c4ee50cb9a66338486c90cb164d43666ab876f0dfa4362865cd331a7204b46cd4a13942641ae5498a8f034a2cd47398a9f0c263a42509c15500ee2c32682c6a721b72a4c54791b502aa01dc7f18f08a13b42745cc8df121b62cc466390b713ba2f0c0d28d911a0a284a84eccef165234846258d3321ae47046618a951ef642dc0968b99166e2f0c0d28d91213a34148358ed70a5a432a682cc6317de31a47809015161a2a7c5e78b131f7d2f0e59a8e73153e2f0a562c41b18564054664ccc9158942765cc8ae315ea2b84578800f19ee3cd484e50dba1b62e645718af515c22bc468c8d0521e2330c55c8a9f202a184c739800f19ee3cd484ece09213a35ba55ccb9915c62bd45708af115722cd26c7cb9915c62bd45708af11542339c55ccd79001e33dc79a8e0908fa39b284ec64d1cd9436e76c90db1a7204b46ec50db9a66472486b8d0519ea436a5e1c6132029442e6ce8b309db32d9c1d38cd31be225c466781cf0af234b401a8b30a0f733bc5948d211a6604b485b91c90a5a36726ecca3909b23eca718ce351c621f242758cd19f222bfc0f94c1398263eca826c2f513f61f626e0cab31b81387e70f8cbaa00340048264db599a236d2893cdd9224d428655990a0a19f40048674cdb9566190466d907b1ed537a65598de899df33bc65d4cf599ea32ea6b6cd6d1db12afe5598abe9e132acc7844f73a0023dca663cdd9198d3a3e5598e8e961b2acc5864e9f95663a7a750cab31d413c2e5598f0a9da72acc7694e9195663a42595cd6d16553b365598ecc9a132acc6844f779ada3dda68ccd1919752a265598a8896cf2acc5b34aff966e2a544fe8a031fc93e4659b8a9513fe28147f24d9d975a29047cf4b99973236747c88d39025a2bfc5598f9119c236745cc82f116ce0e9c6698df120f2442c69c812d19c22f0c1fc84d91f652f0e8e48bc3232e357a885cb31216e34b42bc81cf1d12333c8c28f6d238e2c9c8cb8d5e95ff2bfc5948ce12322357a57fd0d721f236cc74481cf0af234b457f51b395662d9c1d38cd323663db2887d10f0af1411685b91911abd46165379184a38f2acc5b383a7235646e43c08d2e9f2332ec6ce8b9905e2466459b8c51152a34cc68c90b721ae47245d68a410a5a3e7c0968dbd1a4243c43d9807519863e6c5108ceb1966470c6778f9121e6184c0b989cf18d9367665d8b9905e236747f391c719c246fc5949045216e45b46af51c79a6642dc8e490db238e32ca53accbb1a32452467791b7164d436e2968a4521b629d4536910b025a20847d982411c45442e65d8db51a322bc469183d919a1436e65d8db5148a346457890db14fe442c6da8af10cd63342885d10b0966334286dccbb156634646a2888d214a401c2ff858f02cd442e6a98d2b025a2ed4885504599c2)) (q (ReplayFast.packedGroup 6 0x339c1cd8ed7138a003c6fe8fcd18de37bc5ee9146976b333c8c291c69bcb27fc59b8a051ee632047c88cc3220e37946af4ab99f22330c59b910708ee357a8f3cf9119863464878874d13ca278c3c085771c1d46ae34191aaa20f28144ff910723ce2ae26a1cd431a6634645da8b991986441483c90b719de2bc43ef8db4a20b40246968a892209290e86b85831eed2e6683c90b719de350c6998b991bb232cc4c190d6a16f350c69990b7173243348568a431d4229bc0b68035147220846568a2914ce3eca51ccd431a662ed45cc8d19098a43c46b98cc31bb232cc33590d694533a845cc8d431a664334856816d14de42dc01a8a431452346451c8ae7155a2cdc54a812d024a36f48788075009e330c656905d149a370c22d8e16976b41e46a18d33216e2e6486690ad14863a840e68bb51b7a01d47cf8cef14de05b47144f9f9a86346409691c319652ed66a18d33216e07345da8b99219a42b45218f9ea0f3350c6998b992382330c6ec90d722da32ca6a1cb9915ce311c69c8ce1025a350c83c8c5d1abd41e686690b7222e42b46618a431bb2435c7cf8bb5236e2c9a62ecd431a7220846708ea1173237c48b6919118ba2ca48598a6f20f205b47144d43966e2a545cc91ad1be2350c74481cf0af234b46618b311bb235d401a81cd14e9350e6238db31512350c6968d5f18bb33845cc916d23222d3c5948dd918ba331a6a1cce11be22cc401a8d5f23222ca251ccea117322b9c5569199152631dc4f58a17165642aa881cae7155a466459b8a951ef6417474291031dad37665738aad23322cdc54a8f7b20ba3a141e890ac9f9f35dc8498cd09d432cdc54a8b9915ce2ab48cc8df11d422e647e78d3319c237640e68035164e43645944dd997323f3c6998d39025a3762750cb31198e42dc7bd905d1a663a146af8ce1215a0f448b689dc9f9f3f3c5738aad23322cdc54a90cd239242b47508fcf0a5a4722750cea114722ab48cc8b37152a311c69c8d43222e1b540968cc31b3a42947d9905d21ae1c6c50b8e17061a45245944ea19d42346451c90f1025a3d8a750ccc320ba3a841e890d69d43433485690f315ce2ab48cc8b37152a3dec7c8905d142e17e46598ed71d42309c3f4904717e21b5433c8d211dea353c559914a9d4335940048f3b1a6e43cc5728ae11a3e10ec1ec8ea09f9f2b9c5569199166e2a545718ae11f9e304c6998d19219a42b4659888f21f230d401a91e9111e2ab48cc8b37152a2b8c5728ae10b060f447bb905d0f4a330c72391c105aa1eac6778c6b122a347c21d8f0aa3d3435c8f480351a6647044c18ceea3d3330c7bd905d0bf23b5c3d291e8a1f32ab48cc8b37152a43e47a6812d09660f646a94f4d82ca28e46f88cb7166e2a547a68df502ca2ab459b917d16c637fc5f391bb1eee270c3d28e529beb330c7bd8fe7151237fc6d98ed71d122fbc6b281cf138615e46fa8b511b7143e686b83d120ba330c878812d1b3947a68f48d649827311c6098579039e3a246d98a8921f2357a729cdf516a21f2c72950f9988e15e40e78e891b662a246709191165231748b68b4e982733847e78ae7155a466459b8a95216634b4661905d07a2304c59b8a951a5a330c7bd9199155a41742fc8ed7142e34e40968a391be232dc0b28bef1aca00244e18ce51bea2d4487c8d39025a37c465b8ae315c2223c3d28db9186a391a87ccd5f21f2344c69c86d519c228e45718ae1186a33fc3cd86351c122c9c09380911651344e7a68c930f96394c69c834319c23084617879b0c6a344c6ea8b2717b62ed45e08e67187638e2609d0d71abe304c0e69197164d304e69c812d1bb1394e6098e5299ff2b8c5708e47184e130467f4fcf966e2a5457391ad155a2d9c1d38cd3233243cc7b68d33039e33842bc90b31a5a330c82e83d11abe45b46ba4db98f4a28e47a68c930f9636e4609cbdb18262ce25cccb991f9e3b6405d8d5e9db33f3c5cc8d331db22ca43a48d5e9db33f3c6998d3910422e646138a3f1db22ecc8f88a3f1f9e34cc69c812d16ce0e9c6698df114de3dbc7b681cf13d92ece4c68cac93db15e46968f63166147c67e78d331a7220845cc8c270c9612345948ed9131a323a7e7cfcf173242dc8f889ed176a2ecc78f8d3916522e9c24691c9148a04b47b14ba7966e42dc4f68bb3152a2e647e78ba1176a2e9c78f90f91b663a240e785791a5a330c7bd8ed71be232dc6498d3923e22ca467090d7184e46ec4e18b5121fa29ac59350fda1e629bc85b8a451db243f278fd0d714ea30348cc8cb3209a0b8423890f31e3e4472535c46d0c6a373480987cb202927b65cc8fcf216e47c486b8c2713da42dc5cc91f10a5a29ac6139011025a28e47cf50119a4233bc8088dbd00ea40ec6138dbea07743cc341903b208d27b68e483b1208e27b401a8cef1a4204b46cd8a7493db28e47cf812d1b7a348403a903b19dd29ae69c8b29025a29aa8f8ca39084a472461c91f11a4204b47b14fcf973237c47e789ed16622eb452090690e92306a834cb991f9e37c44f68b3114822eb460d8b991f9e37c44f68b3120d22eb461382e1017643cc8e48dbf20f541a66998d5f18ba1d2459449ed93da34cc6af8d2d05c21d2405d85791652073c51d90689f9f2e645b383a719a6330c6638bad14823464878812d12ce3f3c6998c5d1a5a2ca42bc8425039e) (q (ReplayFast.packedGroup 6 0x28fc8c38bb123923e6c38a89331f21443e8cb8b269f2305cc65649f394de28fc6708d39104227cc8cb916d1c362c9c7c8910f230e44b486b90471986446c8e687151bd64722887c9f314de33e451f8b37152a46b469c8c39221e33e45178bcd0d5e27cc5378a3f1a86338469c9199152631dc70b911b1bb205b466190ab225a2cac8c38911164e30846b6510fa21e446c8bfd0d71aea45fc0e7510f96ce0e9c669816d0e2a443c8594e179a86338486b89dd230e330c59391031843212c87dc97717c53e465378a3f1a86338459b8a95235a34e45b383a719a6309c88d90d71aea27748c38f91039e330c5938ccf17ea02ec425847721f6440a517caad153e2b9a8bfcb67074e334c8bf8ccea20f27ac7879046984b2b8c5728c249f2334e44b88a6f104226346564c2590d2309261bca6f15c62b9470d8e2b208e30dc1d08c2510d231226bdcd431bb2473455091650faa35ea502ca0516ce0e9c7c88cc3166e441c6998d2d0af2073c7448a2f1a5e357c0838c2119c22b8c57285a11cfa385c5b383a719a63e446618b37220e34cc6968579039e08cc67b8a4713fe2cdc5028aad16563794856919913c6160c7bb8f911986441c6af89e11769291e667871318d637944f18d5f13fe28145568b2b215a291c5da8c2119c22b945709185061a458c68f8a6d0876313270bd191165127866a1897723b1278e7c88cc3166e441c6998ce113ba45b46af4a2f93fe28145568b2b1bca42b47c88cc3166e441c6998ce1145e021c59491911abd28be59b8f911986441c6998a2f165227fc5028aad165637948568ce11a3243c436a89e313c2385c52391bf13b928be7c88cc313fe28145568b2b1bca42b468c90f10daa278c4f08a4b1c2d2ed64ff8a05155a2cac6f290ad1f22330c6968579039e3a2468c90f10daa27845b383a719a63db45da8f0f1a5d2ed67c88cc3166e441c6998d2d0af2073c5b383a719a63db461089ff140a2ab45958de5215a357c5da816d145e2ca25daca051f22330c4ff8aad165637948568a3d1a3243c436a89e313c2385a610cf91198634646f289ff140a2ab46138b2b215a43c436a89e313c228f470b4de59f22330c59b91071a5a15e40e78b67074e334c6f28c21199e2ed46af4c219bca3e446618b37220e02ec6af4de59a863e446618b37220e34cc6968579039e33846ab8b67074e334c6f28c21199e197c55c8b2713ca31246b58bbd1abe30bc5028aad1f22330c59b8d2d0af2073c7448db31a3243c41a189ff1a862d9c1d387a5073612d47bb8dfd1ee22edc6f78e37186a1cc469d8be916c527965b383a71f22330c59b91071a6634b42bc81cf1d1233846f28cd31842333c55c8b27185e28145568db31a3243c41a189ff1abe1e941cd84b51eee37f47b88bb7178218bc71b4c219bca350c5028bd515c62b9461089e5124e46cc5508e750d4e271400781a518ce31ac7998e7d1cfe041c49e82c31da62fec5828b5315ba39e411e918aa36727948d98de51a863e446618b37220e34cc6968579039e33848bf9167145a174c56d88c3199a381c0db90e7164d27968d98f91198634b42bc81cf1d123464878874d13ca278c5b383a71a5e070470751b3940a2ab47c88cc3166e441c6998d2d0af2073c7448b67074e334c8d98f6d23562e626f2cd431f22330c59b91071a6634b42bc81cf19c22d9c1d38cd31bca2ca48708b371f22330c8838d331bca2ca46968579039e33845b383a719a62a848ee8ccf238e45b46af51c79f22330c59b91071a6634b42bc81cf1d1233845a78a491abe46148cb91c7164d43868bf90e1199e2c9c32f91389bcb3e446618b37220e34cc67091911abd281659b8f911986441c6998ce1140a2ca45b4d1911abd404e54f8d4317e61f545b49012940b2d9c1d38cd31f22330c59b91071a5a15e40e78ae713fe28147b98c81153e37948a391dd199e42dc6a18ea123ce461452489dd17da021473a89c5034a31ac6318c2d1ae22c928f3cb67074e3e446618d2d0af2073c7448d2f0ce227fc59b8a051ee632047c88cc315ce2a7c6f2914723ba2d9c1d38d2d0af2073c7448d2f19a6479c6674ea196ce0e9c6698f9119862cdc8838d2d0af2073c57389ff140a3dcc6408a9f1bca451c8ee8ccf216e3a248d58d2f0d82479a8a3d0b715ce3e446618b37220e0b846af50b79bca2b9c4ff8b37140a3dcc6408a9f1f22330c8838d2d0af2073c5b383a719a642dc7c88cc3166e441c57391470e92357a8a3cf9119862cdc6968579039e2d9c1d38cd31eda379457389ff140a3dcc6408a9f23ba451c66750b7a2fe333c6af80bb23bb47746a15079966a31647044b999a5e2ca436091e6a28f2b9c4ff8b37140a3dcc6408a9f1f22330c8838d2d0af2073c7448d1921e21d344f289e316ce0e9c8bf91671a5e0704707c87d0aee383a5dacf9119862cdc8838d2d0af2073c3a482e122fd439e7c88cc31a3243c41a18c2f166e441c1c18d971a6634b42bc81cf1d1236cc6708d5716ce0e9c05282c91ee231246b590e71abe088c6fe4de59f22330c59b91071a6633846f28b2715ce34b42bc81cf1d122d9c1d38cd31abe45b48c8859f169e2ca48708a49176a3e446618b37220e34cc6968579039e33846f28b271abe464459490e10b3e249457389ff140a3dcc6408a9f1a863a2468c90f106862d9c1d3865f22f6) (ReplayFast.packedGroup 6 0x3b366238af11b6a2ab45738a2f188e34cc68c8d4315ca2b843af82e11d9a2c6432f91c912e23efc5568ae705c2350c5178bd3188e34cc5568ae71a862c6432f91c912e23b34170875f145e346459b8ae515c227140d28c6b23f63f346318ced185a42845ee8715164a35c486b91cd2302330a5e9ce75188e34cc58c865f239225c47668d19166e2f4c850916121ae473466190f1225202f47b98ed70eda38d404290469f7f3efc79d8ced185a29bc38a8b2519c6435c52491cd198643c44108e289c6b1e042bb8e34a30343c489480bd1ee6460476b4b199d9a2ab457382e10ebe350c5178c471a6634645728ae1166a1a9c4e2800f034a319c6358fcd18de318c6768c2d17ba3e2c5378b25186a35c458c90d7184a29248e690471986215487888210ce232b2766c75f1a862ab45738a2f179e3f343ea89c523e946866a18bed155a2b9c5fc91a0988f311c6af8ecd155a2b9c51789f31a862cdc54a91ad1a72259c5728ae11b2a3b345568ae7145e2fe462389f3147e350c69c882117aa2d9c1d38ae515c23e448d582e10ebe34bc67686c104ae1cbc6518c5f1cb239d45ee851306263e2456e8c35146e388a7c8cce11f22465c5934d959d1236540e782e10af233b469682571986328c62f9161234e47146ba4f91a3322cdc7668a0f152a27cc5b383a719a63db40e785791a5a330c7f28a21147e33848d68f9122da35d2766cc4713e6338459b8a95235a2d9c1d38cd31d9a42a46238d5f19c242cc8dc8ce11aae34e44108bb121ee35ac5369016a373465c59350b399c2311c766916d15ce2cdc54a91ad1a862d9c1d38cd315c62b946ba89dd169e073c66190b31d12440c8cb8b272372309c043830d1a5e333c2d0810712ee39f467d91d8a1533db40e785791a5a330c6ec8d5f22da35d2798cd4317da2b9c0b28d9913863cc40048d0b15ca2b84907888f215208dc2898d1f096a00a47ca91789d9b311c4f98d43166e33845b383a719a62a4c5478ecd188e27cc6708b37152a46b45b383a719a63afc7b681cf0af234b46618d5f21ca311c4f98b67074e334c75f8f6d039e357c2bc8d950c2628fc6a18b37152a46b469c882112ce37c465b8bf30faa44048b68ce0a20335d48808d430faa2fcc5b383a71b22342c7399165184e07f461a8b551a5d44063f1824d20b6324c18382370f964402872d1cd22da35d2766d0151d1e3b346618c6f138a34b42bc81cf1eda2a848d390cf2102357c8b689dc9f73350c05d8fb89d7f311c6af8c4713e646ac3098a3f1a8634e44108ce116ce0e9c5728ae105c231c45658c6d189a271451b8c6b1a3e30c42838ebf21ca2ef46fe8b6d164e1b0463a8e2312e23402623c9f3147e350c69c8967188e37c465b912d151243cc6618db31d12073c2bc906721ae37648e68aa1167e350c8968cc320ce435c6ec91cd0faa27cc8798aa119c22ab489b8ab3227544de5e79137237a144c8484b3fa02a184c8c5823720b6324a833d12d198627cc8799067225a330c4f990f3188e2a248668d390daa33846a19199166e2a5459f8d4317da44b466189f321e62a847258d4317da311c5448db31d12073c2bc8a95225a330c7bd89f319c2355c69c83431be232dc59b91351dae45fc55690f3226e2a846a18ae515c2364479d8e9b19da411c5b091d2a2ff00248db91bb1ae22c9c6498c49126645fa725d0150c26392c63480091b2239d4565868323a6411a59fcae7185642b48818aad1c961a7c82e8c5b149a285450b8d7719a22e1459f8ea520ee0ce453690a1212a3132833d1c920ce350c5f6912d198605946cc80091b22358c881865f23f1419e57390672029358e6f88cb7188e2a246d98e89039e15e46a18bed02ca36640048d0b241e08dc6498ce11a720d0c4bb8d6317c6428461a884b164e2eac5e0840d1c8945fe1eb89451b2d27ce51f8ce11aae34e405e8d4323322cdc54a89f31abe44b46618f7b22fe386c59391a519c2386c593917f13e6357c6a18d5715c62b9461388550e2a2d8482391c921ae021432f8bb11ce643dc8d486a6a34b469482e8fe514423e4486b91351dae419c8e4893307ae38c2833cd4317da2a7c32f906706ba144c8848d989f2334e44b38c7f97623e6a70dd17f13e6357c8968cc319c2386c8e4871513e6357c670912d198645fc70d91c914de28fc69c882112e238a270dcd4317ea212c32f8e4f0c6a47348db90d6a2ff27cc6af912d198643346708d57166e2a5457390ad1bb22ab40b690d720ba46948db8b26a34b29bc51f8d39104246946b58c49074238aa4f9ca6f19c2355c69c882113e645fc70d8c7f1f22342c6729187147e350c69c882116ce0e9c5718ae117ea212c23b8f8b1c8e25dc613899d220632b466186c1222a34b28c3cb27230e30da7c8cc7f19c200246159187232e2c9a615d12d1986443a63fce1b22fe27cc5378a3f1a8634e44108ce10176477432f917b08ee2cd459386a7230e319c8969131198632b48e68c7f21ad386e8bf89f31a8634e44108ce115c62b8461a8e1b19c230ac8c39197164d30ae8bf89f319c2355c69c8821186d386e0049197164e461c8968e1b1986411c4ce910f010a197c6158e08a21f2b9c6ec91031aca435a61bd0cd1bf2364451f8e1b208e267461b8e9b02da42b28bfcce122da33e46708b37152a46b469c882112ce30e48bf910f14de))))) (q (q (q (ReplayFast.packedGroup 6 0x6946358ec9046e184c87590c317122c4c7d38bd116d60ee46944effa1d638268968d5f1c11433e8d68f77188e2a846a18a93151e433c5f987d5168e35f4353800f1dfe3c245a88237179e404c7f78dd4a19f46b48678b69239a330c8af912c96d32b848d690d71a662da467050cf966e2b8480a90cf198642044ee4ae1a35a2b848da91ac95c32b847bb8c47154239d468291ac9ceb184c73a4ae1a02a330c4c1912ca35b39cc6778c4b165234cc5448db31d12073c59b8a95235a47046618f77188e2a846a18af515ca2b845788d7b1ce62ca46778af122da36d26bdcd75239a2fcc3ea8db51af647d46be906b23ae27142898f5118e232027bbcc471ce60b843258b29196544b6578912c98ef46645498f7718ed311e5738c4719863b346b68ce11a66470468c9117a2ba445a6b6d19123813dde7bb83d1122235b48554f7795ce2ab48cc8b3716563ddc2c190ac9d9b311c6618af1225b36d46af912ca38339cc5948cef1a664702623ce7315e237646238dd91ce63b348818ae71aca3f8c19a4ecda1ae34cc67091911651311e6da8d5f19c22ca48df90d6990337b414e8ed29c13330c7044fe389660f647f14e739ce633e46404e739ce632046238d331d9a32cc8668d1923322cdc5718ae5208e39cc6a18c4719663b3469990cd1a32466459b86c11c562b9c8568fb9198643c48be86d510422fc48e48c351902311c6598d331ce643343608e2b215a34647dc8cc321e21b544108bf12392223c5738abf00123cec67291271e6130d686b85831eee2fcc3d28977191e30d47275047a08e1fa488e8ae7215a3ee408385a1198639f4878917d02d61b544108ca31a6e2afc86b85831eee41e47e54bf18d8228fc4b88bf1146632b27dccc471a662b9c659910f1bb20cd486b83d909663f8a715ca3f1ce632046238cb31d9a34cc8cc8b37152a2b9457082e118da28dc5828e2b19863f9c80a905d0c263ee45658a1923921a9c4e289711fc631ac6568a7f1a3e17ec48985071a8a45148504abf9a862fb40b28d989c57346487888211c5531b65508a93151e2b94570886f18da095c3098abe9ce7350c6408c47196634cc8668a9315ca2b8463b8c271ce647747398c271902311c6598ecd1a6643348cc8b3715c62b9488e8ae7215a041c2d0830d1cfa47240b58713046634dc6358cf7221e449c6618f3122fa290a8eed047010e1e0485591c91542197c8ee8b35138a31ac4928d1ea23b2b8c5728ae1010a2a8474d86a7138a319c6358e7d037e347a739cc271a8632046238cb31a6643345718a9315ca31dc0b6871510aa42ac8e49047010a2a8432f8fd923ba1a9c63380e91cf932066238cb31d9a34cc8668d4315c62a4c5478ae518ee43cc6408c2702da1c5442a90ab2392411c042865f1ce61a9c6338e7d020e3c22640c98d188e34cc7668aff23322cdc54a8c811986417450b911c9f73350c32f8fb8a0f334cc6a18c3512e241e45f14c81988e34cc8798a6f147e346487888211c552bfe59b89fd14062bfc6408f732232330a88ecc471a6643cc5378a3f1d9a433468c8a051a86466459b8a95152631dc88e8c471a6643cc5378a3f1a8634646068ae71e4a32b46c191c9164625dc8818cc321e210ac8b54b238cae30d46068c47196634cc68c8d4323322c8c60885832206435c6618bed220a11dc727511da156447465688210bf6244c03a858721e23bd476e8f5719863dec82e8a1907aa086c6798efd0faa197c76b91c909d638c42bb8cd10f8a0ddc49b8f2c9dfb281451f8c471a6643cc5378a93219a31dc855911d195a17ec77a89131dba46647668a95166e346441090f11986417450c821b19e60f5480a8f7b00ea3d5c6598fb9239213ac718857719a20ddc49b8efd1ebe1f1476b4fb9a3ae3ee4704d1cd21ad44766a18c47196634cc5718ae1186a25c48e4865f017644747048cc318b145ae8b591169e4b30345738a11140a466441085fb1226161c7b28cf51dea3b747928ead1e1e2864679821aa23b311c69990f314de28fc6a18cb31a3243c4410911d195a360c61a8657239234ec5fa91049dfb311c6998fe7151236cc74481cf0af246647668a95166e417450c8a93219a31dc8558a3f21e632cc6a18df1196e30445f991d7239225c46c185fb1226161c77e8edd1e4e3cac61d8b5f209a428486f905b060a324c7a78307046e1f2c73051d78176475c62ccc5917852c8e5738c4719663b346998d191a8630d432b8b231986440c5f991509647350c59b917d220a3ddc5fa8d4310962c8a83cc97723913b366238d331d9a43cc5568ae71a322cdc6289199152a32cc83c8c27223a07f405d88210bf6411c8e490f11dee1b046618ceb143e288c2bb8e2ca0f3311c65990791a663b348798a6f147e350c5568ae7145e30e432f91c90e2a45844108cad0d8244c48a69046a2c3311c6998aad15ce350c6598c390faa34648788cc3239a458486b4c39a0f2311c6998ecd21e629bc51f8d43155a2b9c5178d1918722bd45788b3520d61a9c4e2800f19fa318c7a88eff18ce2d448d0913121ae361483c8aad15ce28bc6238d331a3245ec8ee91cd185e0e6c23b8cc3163242826c2d1c90e2a32b441090f1198647345f18d851f7637b258cd10521e22ec45e083431cb941e66a18aad15ce28bc6238d3315c62b8461a89712392197c65980bb20f1) (ReplayFast.packedGroup 6 0x3daa74dcf6516661e0474d8d2e9baf2bc480283a719a634847b4902d1eda2a8c66c85791a5a330c5078b4110a22ac45578ecb0d5e3ce40078a3b1ef63e6c6e58bad168a469c6a1512fa15610fc897830d1c0d2cce4c68c8e9c0f2bc46908f69200a0e9c6698cd90af234b46618a0f168203fc21f8e1896032bc46459005074e334c6908f69205a3db45518ab1155e3ce45fc8ce116021ee47b54b01960221c46908e070d16431c5eb8e969dc3322c5788d211ed240141d38cd319b215e469684c51a3235cc7948d9b1a862ec463e8d15198637a46708a57196a328c8438c93005a0dcc206905b023e121c3d98f2b1e323bbc7708f5b1666375c5c68b8b142a39141c18a610cae333c6778a311d862bc480283a719a63db42f38127185e2c0c7448d2119b215e46968cc31ed243541358e070a8621c47bf8cf718123bac6b050d595e234847b49005074e334c66c85791a5a330c86a8c2f1a322cec67a8d531a4629f46028e15193a289432f8977141a368c82489e907a23acc14d8faa9d872ac45578f1094632bc455b8ab51e213bae6fe89770536412250acaf1098a348468c8d73200a0e9c6698cd90af234b47b48f291762366c6db8d43091e421c795905b192540166908cf51b81350e5988f7918a2350c7e8912a968b2d1476b8fd09bd327f45018b409897312c52b8de8989f2bc466c50019b4643548008a91952242ac6274a2199de2ca46258d089c432ad45578cc5998a4352863d0c71915442e79487d52215350e5988d431ef22adc55a8c51216136f657886af06823b3c6ad8a9b154e3b2a5a0cfe51fa22d046758b71956e2ad4858519b9fca466c7e88b70a11f322c5798b29211d3ca6645812d098a348468c8f291b7a1ecc5868d7314fe354c670821f1ed53ca6645812d1a4233847b5812d1a32348c14e8f28944f2e547cd4f29947604b467a888d1a8a34646de87b3098a3ca40928bb91ae6416c5d88bbd144e38847cd8a21200a285450c8eeb14623b0a802caf1025a348467a8dc1074e334c66c85791a5a330c59d888d141a27566908f691406275259dcaf11a4233d46e083a719a63da48078da6a3372adc55a919a93ab3f944ea50c799c2423a53ccb071a46346253bca7714f2431a804cb272012370252ec9e714b9449611791249d0735447414a0b9416401459d4e2193ee388254eca9d18452ca6594858a99c333842c55169947645a2673caa119cd410e51f904294b3195c52c4a4b9496389a789ca3f1e2543761e890dca0b728ec82d520593ce48127edcfdb209d3e166d38f849fa3369c7e850d5a1aa3142553caa715522ce259ecd09167a162a6a1c9fb1a5a2cc4620501794da405a645cc8b15e32bc46a18bd5188e2a4c8e08cc3239a433465990910c26144c18990151b122fe45178bcf0d5e39bc7e650919a86473486687d5152647046618c4717aa2bc484891991ce62a4c5948d3322ca2afc86b8a3b19de312c5448d431b663a240e785791a42259c6f88cb7046e416c6495199a3322a4c8e08cc3152a2cdc556905d1432285c50a8c4715c639cc6778c4b165234cc54491cd219a350c3ea91d7207a47245f98d2104fa10ac8798af51b12462c1a08d0b15aa330478387e321be42847c98cdf189a2c9c58382cf1f1e2b1c6e65091a02a2fe45178bcf1ce2462c84889c50b5239ba659ce7315262ca46594e6f851e39bc7674ac7958e16328b2ca932382330c7398cef239a43346a187d523ae2fcc57a8af10012342c7a39165232e37b2866cae3152639cc6778d210daa2ca469990cd21e6441c8564ae39ce62a4c5948d33219a47046618cef1a422cdc54a8ae315ca2bc45738a931ce62ca483581fd196541ae0428d43239a1f5454991c119862b8c572906b178633f43538d8918ce3faa573cae7221e42b455685a1001236d482e8df9020e39f4613899d1f9e47228e6ca932382330c7398b291a6633bc57891cd1b6a45b486b4a9395262b9c7f3910318ee2a3c6614fe79fce34e48968cc29a733f9c69c8a9315ce2ab46a18b37152a3dec6ec905d1d0a357c65990d7215a30ac5b080091a163f3c8e4851921f53f3e8cc8a170daa3f3c8794d3995e234e46da4fe78fbe24548798a931fce34cc86690ad13d62b9c84f8d4322a63f9c69991c915262b9c5568aff1a3228448798a0523321b5433c86c7132a131467a8d231aa63c6476f8d73141a2c3450a8a1921ae337c0b290a11072301c64b509fa20e427c08385d31b5a22bc6fc8e9e9fcf46446704b0d976233c2549cd4315261f545868fe716862a4c5178bf91a861f545ea86af18de33f4007906b1ce20c4c2578ece968728bc5fc8d4315261f546238bd516862f8c8d385a9138a3b3c0a68fc69fcf44b46618fe71526350c6f88cb7202a184c86d8a3b1abe32cc5448d3919c236cc4b38d571d12073c2bc90d920b62c9c6498bb1060e08dc3e58cf11b1231241a08b1b1cc92c363a4906b122a22bc58650dba25a330c80a8d5f21b6435a549ca93196638248df8ce0951f277486dd0db066a2afa549ca93151e260c68c915f232224544578ce1161a34cc74890d7239a445c661508797d2421a879cc4721e634cc7398b2919c246446af4c47988e3ddc8d68b0115c22fe467c8c6c95c32b848d68c47219e3bfc8678aad235a3ddc6238aa11a8630345ea8a9317e61f545a38d7d138a)) (q (ReplayFast.packedGroup 6 0x13146ac8af1200a0e9c6698dd71eda34847b48cd90af234b464f8d4318be31bc007912f19ce333a6accef9193235645788c99200a0e9c6698dd71eda34847b48cd90af234b464f8d4318be328c20d912f199e40b47448d19098a44fc16e87b31eca367c7aa8e1f1c9a2bc46909005074e334c6eb8f6919b215e46968c9f1a86317c6518c99227e3a248978ccf0f663d546b0902d200a0e9c6698f6d1a420a147be90c69ac337f414d8b7b1fed39366b98e4d1a422dec7fb8c2f1ac2431a726cdfd050a152c7264d59a0922fcc6ac8dfd1e52453c61786351ae62ec45e08fa30f663d6c6db514f9a4235848634e19991634846708d191c32021c7b591c319dd38663c98f191932386278ccaf1193240141d38cd31a423da466c85791a5a330c3638f1921922d044f4914e9e53322c80283a719a6375c7b68d21225e333c670888f1ed53df65818c091ef9327e7948c9e98bf2bc46eb9005074e334c8978ccf1eda34847b48cd90af234b46618f7b1d0a40b48438c5f15622abc5078aad1fa22e944e98ecb1d162d04895811f0f66271465b8eef1eaa324464990ab1932382c4bb91fd1dad2e965788d211ed23f446288f79196e40141d38cd319b215e46968cc3141e2d044288ab1155e3b2c3578a3b20b63e6c6498bad210e350a62fcaf1200a0e9c6698dd71eda44bc667902d210e348466c85791a5a330c7b48c5f156e2ad45088b7121063a2c5a08c51138a3de46488cb71df2324c5d2837320b60b742438af11916367c4f48c991bae40141d38cd3225e333c51d8bb91eda34847b48cd90af234b46618de91ef63a146708d191676131473187870a663a0c5c28b7d16ea370c8768a5f150632d46028c4498bf2bc48958cb718be375c80283a719a644bc667902d1eda3a246908cd90af234b46618d191ed213148638b030bce3df45d18bdf1802302450a8f8b1dd635ca705d02d1a423e2c5ef8e0b218d30166028e0a98bf40141d38cd31bae3db48978ccf205a317c6488f1119322bc480283a719a6375c7b6912f199e348486385e7205a317c6488f111ed228c48438a3b1d1233642bc8b0113d227ec6208f97196e324c7708ba51f7a2fd46008dbb05ba3e2c7058d9f12ee02bc7d28e631daa1e4c5bb8b211c7a34bc75b8de296032bc480283a719a6375c7b6912f199e40b462f8c911e2234847b48a31210e33642bc8d2d198637a47bd8b4116022bc451d88511a423e8416e8d9f023e3bb44c68f69200a0e9c6698cd90af234b46618f7b1d0a2cec07f917522b23a0c515837703692c066778b011fb632dc8ce8c931dc2047c3d98bf51dde3d547c591fd12ee2d12761caf11d8544ae6908f691ef23f6c6288fd099332bc46909005074e334c66c85791a5a330c7b4843f07a22d02648c48d0cbe2a84648851319313c465788d211ed228c480283a719a633642bc8d2d1986368c8008e2115623c42816cd21003e431a897caf1191628ec80283a719a634847b48cd90af234b46618ce11a3244bc8168ef922562d0421f919d05ba367c85e830d1ed6470c677519d887e4322895caf1191634847b49005074e334c66c85791a5a330c6f4912f205a3be451d8ce11a320f44895919d23da26545258cef23863daa8cecaf11a4240141d38cd319b215e4897902d1df20f447b48d2d198637a451d912b13d23dec7428b3b1d0614cc8a78e62a3db0f444f491ed229f265433c8a3b177233d47d18fa1229e4672895caf105ba367c24389e91a423da480283a719a633642bc8d2d19863dec7428b3b23da398c2998e829df32bc46908f69200a0e9c6698cd90af234b46618f7b1d0a368c8008e2114372adc85589d2a05b322c8979005074e334c6eb8f6d1a42338468c84c5205a33bc4b88f6b05c2286c690902d19de25c451d82dd1eca3be4536898d1c453be65788c8b1a423da480283a719a633642bc8d2d19863be45a08851225e44ac6eb8e89205a33bc68c897105ba3d9459987811a5e02143d98f5b1e56047c6708f6b1eda33d42628c451a8a0e845ca8af112e234846eb8e891ed240141d38cd319b215e46968cc31ef629641648c2f07ae112c70a8b451bfa30cc88582e11ced2e5610f8d729437286c5ca8d7f147629b450b89131acd286e6228a79143633c26bfcaf120b640141d38cd31bae3db45508a3b1a4233642bc8d2d19863da45a0912b142221446bf8cb720923e6c649910b17422eb48c68d42942f28ec5dc8a19142e3b9c5cd9155144d3be66458d21205a33bc68c897105ba3d9459987810f663d6c08f8ef91e5633847b58cf5098a27ec5c88c451a8a039c1d0821f1ae6296416480191c2a30cc5288140943734642628bb1043e35ca5c8c2dd1eca28ec536898d1c452e565788d211a3228ec5dc9005074e334c66c85791a5a330c7b484c51f4643247d08b9517222d0407a817301ce29e46228a6d1c46244c7738a1b1b8540b66458d2119c240b47b54dd795e234847b489db190e3834858502da3863462897cc8b1a42338468c912f19de470c7b5512f95e234847b49005074e334c66c85791a5a330c5078b411562274c5578f7b1d0a44bc57889711a4240141d38cd31ed240b47b68aa31d122ac45578f39001e375c16e8e9b15e2322c6139005074e334c6908f69205a3db466c85791a5a330c55889d3155e3dec7428ce105ba367c70390ab05c2) (ReplayFast.packedGroup 6 0x373a8b4d1691b9d3c4e54c8f12971f2e3c6e750839aaa420a864cf692191437686e8dce9f5b35547d6513f9ed244fa79ccd551e713a967528dce9fbf35547ef49db9eda276a74ecd551d392be66aa8af89d1735547454d9b9532366a5e2cd551789333e66789da99d735546754f7b9aaa3dea821cc872085299654c8a649b6f2b4c6db4dd195a637427d1cf691f453e867b48fa09cc73ae47314f159e2a397a72ecad31cb93e6e7b48f9a9b2f2b4c6cb4e4595a63912714cc871c51323e6438c8e9c47321c7114db1953228fc01a8db09fcb3f945054b5b96b6338282bc5f91e2a373c51e905716f2279c5c28bb714ba38f414d8faf1499281e5938ce09fcb35545008a071fc9424e8498dce96b72d6c6ab501f990e407a75ecdcf131a25c475e4b5b960e3122662cd5519893b2e6aa8ab1155e3b2a569c3431b9d321e4108dce95e709f46e74f6992ce373a54cc12d1b9d3c561008dce9d731b546e74f799aaa3de2758cbad14822992526ca4d147a1b547318eb10f0e3c5475c4fcb90421b541868fca93b735544ed4e71952e2a647384c4598923112847cce11ed534666e789671aae2c9c5868c48960f2c1c6264a7794ee34628aed15d1a31434e8698d189a5734ac68c4c45988a3462803d0071a3135566aa908f232e3da2847cf69211e46446aa4d218f920ddc75e508f9ed22c9c8478d2110422bcc6438ad31ed22c9c84786571a420d0c4108967025a2d6c1d38cd31aae2d745678b0718922c341d08cab1ffe35d46478cb716de309c6cd8a5917562d946178ca917d22bdc7ea8aa115462a447ed830d1aaa333c21d9211049a157c8378ac9132d2bce80b8c4c95ef2fa457b8acf15e61abc384920f1bda421a643cf6922da3552569d08f1ed22c9c6908967025a2d6c1d38cd31aae2b4c57b8acf190e31345838c49161a3edc5378f6d1a2a32ac63e86571b362d945d58bed195208bc7a3824d0d0e2ce27dbcf691a4220848214b399bce2ce404a8fb69e8f2fb457b8acf15e6342c7a38f89241a37b2643cf691a42208480b4e9797aa3a5a4edc9db190e38348584f7f80ca3dfa628cdc713a53de67bc8c511fa23b424f5c9eb046a35da6e5cdcf12ce372a681cd091a0641f46988c4897570b241a1864f005a2eac68b8b8d1c892a6e54d8a971d9d40268048d1895572aac5528e56983b30740328ce908963812625c21f053a434668c8a771b822cf48688d56a18f312c8634dcf9a4233847b58dcf225641ca6d8c4d91b6144ae6908ce11ed634848958cef23863462895d12b147640141d38cd319b215e46968cc31a32327c59d8cf5098a29bc53c85871eca3cac6a98d7319e22c344288a7b177a3b042e489d51dd129e668c84c514f2195c6a98d7294f3327c5378a3b131a388a6a9cd19053a087c6a94cf19a32131463f8d72a257244c2438d2119c234642628f6b225633c453c8d23188a38fc6908d19202e470c6774e3f853a35ca895cd19098a2ec46b9912b098a34645d8821f1ae544ae14e8d5294e328fc5385073a00a0e9c6698d211ed23ffc839912a95e32bc471f500f95e2403a839caf120e53ffe5788ffe9c1b2bc4706508395e2420a7d6caf11f593ce65788f3899af2bc466b4f6b9ed6322a6aacd55191533665788cd89d3b2bc474e4af995e22be2745caf11d1532d665a8c8a978b2bc45e24d1d95e23472765caf11d9534565788d1499572bc4655512b996e2dc48954dcf9b9e3462582cb050bce3e6264fcaf1200a0e9c6698d211ed2327c6eb8aa91ffe41cc65b8ed196e23f6a554cc8b1a4233847b58d1915520f646a94aa99916348467084b31ed532365eb869f191a2a945548ed09e8b3d1479d81db0d6a174454e4dd795e2327c80283a719a6375c7b68d211a323da45588aaf1fa23eb45518f3920e600247808af11bd234847b49005074e334c66c85791a5a35c46a18aad225632dc64f8fd120e6375c7b68e8919863dec59d92191dad37a66458af11a423da480283a719a633642bc8d2d1ae2350c64f8fd120e62ab48958cb715622abc79c800f1f5a00243f185b51986283c5a08dd71eda2a8c7448de91ef63a1459d8cf5199e2fbc5788d211ed22ac45578c430c523eb40048f39154634647808bc697df2fbc7ee8ed71fb239c490b91bb143a34bc6058e831926223444c89b103123bea5f7caad17de2f3c8dd90249e032f3c7808fc1079a354a6b8caf1200a0e9c6698d211ed2327c7e8907315622abc7d680091d16375c7b68aa317f234645ea8bed1b3235c42638d53160a2b7264fcaf11a4240141d38cd319b215e46968f69193e350c62f86af225e2ac45578ecaa25f2bc46459005074e334c6eb8f6d1a423da466c85791a5a327c6a18c5f1a16157c3579083225e333c7448cc31bd23384651865f12ee3be48248c991e523c6470c8baf227e34bc24387b31eaa3fdc6178b7715e2322c617913f023e28ec6908f69200a0e9c6698cd90af234b46618f7b1d0a338459d885122ae03fc7418189211a38745bd8c331bfa3dac283899696ef2d045bb89e916423b946f18c311ed60e344cb4ff795e232646908f69200a0e9c6698cd90af234b46618de91ef63a1459d8ff71b562de45bb8e8303122d02651caf1200a0e9c6698dd71eda34847b48cd90af234b464f8d4318be328c20d8d0b0fc61abc841912f199e28ec7448cc31a32))) (q (q (ReplayFast.packedGroup 6 0x33642bc8d2d1986336c3578ed31ed52d6e6678b5b13b62c0c5958cd90af22b7c5f68b2712663f2c6d18aa118ca3dec5db83d71cba2e745d18c8d23762c9c7588b2712662edc1eb8e5d177a3dac52c8c44a377369c78a83332376324a5adcc6b19de3daa632cbed17aa1f546328d0b234d3ac649990171d62410c5ad8a3314b20b248314fcb9f962c9a508ca1122662d02844cb272112481482b8b4098d72ca48df8ce09f17276c2f3801f16062fb42468aa10cbe3e2c3578c6b1d923b4c5828c091f4e1ad25d5c657202e2eac5ad4a6f94de410a622c4b307b231127e5c9331f952c9e5938a9914752c9e5938ffe947733645938c7d1aea46dc2bc8a3b20b63e8c66c8c7d1aea2fd48058a3b19b215e46968cc313fa43247d08b41119627a4731500ba016368a7d1cd2d1986324c5f4900b1b4627f48648fa31f422d0407a80e713d243748038a83171d31be6c487d51a17342c6378cfd0fc6003c738500ba0b633642bc8d2d1926330c11b913f1ef636243ea8d0b18de33f43f1800f1ce339c48058e8a9b472cac66c85791b4633147108a1aa003280c8004cd399a6313a7ffccd31ffe32da4edccd313b5371e5018dc699b3334c66c4b3196623de2667ccd3199d369e6d38a031d05324e6498cb6992b325465b5093a12642d45a051b799a63de466c85791a5a2cc2593cb27236e19ac8474b27964e281c53e908ea107420c0b2869f19a929f653e83d921a53dee6698cd90af241247bd4af199a633642bc8a77209334b46614a7799a629dc66c8579198a2bc48244a0399a6280a6d3cda719a7334c53bca77074d44fe6e58c4b227d27f621f83d11681336e87d8f7a989724445a04a7794ee312c66d4c7d98fa32da501ca0319b215e2501ca031a5a330a501ca0313fa466a595ca011655369e6d38d55201d29de53b8cd90af234b46618fe5196e3de453b8cd90af234b46478ccf22ba288480486571a122cf47cd9008967b276c5368b3c94ef29dc6e08d1922da336a68cccb7201229dc7cd8dc122ba288432b8c8f18fa34646ba8b4f1a3a335c4ee8cb71ef234248ae8a210cae29b48ae904314412cf68ae9043144129b651b8a6d167a2d6c8638b0f1756366c2f38c931db62cc27cdd15d144229bc8214d199a323e6c5368b0694ef4574510900919b629dc55b900919b629dc6698c8f1fbe34747f28cc313ba2d8c8ae8a21147e31fc60c8bb10cae36c47cd90c7198e28dc5eb85e7178a08dc5f48edb210e2e8c357834118de39146ad8aa6956f2adc6618fe4956f195c69689dd0af22adc7cd4fdf8af234b46618fde9db72fa400f82371db6483a892c2372249457666d915d23223702604cc091efd323e6478dcf0e2a336c8688a209b9f373c8048383203e434466d501fa03e323c75c8a2114922772868c8af122a4342524ca6f149238a26e7d01f191e3ae44ee8dcf144225c45378715149238a27bdcf7b168a3b5c76a89fb16e233aa80fccdb203e28846618fdf2322370280fd01f191d3e6e51f8bb11f3605cc7114aa7954e30ec0528de71cc233745ec852f15363b2c7474c8f99b6323c4578c8f122a4342647ccb71d7231f45108cdb191e288455a8f8d1b6e33642bc8d2d19862c346258cda961b40245868b5b1fca3422647ccd70af235d47c68c8f1a5a330c5868b5b1fca3422647cc4b201136de66d8db719a6288455a8f8d19b6263451f8971218e2ec45868f9b16b6323c0478d09184e1e045298a4f165a2bcc5e08ce91d7a30242838b0304460e344cb855f0d9a07dc7a28c5b152e2aac79c4ebd99ba04e40528ebc9b6f312c8044bc19782112c6db4ab5996e336c5108eb91ffe27746698cc31ef62ad46848f6919d22efc6258cda977f40245df844b14b22d6a7b4d0c70a0e01947b490c7181234244c689711f0a405c5ad8d0314e20b2452c8369146634846e883d700323a946a88ed719ba21745e88e5a9ed3312c8044ab59d7227746618fde9f1b28ec4b8898d14da388a57ecf8b15fa3e32500ce8514020e9c6698ab4940328046e08f6918a23a147bd8cc322da2772628ce8518a234ac50c8f69140237046848d5714fe434410f8d189aaf355c5ad8c49122a28848d19197201131461d38cd31ef6330c6968cd90af12ad666c85791a5a330c7bd4d2b94763da47428a011f463e845d880e71a560e9c6698f7b198634b462785789a5737048048d57053a31227b4cf6919a6336c1d34f699d0a33647b44cb7996e3de2677c98322da33ba503ca071a5612cc7b54ed389660f647694ab794de335a56ecbd716062b7275cceb91b8245b466d5001a0022adc55a8c50a00340045588aaf18a13ae666d8a7789660f6453b50639ba2418a7c2cd0912e2405c4c68b5b1a0629c452c82c914660da46908dd11d4a3e127b4cf7b183b15e46968cc29b9f1bf43b790d09d63263432b8c8e978b007c8634d5180a635445e24b6393ba416c5b14a9995323ac27e5cfcb1b9d2bce5798c1c98ff3da463f4d219a42373a4f5ceb913d5418e8318dcea2673ae48994bab9756373a538cc8714e1340e6438d02a0b73da482d4e219aaa38826decd551b793b0e6aa8ec2a347468c6e74b419aaa2d028cdcd5523352c367b48b0c977f2efc6e74af19aaa2bc252ccad314b1429e6aa90a6a02f321c80b4e439ed2390a844ceb9211142d675c90b4a09335548245205a40a) (ReplayFast.packedGroup 4 0x2fe45518add1d39283e5078a56955f2abc52b4bf997f2295a558cab114af295c6cd8b2694af295c6d18cd90af234b45984da39b4633642bc905b192634b45f48237198644fc6378f7a9b472c9c6d18bb119b215e47218d2d1985390e7218b4113fa27a48b44a5794ae336463e91b71aea29bc66c8c7d1aea2d6c65a8cef16b632d466c8c7d1aea2ca45ad8cb513b6336463e8d75147e2a8456f8bed17aa2c9c66c85791756410c6498c95146e08dc6de920c947f28fc5ad8b2b19b215e46968cc318fa35d46d18da719b215e46968cc321123dec4bb8fe89b4f369c7f289771fd12ca659491bf19c133be6678cef196a2cac4ed8bed1f96368c5508bb71d622c9a5dbcda7176e3dec3ea8d0b234e2bf457c4cef965246fc6704a6f94de33bc6358f6a94df29bc59349eb93d628f48498da695f32be44e24bb7964e24cc66c8579176e0f5c6cb8e5d18762e7478a8c0f066644946494fe59b463f944ed8f7b142229da7f4ccb5164e33642bc8bab1fd2324a5adccd918fa35d45ad8b2b19b215e46968cc31fca276c63e8d751f16368c66d8cd918fa35d47c589db0bce007c58185791a5a330c7f28bed21062c9c66c85791756405c6498ce11db62c3c6265083a1062bc487d86af1da63daa66dca3d19b630448448a771422369a66dcc6b003e)) (q (ReplayFast.packedGroup 2 0x2d02557caaf19a6371c2bc90a71d093ffe7ff8c7d1b3629d47898c7d99b231f48db8d75155e2ac45fc8a5717da3b2c3578f391d163b0c7d68cd90af2429c7428a5b15ba2a8c4ed8d99241a3e246678d2d1d3a330c57d89eb1d2e2a7c8004d9997da00241ae8d9895bb295c5f68fad0012131c6cc4aa394ae) (q (ReplayFast.packedGroup 1 0x2ac48db8fff14ae3dec6e58a0f19b1295e52b8ecb0d5e3eb43f185b517e636243ea8237204d2ac65588a0f13a62abc66c8fff087e432266cccd9183a) (ReplayFast.packedGroup 0 0x5d68ab114ca2ac45208ffe975b2ac45d68ffe9563)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20004040000000000040180010000004100040481000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20004040000000000040180010000004100040481000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ _s 47 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ _s 63 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b128 : plus l z d 128 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ _s 63 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  exact peel_all [8,34,47,58,66,96,103,106,114,128,134,160,175,176,186,234,242,257] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b48,b51,b53,b57,b64,b67,b80,b87,b88,b93,b117,b121,b128]) rfl
