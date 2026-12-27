import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 87421577519247)) (leaf 665)) (.fork (.fork (leaf 49796268086) (leaf 53331750395921)) (leaf 4473301))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 140200686117023)) (leaf 4440573)) (.fork (.fork (leaf 57105189) (leaf 11545744547843)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 48933972287513)) (leaf 53331750395977)) (.fork (.fork (leaf 4358513) (leaf 124806046703747)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4325757) (leaf 45099130993)) (leaf 85214231765019)) (.fork (leaf 18143888236565) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 38521659407)) (leaf 80814775779332)) (.fork (.fork (leaf 4424177) (leaf 1247920940039705221737177874552)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4424189) (leaf 451026428647)) (leaf 121510330736837)) (.fork (leaf 53332555767837) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 68725987057749)) (leaf 70926889607285)) (.fork (.fork (leaf 68725718556701) (leaf 70927023824991)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4538849)) (leaf 4571537)) (.fork (leaf 56908557) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4260121)) (leaf 437603017411)) (.fork (.fork (leaf 44964896879) (leaf 827006209981051255601953849414)) (leaf 4227357))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 95118293082253)) (leaf 4325661)) (.fork (.fork (leaf 136905775308983) (leaf 103916265447477)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4465183)) (leaf 68725718556749)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 4465183)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4407727) (leaf 970595771292620742025836265480)) (leaf 1109271653573455062324326301760)) (.fork (leaf 70926621089897) (leaf 95110776053773))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 65428391780451)) (leaf 139103053652125)) (.fork (.fork (leaf 4276601) (leaf 53025075)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4374837)) (leaf 4473241)) (.fork (leaf 70927023825015) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4391293)) (leaf 57088803)) (.fork (.fork (leaf 44) (leaf 51129505521691)) (leaf 4473223))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 53221707)) (leaf 119309428007063)) (.fork (leaf 101716973494325) (leaf 886434585716887172541300916262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 56335047)) (leaf 66527500755017)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 15971647750865510403)) (leaf 4260129))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 70927023743041)) (leaf 35737953542169)) (.fork (.fork (leaf 56187573) (leaf 657)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 679)) (leaf 645)) (.fork (.fork (leaf 461496689413) (leaf 66524279119897)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 1257824460501553204927940493436)) (leaf 134705544077493)) (.fork (leaf 62127843385361) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 54893079)) (leaf 4309317)) (.fork (.fork (leaf 120407060602907) (leaf 4243781)) (leaf 55433817))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4358523)) (leaf 4210999)) (.fork (leaf 120406926319643) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4292929)) (leaf 53332690001951)) (.fork (.fork (leaf 99515801968661) (leaf 66528305913909)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4292989)) (leaf 911196409186092209084383756336)) (.fork (leaf 58384761) (leaf 4260217))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 440556167885)) (leaf 80823433846787)) (.fork (.fork (leaf 4587973) (leaf 4407755)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 673) (leaf 4506059)) (leaf 4260161)) (.fork (.fork (leaf 127007083520135) (leaf 4489665)) (leaf 4342097)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 455858856691)) (leaf 46732801122309)) (.fork (.fork (leaf 4522423) (leaf 4374849)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 4456857) (leaf 4243741)) (leaf 841863303177095435342177665044)) (.fork (leaf 4211023) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4407687)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4473237) (leaf 812149115899509319876720754696)) (leaf 4243739))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4243717)) (leaf 62128917192777)) (.fork (leaf 437334549187) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53332555735117)) (leaf 56171187)) (.fork (.fork (leaf 99516339658901) (leaf 140200551833759)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 450892194535) (leaf 16084304263614980227)) (leaf 53331750412365)) (.fork (leaf 4432411) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 120406925860891)) (leaf 4555253)) (.fork (.fork (leaf 134702591025205) (leaf 140204578889967)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4456951)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 35737416622125) (leaf 85218258296859)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 62129722662957)) (leaf 54494462076)) (.fork (.fork (leaf 4210971) (leaf 135804250415303)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4588005) (leaf 62127843434573)) (leaf 4456927)) (.fork (leaf 53331750035473) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 112705109844037)) (leaf 4227449)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 68727732084829)) (leaf 4268551))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 26)) (leaf 131407277777123)) (.fork (leaf 4374813) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4424137)) (leaf 134705812644067)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 633)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 72019286745091)) (leaf 4358453)) (.fork (leaf 46734143692805) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 55810695)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 139105067245789) (leaf 577)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 762606125262424593148619816980)) (leaf 120407194820635)) (.fork (.fork (leaf 4489725) (leaf 109410601984131)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 693292364427837482149534138376)) (leaf 4587977)) (.fork (.fork (leaf 4276505) (leaf 120406926254107)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 67626072694811)) (leaf 4391251)) (.fork (leaf 70925010214945) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 452637237995)) (leaf 4309361)) (.fork (.fork (leaf 4243837) (leaf 62125695688749)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 4292893) (leaf 35736342749209)) (leaf 1188499817268446144018875940960)) (.fork (leaf 118208171548823) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 42280214599)) (leaf 4588031)) (.fork (.fork (leaf 70926889607261) (leaf 132507057823917)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 136903762043093)) (leaf 671)) (.fork (leaf 4342047) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 62127843418185)) (leaf 635)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4571575)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 55974555)) (leaf 4530727)) (.fork (.fork (leaf 113809185431687) (leaf 53975463)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 1143923699357457876775989264462)) (leaf 66528440279095)) (.fork (.fork (leaf 113811198697607) (leaf 69827109511223)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 55630449)) (leaf 4489675)) (.fork (leaf 96218744217647) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4243797)) (leaf 4522421)) (.fork (.fork (leaf 7194383321030331514884) (leaf 69825364418639)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 53598585) (leaf 50064736314)) (leaf 822024830477183337389646970892)) (.fork (leaf 4309329) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 72019286777859)) (leaf 52822711)) (.fork (.fork (leaf 137997233119323) (leaf 4276569)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 42334217674757)) (leaf 4210991)) (.fork (leaf 4243835) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 139104933028021)) (leaf 132507057627309)) (.fork (.fork (leaf 42682916941) (leaf 46734412161093)) (leaf 54680061))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 47830836387863)) (leaf 58384685)) (.fork (.fork (leaf 122609976598687) (leaf 140204577906811)) (leaf 48932092846103)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 140202699579599)) (leaf 58384717)) (.fork (.fork (leaf 55528894341157) (leaf 836910939368709853920291733522)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 54352341) (leaf 87421577420827)) (leaf 4596271)) (.fork (leaf 583) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4538781)) (leaf 5014110)) (.fork (.fork (leaf 623) (leaf 69823216607263)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4358521) (leaf 1163730740281207899548793618518)) (leaf 66526426882133)) (.fork (leaf 4407711) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 136904298930391)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 53008689) (leaf 931005867666333557036501762104)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 673482905652448238364382052364)) (leaf 4440493)) (.fork (leaf 48933703852101) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4587991)) (leaf 4440461)) (.fork (.fork (leaf 4506083) (leaf 58219437)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 931005867666333557035696324664)) (leaf 69827243532351)) (.fork (.fork (leaf 131403384741935) (leaf 1262776220732490710621275799678)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 70926084087873)) (leaf 4325759)) (.fork (.fork (leaf 123709622509781) (leaf 4268551)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 51809779796) (leaf 443375084243)) (leaf 55958169)) (.fork (leaf 4260169) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 4505987)) (leaf 4424161)) (.fork (.fork (leaf 123709622493337) (leaf 72018481422339)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4538837) (leaf 4473337)) (leaf 51944013910)) (.fork (leaf 136904298930329) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4407683)) (leaf 57731273482279)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 135805726941411)) (leaf 172))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 70926084087889)) (leaf 103915996749877)) (.fork (leaf 4424129) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 54628696190)) (leaf 68727329169461)) (.fork (.fork (leaf 44535523156041) (leaf 4571571)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1238016210762704572061983604852)) (leaf 4292939)) (.fork (.fork (leaf 58022805) (leaf 585)) (leaf 70927023743087)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 122610110881991)) (leaf 4497955)) (.fork (.fork (leaf 135804653068499) (leaf 4506057)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1138976170440675999679115264076)) (leaf 990414901474535384244131266576)) (.fork (leaf 458543538941) (leaf 64327672045637))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 128108474425541)) (leaf 434515632827)) (.fork (.fork (leaf 58384665) (leaf 4260209)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 109411541508227)) (leaf 673482905652376172523805573128)) (.fork (leaf 52212482138) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 56629748359175)) (leaf 105015105675311)) (.fork (.fork (leaf 95115071037453) (leaf 62129856897071)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 822053844696854088489839919116)) (leaf 136901614280857)) (.fork (leaf 4276533) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 54319569)) (leaf 100615985488007)) (.fork (.fork (leaf 66526426882073) (leaf 457335431929)) (leaf 4456945))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 16084238292916330507)) (leaf 439079592649)) (.fork (.fork (leaf 45636067449) (leaf 4587999)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 96216999387271)) (leaf 53778831)) (.fork (.fork (leaf 106115691372719) (leaf 53762445)) (leaf 55827081))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 66528037642341)) (leaf 99513654485013)) (.fork (leaf 100617059360903) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 58384719)) (leaf 55401045)) (.fork (.fork (leaf 4374801) (leaf 117110136348821)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 42817151055) (leaf 124807791796355)) (leaf 436126442177)) (.fork (leaf 29138736029701) (leaf 62129856897103)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 54712833)) (leaf 139103322218701)) (.fork (.fork (leaf 127008828317795) (leaf 1228113899115955198962762645616)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4555237)) (leaf 53332287332425)) (.fork (leaf 841863304062539150880236142612) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4538829)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 55614063) (leaf 56875785)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 54139323) (leaf 140203773255855)) (leaf 4391289)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 4456849)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 1084492905179650891422031331382)) (leaf 48934106603603)) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 54843921)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4211019)) (leaf 1153833264669796396540917596242)) (.fork (leaf 99517816021045) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 53328528793617)) (leaf 139100905971885)) (.fork (.fork (leaf 42334217707533) (leaf 106115557138605)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4563499) (leaf 66526963769429)) (leaf 58383297)) (.fork (leaf 68727597867061) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 648721082183211673325238550535)) (leaf 87420906365063)) (.fork (.fork (leaf 53332689936415) (leaf 1188490447982663666200514658400)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 58384741) (leaf 4424089)) (leaf 473980461859)) (.fork (leaf 85214231748619) (leaf 1178595087880760525202285363292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 812149115899473287231209766920)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 138003407790235) (leaf 70927023808609)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 48934106603545)) (leaf 53332690018385)) (.fork (.fork (leaf 68727060930605) (leaf 106115288703129)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 460154348287)) (leaf 457066963705)) (.fork (.fork (leaf 4473321) (leaf 43433863536647)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 76424849481731)) (leaf 53942691)) (.fork (leaf 1188499817268455153417153937504) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4407707)) (leaf 72019286728707)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 125908377215173)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 455724622579) (leaf 139105067032699)) (leaf 454248047345)) (.fork (leaf 4342091) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 56695539)) (leaf 55253571)) (.fork (.fork (leaf 4440475) (leaf 437468783299)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4358445)) (leaf 91819355463811)) (.fork (leaf 935920755438411884356153589818) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 43354087511)) (leaf 4243763)) (.fork (.fork (leaf 4440533) (leaf 4563499)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 460020114175) (leaf 78624276406403)) (leaf 4407743)) (.fork (.fork (leaf 4211071) (leaf 56924943)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 66527500738633)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4473239) (leaf 29139004465157)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 119311307448473)) (leaf 58384743)) (.fork (leaf 112711552868493) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 69825498701903)) (leaf 66526426767385)) (.fork (.fork (leaf 47834058006599) (leaf 86322064891931)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4243787) (leaf 4440477)) (leaf 445254361817)) (.fork (leaf 631) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53385567)) (leaf 70926620958785)) (.fork (.fork (leaf 50601672770) (leaf 56515293)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 128107668906181)) (leaf 54122937)) (.fork (leaf 37934560485379) (leaf 4555189))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 125906229502117)) (leaf 123710025162959)) (.fork (.fork (leaf 4538823) (leaf 4374841)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 467537224469) (leaf 70925010280481)) (leaf 136904298930377)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4473333)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4571565)) (leaf 57645927)) (.fork (.fork (leaf 4489679) (leaf 53332555702301)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 66524279136309)) (leaf 56892171)) (.fork (leaf 70927023611969) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4473299)) (leaf 615)) (.fork (.fork (leaf 4489697) (leaf 121510330736797)) (leaf 4391281))) (.fork (.fork (.fork (leaf 4506097) (leaf 85222151577731)) (leaf 4342043)) (.fork (leaf 4588027) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4555259)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 119311441666201)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 767577834835439091427274276902)) (leaf 70926889394241)) (.fork (leaf 55530505150469) (leaf 4260119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4440499)) (leaf 56531679)) (.fork (.fork (leaf 53565813) (leaf 55040553)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 4506029) (leaf 881482221023039860632889884708)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 69827109511271) (leaf 4555257)) (leaf 66528037642343)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1138976170883411369896697168012)) (leaf 4227413)) (.fork (.fork (leaf 136905641205941) (leaf 130304812884013)) (leaf 55024167))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 127008827564131)) (leaf 802244386511814691661852196868)) (.fork (leaf 83022322917507) (leaf 51129237069837))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4342021)) (leaf 54303183)) (.fork (.fork (leaf 53205321) (leaf 443777786579)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 4489723) (leaf 57730333745221)) (leaf 96214716899343)) (.fork (leaf 123709622509721) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4522393)) (leaf 58006419)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 127005338427527)) (leaf 681))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 445120127705)) (leaf 139105067180253)) (.fork (leaf 458812007165) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 57252663)) (leaf 35738356211759)) (.fork (.fork (leaf 55531042021381) (leaf 1242968575382764907675556167798)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 1188499817268455151218130681952)) (leaf 4587989)) (.fork (.fork (leaf 4374789) (leaf 53332287348761)) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 136905775325399)) (leaf 58186665)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 58039191)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 35738356146207)) (leaf 136905372803301)) (.fork (leaf 69826572574823) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 99513654517813)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 67626206978075) (leaf 58384737)) (leaf 4407803))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 51133264076869)) (leaf 4309351)) (.fork (leaf 99509359501333) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 123709622395033)) (leaf 124808194449539)) (.fork (.fork (leaf 575) (leaf 62129454243913)) (leaf 58384727))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 4325753)) (leaf 452368769771)) (.fork (leaf 30238247673863) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 1124119076801887445271303995462)) (leaf 121509793341517)) (.fork (.fork (leaf 35738356211743) (leaf 139104664461493)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 4555263) (leaf 441898509007)) (leaf 136904835801289)) (.fork (.fork (leaf 124805644050563) (leaf 4243805)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 96210421899279)) (leaf 99509627953173)) (.fork (.fork (leaf 58203051) (leaf 18144022454287)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 438945358537)) (leaf 42336097181701)) (.fork (leaf 16079734143533146123) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 50467438656)) (leaf 4571527)) (.fork (.fork (leaf 136905775554777) (leaf 35736342732825)) (leaf 57269049))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 139103322218709)) (leaf 461765157637)) (.fork (leaf 4424133) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 48930482233367)) (leaf 4309253)) (.fork (.fork (leaf 140204578660475) (leaf 1129071441495734758279226654792)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4538779) (leaf 53328528744465)) (leaf 56138415)) (.fork (leaf 4325725) (leaf 51272843340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 5014111)) (leaf 52883652708)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 48933166964805)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 52828443) (leaf 85214097530899)) (leaf 140202833862815)) (.fork (.fork (leaf 4325729) (leaf 33538661785629)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 34638307647519)) (leaf 4505993)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 140202699514015)) (leaf 4522391))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 4522453)) (leaf 861672762837928402911926845468)) (.fork (leaf 4473335) (leaf 47830433718279))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4211027)) (leaf 4424165)) (.fork (.fork (leaf 56548065) (leaf 134705544192197)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 688339999733990172990103502854)) (leaf 4424157)) (.fork (leaf 464449839883) (leaf 128107668906121)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 127008962797667)) (leaf 40669405231)) (.fork (.fork (leaf 48051224604) (leaf 4292941)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4407775) (leaf 43435608825863)) (leaf 4227333)) (.fork (leaf 130) (leaf 136905775554793))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 29140078338053)) (leaf 51129237069845)) (.fork (.fork (leaf 118208171532423) (leaf 4522395)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 51132727140421)) (leaf 4588001)) (.fork (.fork (leaf 53823291506) (leaf 4407779)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 43433863553039)) (leaf 54876693)) (.fork (.fork (leaf 647) (leaf 125909316690019)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 56367819) (leaf 61029808201775)) (leaf 95115071070253)) (.fork (leaf 4424181) (leaf 4571551))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 432904823479)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 453979579121) (leaf 1010224360840251973481320742936)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4227393) (leaf 131403384938543)) (leaf 4407799)) (.fork (leaf 121509793800269) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1025081454921766890906921844766)) (leaf 45501833335)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 1105924)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424185) (leaf 4555241)) (leaf 140204444672231)) (.fork (leaf 70926889525345) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 901291679798411096616602468428)) (leaf 473846227747)) (.fork (.fork (leaf 4342109) (leaf 96211495673871)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 478275953455)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4407767) (leaf 458677773053)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 1208304440340565946931072008296)) (leaf 4407703)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 693292363247137775041065943048)) (leaf 4325657))) (.fork (.fork (.fork (leaf 55450203) (leaf 140204444672215)) (leaf 111610833232003)) (.fork (leaf 105015642808479) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509502063450554376) (leaf 140203907735759)) (leaf 58384647)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 48934106112023)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 841863304062557166928214507588)) (leaf 87421443301511)) (.fork (leaf 4456905) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4309323)) (leaf 98416693764227)) (.fork (.fork (leaf 140203907735727) (leaf 4538845)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4440571)) (leaf 123709890928845)) (.fork (leaf 55073325) (leaf 734096635537178628))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4473271)) (leaf 4538783)) (.fork (.fork (leaf 96210421899303) (leaf 99509359386645)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 4473305)) (leaf 45631544647683)) (.fork (.fork (leaf 96214716899371) (leaf 86322065875085)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 118210990497927)) (leaf 132507192058031)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 464584073995)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4309357) (leaf 4374835)) (leaf 4456953)) (.fork (leaf 655) (leaf 437737251523))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 134702322327605)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 51407077454) (leaf 4473303)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 911196409186092210183895384112)) (leaf 985462536780692576485103419406)) (.fork (leaf 95117218521101) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4440541)) (leaf 123710025179351)) (.fork (.fork (leaf 117111747322053) (leaf 87421711769627)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4292891)) (leaf 4505997)) (.fork (leaf 121506572230797) (leaf 24740957921293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 1242968575345848894931856703606)) (leaf 35737953558581)) (.fork (.fork (leaf 70926889525313) (leaf 649)) (leaf 4358451))) (.fork (.fork (.fork (leaf 4489629) (leaf 101717107974297)) (leaf 53332555767885)) (.fork (.fork (leaf 443643552467) (leaf 30239724199943)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 62127843434569)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 444985893593) (leaf 57629541)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 1084509830141125496230477217846)) (leaf 4571547)) (.fork (leaf 53332287348809) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 95115071168557)) (leaf 69825364418591)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 5021876)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4588003)) (leaf 123709622509769)) (.fork (leaf 130303739076653) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 95118829920301)) (leaf 35736342749201)) (.fork (.fork (leaf 4243795) (leaf 99517815234611)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4571523) (leaf 625)) (leaf 1163737994057491022557568221270)) (.fork (leaf 4555201) (leaf 4227453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 472235418401)) (leaf 86322065793051)) (.fork (.fork (leaf 140202833862871) (leaf 990414902064898750246649167888)) (leaf 4301323))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 1109252612881106658073752371264)) (leaf 4522491)) (.fork (.fork (leaf 439213826761) (leaf 841863304062557166928214392852)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 53614971)) (leaf 98)) (.fork (.fork (leaf 4587981) (leaf 58384705)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4587983) (leaf 14844950634499)) (leaf 61029942616163)) (.fork (leaf 101716972740661) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 467671458581)) (leaf 96217938911367)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 113810124972175)) (leaf 5218911))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 70926621089889)) (leaf 140204578889919)) (.fork (leaf 4506031) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4374811)) (leaf 53331750412361)) (.fork (.fork (leaf 53330676293663) (leaf 4555255)) (leaf 4342113))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 140200686117047)) (leaf 846815668756404478836625424406)) (.fork (leaf 136905372803273) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 950815326183454880137596502112)) (leaf 56628003266567)) (.fork (.fork (leaf 4538769) (leaf 53332287348821)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 53331750363153)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 66526426865689) (leaf 70926889590881)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 85218258280459)) (leaf 4227353)) (.fork (.fork (leaf 4227457) (leaf 4555261)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 1143928535577249675704961974350)) (leaf 653)) (.fork (leaf 4538777) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1134023806189564056888371396682)) (leaf 54532587)) (.fork (.fork (leaf 107211712913411) (leaf 4342101)) (leaf 119311307415701))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 58384753)) (leaf 47833655336967)) (.fork (leaf 4432411) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4342045)) (leaf 44535388905541)) (.fork (.fork (leaf 4530727) (leaf 118207768879239)) (leaf 4325717))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 58384671)) (leaf 4391261)) (.fork (leaf 48856629288) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 132506789404873)) (leaf 4342093)) (.fork (.fork (leaf 4424109) (leaf 861672762837914890463374573596)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 39058595863)) (leaf 4440557)) (.fork (.fork (leaf 4235779) (leaf 138003542139035)) (leaf 4588013)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 945862961526514563876414799934)) (leaf 52229017165851)) (.fork (.fork (leaf 4391295) (leaf 140203907735783)) (leaf 4522419))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4489713)) (leaf 55056939)) (.fork (leaf 136901614297269) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 116008879808643)) (leaf 35736342732817)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 53332287234073)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 52642485)) (leaf 140200686117039)) (.fork (leaf 56630687948871) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 100615985504407)) (leaf 66526426865737)) (.fork (.fork (leaf 4522451) (leaf 4309321)) (leaf 4227441))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 62126769446957)) (leaf 871577492225609516479488393296)) (.fork (leaf 138003407855771) (leaf 4440469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4456911)) (leaf 455456154355)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 44535522664463)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 132506789388489)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 69823216672815) (leaf 980510172086854270676569718796)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 54155709)) (leaf 4506061)) (.fork (.fork (leaf 70927023349823) (leaf 4440525)) (leaf 4555191))) (.fork (.fork (.fork (leaf 435992208065) (leaf 53286355050)) (leaf 4596271)) (.fork (leaf 58399683) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 226)) (leaf 24740152582149)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4440501)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 65427989127267)) (leaf 53330676293649)) (.fork (leaf 4325697) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 137997233135739)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4489631)) (leaf 4424117))) (.fork (.fork (.fork (leaf 53926305) (leaf 454113813233)) (leaf 4489727)) (.fork (leaf 140204713140347) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 827006209981051255601953849358)) (leaf 69826572574767)) (.fork (.fork (leaf 17043571204103) (leaf 1109271653573455062323789299776)) (leaf 4522465))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 466060649233)) (leaf 4260177)) (.fork (.fork (leaf 53332690018337) (leaf 95115071037483)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 66524816023605)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 53795217) (leaf 137997098901595)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1218209169838954549289179250796)) (leaf 47832446984199)) (.fork (leaf 861672762837928402911926845516) (leaf 4276531))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 911196409186092210184164016176)) (leaf 124801482793059)) (.fork (.fork (leaf 4571573) (leaf 4366867)) (leaf 56351433))) (.fork (.fork (.fork (leaf 54696447) (leaf 4522495)) (leaf 105015105904687)) (.fork (leaf 1228113899115946189564484649072) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 70926620958809)) (leaf 443509318355)) (.fork (.fork (leaf 139103322218653) (leaf 54499815)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 122) (leaf 461630923525)) (leaf 74225826193411)) (.fork (leaf 4506055) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1010224359954776731096469012504)) (leaf 4424149)) (.fork (.fork (leaf 112706183635021) (leaf 4342041)) (leaf 53582199))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 140204578824415)) (leaf 639)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 871577492225609516479219892256)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4292961)) (leaf 4456887)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 643)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4489645)) (leaf 53332689952847)) (.fork (leaf 931005867408065628105368862776) (leaf 4587979))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 47782756376)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 130307497500845) (leaf 65427854876743)) (leaf 4506085))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 119311441764563)) (leaf 629)) (.fork (leaf 4506093) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 29139004497941)) (leaf 134702322458677)) (.fork (.fork (leaf 464852542219) (leaf 112713163448397)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 121510330671253)) (leaf 18144022437905)) (.fork (leaf 4497955) (leaf 4505999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4260153)) (leaf 123709622493385)) (.fork (.fork (leaf 69827243728991) (leaf 34636696870927)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 4227425) (leaf 708149458509379421723259224078)) (leaf 46843117578)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 47832447000599)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 53689057392)) (leaf 464718308107)) (.fork (.fork (leaf 457201197817) (leaf 47380054034)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4588009) (leaf 107212249784323)) (leaf 250)) (.fork (leaf 53959077) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 123709890863261)) (leaf 68726792233005)) (.fork (.fork (leaf 4473317) (leaf 128107668906183)) (leaf 4260225))) (.fork (.fork (.fork (leaf 4424173) (leaf 57072417)) (leaf 931005867666333555936184696888)) (.fork (leaf 110511187435657) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 121509793800333)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 51132995575877) (leaf 4260113)) (leaf 4456919))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4292973)) (leaf 1143928535577245169356555534414)) (.fork (leaf 48934106505241) (leaf 69825364353055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 96210421866511)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 85221748859011)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4276485) (leaf 43891023967)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 44535523123217) (leaf 473711993635)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 846815668756404478836625522758)) (leaf 4407731)) (.fork (.fork (leaf 44535388905489) (leaf 99509896421429)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 57285435) (leaf 140202833862863)) (leaf 30238650343447)) (.fork (leaf 85214097530891) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 124808731320451)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 54663675) (leaf 4505991)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 470893077275) (leaf 53332690001999)) (leaf 4358509)) (.fork (leaf 1158785629363652716749034520660) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 1158785629216065251710269030484)) (leaf 4522397)) (.fork (.fork (leaf 58384725) (leaf 89619258433539)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4440523) (leaf 1178586625400023222798062420060)) (leaf 85218258313243)) (.fork (leaf 4506001) (leaf 1119166712108022117865006071876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 51132995575837)) (leaf 4309265)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4325715)) (leaf 58384669))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 990405230067978467210733617168)) (leaf 4358525)) (.fork (.fork (leaf 4588017) (leaf 58384767)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4555249)) (leaf 4440531)) (.fork (.fork (leaf 57662313) (leaf 1158785629363652716749034913876)) (leaf 4276563))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 46574649350)) (leaf 4555235)) (.fork (leaf 4210975) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 131404458745903)) (leaf 4407759)) (.fork (.fork (leaf 53330676293661) (leaf 53331750412305)) (leaf 54335955))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 56154801)) (leaf 70927023743073)) (.fork (leaf 76425118900227) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 673482904471784551806394269704)) (leaf 4555181)) (.fork (.fork (leaf 4571549) (leaf 7129)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4571585) (leaf 4538831)) (leaf 34637770743823)) (.fork (leaf 871577492225609516479488393248) (leaf 822053845287203942044074016780))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x346e3b0821299cb33940ac4d1991620bb268bc00f1a2b0f3c2b04ccf999e17d41994cfd910a33645df8bbb19b533ee1d78c1b182e304467d8831155e183c5a58ced0e8633f42974d1199e233ac2c68923152a03543078acd19a9344e4cb87290b3a343c30b849d1a26333c6478d0306ca12bc19983c10bea0afc0af819f1a21344e192840b066534463748d069a1f323c3318d089a1b0acc4168c7f190625e2685c6631922342643d8d079792104a681cccb15fe2fbc5f682a303821db46684d0599d62dfc5be8b771a0a2df45bb8cfb05a631146248d030d6d34165578c47189a0b4c35b878501a9340e66e878504fa340654a8cff8c1e2b3267ec9e108c933ee67583af01aa20c43c2860f0d6e2b346278cf984fa337267bca290d560b5a66eca6119ba2d045a189bf0a5e027426c4cdd9992259c0898873013a26fc5a3852e99eb33c46758cf50b1a2a54307892301aa3354566827d013a33742978b7118920b4a66ec7130b1a2a5430780d51246337267acceb19e2248c2c680d516ea2dec679c2d3188a1ada678c71319d708f4677c8ed04fa29846768cef16862d1c6754cef99de0be43fc88ed06e209f4557809d182614ba677c11309b2259c6648b41137e302c606852f155e1b8c1b887f899db2d145a48ceb95e633244df8ce990e6259a673c32508161272672c495075e04d440a8af70c7203c451e810912b1338e24a8c5118962c64019869f19c31adc5b882d299bf11942974cdd8d6e33546278acd0a5e09f404e4cdb84fe01aa66bca5b19ad336636d8cd7902611e266accd516e22de41698c47155d335635b8c45189a0b4c5b98aae99a712245f5882499a312246598824999f2a0c666ca0519972bfc1cb4cc98ec218ca663c7730b5d331648785ae998715ec2d74cc1838e16ba65fca090b5d32f62fe85ae997708a42d74cb984ce16ba65bc5af05c607da65ac5af129a07da659c5af07ae07da658c6290d8932be12786c4995b1f143624cab88721b12654c0610d89329e57486c4994b2b1442b4ca38a92215a650ca5310ad327e3678856993b219442b4c9b8992215a64cc10510ad325e3cd8856992b215c35c84ba9927215c16a84ba9923215c07784ba991f215c55984ba991b215c46984ba991716bc10680f6991316bc1f380f6990f16bc00a80f6990b16bc59380f69907215c42f83d29903215c26183d298ff215c07f83d298fb215c4aa83d298f729d43624c79881a1b1263bc6c5006e0b8263ac6c5157a0b82639c6c506b60b82638c6c511b60b82637c6c50fae0b82636c6c500f60b82635c3d30172215a634c3d31502215a633c3d30e06215a632c3d30646215a631c19d01ed318633080f698bf200407b4c5d87d603da62dc01b01ed316659580f698af12b407b4c5581ee2aa44a44c5381ee0d444a44c5181ee14a44a44c4f81ee26e44a44c4d81ee18ac4a44c4b81ee09444a44c4981ee10ec4a44c4781ee018c4a44c4581ee2bac4a44c4381ee219c1e94c4181ee132c1e94c3f81ee041c1e94c3d81ee25741e94c3b8f061b1261cc3ad0d8930de49086c4986b0f4c2c580f698670f4c0ea80f698630f4c50f80f6985f0f4c34e80f6985b04441e94c2b92ca0f4a614c5cd07a5309e00b83d2984b2ca41e94c238f1a0f4a610c3bd07a5307e49683d2983b0f4c0b3800098370f4c4d7800098330f4c30f8000982f0f4c1238000982b0f4c3dd800098270f4c218800098230f4c02e8000981f0f4c56f8000981b0f4c3a7800098170f4c1bf8000981314140fb4c07845e07da602c03b03ed300e56081f698031cdc0fb4bff86c207da5fec08303ed2fee52481f697f30ba40fb4bf7898207da5fac1f7167216ba5f9c1f70f4616ba5f8c3cd03ed2fbe0fb82d90b5d2fb60fb8ab70b5d2fae0fb88d70b5d2fa623782e097cf029c1704be58de60b825f1c30d05c12f8644482e097bf021c25d4bdd949e12ea5edc86109752f6626284ba97af040425d4bd592ae12ea5e9c5bb09752f460f484ba979f1ad425d4bcd897626f442b4bcb897618c442b4bc9897611dc42b4bc783ee05844a44bc583ee26a44a44bc383ee18644a44bc183ee090c4a44bbf96260b825dec1a505c12eee4f382e0977319ac1704bb794d20b825dac6ed05c12ece18482e097630b8403f86c4975f1b241704bad85c20b943624bab85c2216c3624ba985c216cc3624ba785c207ec3624ba585c22cdc3624ba385c21e843624ba183ba25225cfca2f12912e7635789489737129c4a44b9981ca25225cbcaa312912e56390894897271ef44a44b91886625225c7cae112912e363a8894897170e044a44b899292202407b4b879292029407b4b85929229b407b4b838de225225c0c949110e03da5bfc949025203da5bec9490bbe03da5bdc94907ea03da5bcc949004a03da5bbc949161203da5bac949073e03da5b9c949122603da5b8c9490b0203da5b7c9490a5600025b6c94902e200025b5c949137600025b4c9490c5e00025b3c2e106d61b125b2c18d05c12d8e4ec82e096c3194c1704b5f84ea0b825aec7eb05c12d6e22b82e096b30004048894896af000436a894896ab19940004b5387da00025a8cb0100012d3e000898d07a52d3600085f707a52d2e00088d907a52d2600089c907a52d1e000864107a52d16000844d07a52d0e000807907a52d060008a4507a5) (q (ReplayFast.packedGroup 6 0x214446a84470ada3874734831b0fd2183c30282ed1c2633c467d4ecb85da3b2630287e89d8f0f3c3004e778ef6147473b4ec59b9e1df4601821e9d8711fc1f884449d830ccc4cb8ebf88163a4a75eccb509120ccc4cb86850f6a13f458f8a9a9d0310f47404ebb923212326f0cd0f1bc20cca747ce8f0fc93ae62b1888c9d6f370c72f4e1d9c3a344275ac4d30cf608e2759c3cf0e453ac627e8cd189061a144858cd09d5f0b1c3844e3f9ae638fa756cdbf0f853a765268e9c9d570f3c5354d69985e35a2754cde106653a9e6f083329d4b20ec4574ea386361e12750c1850112158c15784f10ef5398673083329d3f158c2784e9d9ae636a448b8e3e9d3722843e64e998ef639da74bc2c715493a563da88029d27127430b4e1b9c3628f2748cd9913213a3e45086149d1b11141f8830a9d170c6c0bb806f0cfd3a260bb806f13f933666d98cd89d0f371c09f4cd795562bb266cc45f0fe633640b18cd69d0b2cb4741c3011ca7067c7298ccf057d39c606389191ce225fa740c677029a13c473fc77b1051399e733867e9cf31dec73c4e7d8ef610f473dc67709e139e6157842f011139de15780889ceb102c66680c29ce728b445f4e718cee27dc27881850ef639b415782eb011139be2cb87589cdb2afc6c387349cd7214446a4e69952a163427b89fd1ccf01bc4ac817710d2169c2594e65896605dc0374e6387e20682730ccb50912339e4cb8ccb19ce185a70ece1d0535397e6218c83191207f272ec11d1469396e68a825c9cb328f472bc81501e218e457b4e5590f61672729c15f132d39461f883c49c9f089c63c4e3f811a2b8c71f87e49c9b375426e4e4b8d7a392655a825f0eca11f46884e4795e626fa722cddb09ee205457b863901e228f408487e9046a181432884cd10d20f2c2d38851096623540bb844700de06e433f8a7d063600cc3c28495152a05643078cd513c233b45578acd04fa384c1764e43830a02244fb848d12fe2462720cdc910de29743564e3f91420d2a71ecdf70f2938ee1e789a69c7314640ae4e37987207ba71ac2951c67256410088691281389e7138b41137e136467a84f7102a2bdc31c80f1147a04244ac4e3197e6113a717c96b17520bf2716cd731922323c1e28795068e2a8446285f91ac230bc6198c789c572d6c6d683911c5306d45cb82929c4f33244b3811319ea13dc40a8af70c7203c451e810912b138966788aae9c4720544ac8af7021218e451e80f09c43302c2974e1f8c1e20c41694e1d95ee18e40788a3d1c3704244ac4e199b8a0bac4d68d6d02fd385e5dc8dad08ce0a4a70ac3db02ea270266fcdd50d622b52676cb4b19be33b266ac3af0e8610843078a9510621e1466a4e079b6e381a709cc11182e3372708ca2d040d383e61c8e0d1bfa28ea706cc391962135445e4e0b9872320463e8a3b1bfa2692704c8a1152d381e0db893a9c0b057428c86369c0708444b68aa10f9a15a2700c3f108fd37fe51683da9bfb2a5c4508b349bf7165c2e04df9869637de450822c9beb1f344e08aa1145a25b41ed82111afa1aca6f9c723079e003a6f8c3df0a3200226f7c3cf166133ee60d8c17155e2d2c5bc8ced0a5e33ec2328cd513c21e146f687429a032dc45b986b7155e1e146804ded952a183a6f5c135075e33ac418858d0f0a183c27b86b703d62de46078aaf19ba33c6566827c9a2317b4688898503ae33c2688cd1103d609f46f4cc0f182a3372684c6631a11379e244833319963796192840a9bc737744124de185460c94205849d0c2e265a6efc4fd0d0a12226eecaff0ed9332e66581c0999b333405d4ddb924633c2675c0d519d533be4d18cee9bb31bf418a4dd7912213ca6eac1311301374e2f482209ba310040164dcf96221dfa6e6c3ab123d372e2c381d09b93286c34c4dc7856620b26e2c4910199370e54787109b83143c0aa4dbf8832011a6decac90e8136ee1b688e89b73153c0c74db793b619526dac2790fe136ce22e80969b632c943c44daf8772249a6d6ca290d5536ae16188409b53164466b4da783b2335a6d2ca2319ad368e3518cd69b430af466b4d9f9072335a6cec7610c95366e3b087de9b33335c23a86c49b2f335c05786c498f731ec66b4d958bca335a6c9c02919ad36465868cd69b1f0e9c66b4d8d9236335a6c5c1cf19ad36261798cd69b0f335c4358cd89b0b335c2678cd89b07335c0858cd89b03335c2e28cd89aff335c1048cd89afb335c1f08cd89af7335c0088cd89af3335c5908cd89aef335c3c38cd89aeb335c1da8cd89ae7335c40e86c49ae31d840474d6f94aa335a6b6c6d119ad35ae1788cd69ad31d8458b4d678ec226826b2c761083d358e3b0804a9ac31d8428f83d29abf109466c4d5d80a233626adcad119b135663a28cd89aaf0dd466c4d5599b200bc1704bbf977e33626a9ccd90f020b826a8ca9119b1353e45b8cd89a9b144466c4d4b933a33626a4c60b19b1351e20d8cd89a8b335c3c58cd89a87335c1dd8cd89a8324a466c4d3f99b2165466b4d3d99b228ac66b4d3b99b2210c66b4d3999ae128c66c4d3799b2038466b4d3599b22a7c66b4d3399b21c6c66b4d3199b20d0c66b4d2f99b22b6c66b4d2d99b20ae41704d2b99b220cc1704d2999b20b4466b4d2789623362692c0eb19b1348e5568cd89a431cac66c4d1f86aa336268ec8cf19b1) (ReplayFast.packedGroup 6 0x33d67308d0e99e3010c3f4841719e1389e71387e90c0a306c1764fb79f6e303467a4e279f6e30347134fb7983207aa678ccff05d93b2670982ec969f2d3c7648cf0969f305c1764ce999d2302c67acf7509ee33d2678cce91816389a674cc1503d533266748cc89f6b3ed46788b4f16863eca7dacb4b1f5e2aba7d9caf319b93ec660e82ec99ff307467f4faf9f5e3ec407b89f107a53ec67d88949122a03da7d8c00114220f4a7d7cfaf1f62000434783d29f6325241d180f69f5f03dc0d683d29f5b36cc18b89dc9f5737441a288c311153ea66ec82dc99db384c13e8c1b182e1d0c56689e119da2aba7cacc111eea33d460e84f703d5332e6ad83070add39166258997183a39141b28ccb064a3afc2ce8aab15da20444bf8919018e08d46088f7519ea07ac27b8f9512b139a66db86b29ef3320463e8f789c8b311460e8bed091233fc3f480430e1e16142f180ad0eb62fbc4ac88251c8a377451a868509fa39a2722cc4b1892311c466835315da0d944088b7d03d625fc35b8919018e39127d3cc8118fe37042f74fa59b8a320c63e81651b46237a7d1cdd51b5a1ac405980551f361aea7d0cdad001e269c35d830500a93a9e36983ca9d532fbc5f68ea89bb736cc4ee4ceb99d60b4a670cdb1051d3a3e6a981331766096a7b4cf691d1e0dda6f5cdd90ade2f543b34cf9826a0ebc24a815918aa33e460781eb18aa314c6288c4b09ee37ac6ed8ce099f3335467c4f85886e13727bbcbb31aa6244421b887704b63c9e79384689a1330741768d09029a2fb45f788291eee342c7c288251bba3a9a7bbcf770ef539260848e489f3f376469f8d3915f1397e6e1894f1cbd3e7661c8cab03de0ddc7cdce73040d3e665c282489e9f2b0c7a74f97901e35f45394f958ca221a42d38e889f272f1c5e08be50b4615627c8cacd0cb13e3e7b487e511421b347c6c34b1ed53e2e0de8be505053e2654287d9175d3e1e47384729f0b3ca46854f83919a2bb27c0cd0512b2396409a4f7f902225fa73ace7506653df66e08c7f19020c727bdc5071a721c327bcccab1179343e33184e1078203a412981b30622009c34a8999116220a4176877b1a1e3dde278859d0cee1ca421e4f75822613644b389bf16823322754cea91ee73ca46f14d09983a324468382ed07820534414877b09e219dc21e8729095e16741b28e611a113dc63fe843e99a318141394d0389fa2f045e28bed17de340c668870505be030c6ad81f89edf0c6c7b6c5a71ccb399433f4f6b9b7a2b8c612862299e70ebc54a88310f0a33ca7b4cd730d9a023275fc3331d7e343a7b3cbe307e6045a7b2cc7b1b6e24ea7b1cc8118fa32c436f88bc9bcb340c6f283329ec308d43284cff9822389c0f54d0198f636dc51b4cd598aa314c6288c4b075e335468089e105a633b44188cff155d3d7e0388d3b1209334e65b8cb519970a8c6658ddd19a53d766d6814f10ea23fa72cc1091cb13d6e72589589eb314641ef4f57903239327aac0671ea724d43334cdb977e36dc5d98d4f09da336a7a8c4b71afe29027a2cdb71aa63d127a7c81909b93d3645486cb028d3d2e00482c702ba3d266ea8cab05962b527a3cdd519560b2c56a4f4592d2353431a4e519ca211fa7a1cf371be633da708c3db1c2233da7a0cdb1028d3a6e74d822c9e7f36b45da860703693cf64eb88629e770a8c3824f3998f61aca79bcc7d18fe092a79acd9909aa32c44c84f33868e2ccc64b4f3198f624040f34f2f837229f2796cdb718f62cc44d385a110fe2b52795cdb718f624ea73ec3cf128934661b28e8504a606cc18880270d2a266468c88291a2639f2794ccb319cf122467383329e4f1ff41ab4e3b9c762512792c3f106f13c8e0db8efc9e4306dc0ab8efd1c2a2bd2772cdb718f63b942b44f1f9b6e31ec2b382cb0b422b5478ece3900113c6e27b8ddb0d6d3c661478f179a2a2cc2773cdb718f613547734e61932e185c730849c9d1312cc74483c69dff36cc77f4f1590520532789c3f10195398665b8e609e2335b44d686f69cc339845f5882506663774787c40b05460c92786cd5f16753c2e27e84830d0a242c6694f099b7e0932783ccbf0ccd39a65e48e689e0b20440964f03864e001c5f84f0192de167277ecc7b1df93bfe47388b49dfb36dc49d4edb8d623b6a77dced1093a185c4cb4eed990a3bb277ccdc507a93bde3668e3e9a0f32447298d069deb371459d4ef38b2e07fa778c54d10c53b6e63e8c7f19023b3c76d84f89dbb375476e4eef9a1e167276ec73d1db93a0674082ec9ddb322c64386b1026e11fc1a3871504823b3c4f680549dd7375c40d4ee98cee22341354e939d26265a773c5691dcb38543594ee392b221a42d34ee18186122466587049c7f36843bc8e3e9dbf1fb46c44edd8d1238ba76dce010e293b6633b84f10ef60abc04480c716161f8c48c897f13ee39c40c2860105d6129406b8ece9daf18041e780d69dab342c2ce4ed389fa209448584829da315d4151832508160cca760c4e11d82198a75ecea90cc613841e08729095e16741b2896f1d7a200a767c51718ee056a725c5c31c9539260f88e489d073a0c00e4ccf999e1a92688c29b1a213a1674282ce9ca7394c3744ecd8e460f3c12e4cd18aea334267dca9b163e0cca734cc8f0826265c199811d163e200c54d87b49c3b08d432884cd0796))) (q (ReplayFast.packedGroup 6 0x19241ec8bf0a24b19240098d40a24719243388b82a24319241348e30a23f19244d88f98a23b19244b88d1aa237192459151198c92216288bc64905b544563248746a22719240b651118c922942887c84f056e0cea886c84f092a1452885c84f152a33ba710caaf0e5a10840cb4f91955e1cb47c88e20a21322844e58cb8a20f22840068c96a20b228452b8d88a20722842fc8c78a20322841668c56a1ff228438f8d60a1fb228447550fb914212fa87cc8a103bd43de450873aa1eb0a9c7f550f3890a3faa878cb3f1fd543be4708e30a1db274471850eb830238c2874c7db1c61439e3d48e30a1cb03f45f850e38b5a40ca870c539175d437e1f48ff2a1bb271c7f950db82d23e6286cc5211f31435e4638f98a1ab18847cc50d38c7e3e62868c9eb1705433e2ae8b829feb112c7fa50cd90fa346a865c5d31a35432603b8d1aa18f175c7ee50c589d23f72861c9771fb943060be8cb8a17f0d7465c50bd8a7632e285dc95b192d42e636b8d88a16f11646c450b5931e31e2859c42b20d542c656b906aa15f015c83550ad83c6315a855ca3318ad42a604d8b4ca14f246406350a5826a0eba851c49502b1344657b8d109993155466450a193c233262328cc89e3336b439184a5001e16927d0cdd51f413d0e6de8f429dcf373c7734f2d9baa3cb2705cdad1c153f466ad8fd09e4736c46c38d7f1e323c8a77bcdbd179632bc77b4f4d9b623d32665cdd9199538a66d68e289ecf37547b34f0d9b9e2bd2788cdb11e213b6e6e08eda9b8b3714786509f9b8e227a84ecdc70bf5426e6e28002a133375456a50979baa1ec284acdd50e91424e6ea8428a123373c036508f9b9e0e32846cdc10639422e6e084f8a113370444c50879b82261a842cdb11515420e6e482c4a1033744277507f9b5a169283ecdad147541ee6d686baa0f336b449f5077976226da83acdd10de941ce6a180cea0e33744187506f9b9219a2836cdc9034536ce6d98150a0d72e1c47950699b5a23fa833cdb3133541966d98608a0c736c445450619bb215ba82fcdc50a7941766cb8210a0b7371446f50599b8a05fa82bcdc506bd41566e78762a0a7373c48150519b6211ca827cdb1015541366e78568a097373c57a50499b8e25e2823cdc70bb541166e38124a087371c10c50419b7a10d281fcdbd15c540f66de824aa07736f402f50399b621bda81bcdbd0c452d365a684d6a06b376457c5033979a1f82818cc6b01b940be6d98190a05b3764360502b9bb203ca814cdc90d59409e6e78b0ea04b36c40a350239b620cba810cdcf043d407e6e785e6a03b373c1ff501b9b8a07e280ccdd9071d405e6ec8766a02b36f405450139b7a11c2808cdbd14e1403e6de828aa01b3514492500b9b82126a804cdd5022d401e6ea85d0a00b373c3be50039b9e00aa800cdad05253ffe6de86729ffb36f44064ffb9baa21da7fccbcb12793fde6d689f89feb2d3447a4ff3970e24ba7f8cdad0ac93fbe6d686789fdb36b40da4feb97ea229a7f4cdc101b53f9e6e08a209fcb370441b4fe39ae602327f0cdbd0f7d3f7e6ea80549eaf36b40f74fdd97ea2c127e7cd531f9d33366428dcb13bd3c965c3854b1b2211ec0db8f2311e63c941e24e6998f639a2747cdb71d1d3e665df8f989a0737146814efd9b223bf279bcdbd1e6d3ce66db8f389dbb0e0c76e4cfd9b6e33f2736cdc51cd93d466ec8f509d7f36c47cb4d71987a35c268dcd2b1a3538c66aa8e309ebf37647af4f7b9b623dea6eecdc5129634fc2d84e2f9baa38ba715cbbd1c55381e63d8e069bc336447914faf9f5e11027b7cdc517822f141e48d270b613abe63d8d911cd134166828eaf0b3a3dbc1354e1d9baa0dda707cdad190231f437f8e0e9a0b30740f589471a0a031c70e83c69a0b3144689843d0cee13c45858d051bc22b0c6ea8be510322edc2e84de1958632cc6f08ddd104a265c75f8ccd18a2344c21e867709e21a2439280c31b3e3cd45db8fdd018e2c2c3f18be51ead3f7660e81eb1c3a0f1a7edc18513ee25fa757c7c1176e37544a38be51e9d3cd65f98c8118fa383479a8eaf092d34166d687e319621bfc7054f6f9a323144689843d0cee30740f58c11025a2234408891915da031c555823512b20d9432888691ede34127ecc5190d013f5e1fd8d649fab36c435d800f07be0f3c28c85610c6e29cc63089029fa728e42354fd19b8a28e42738b3a9f9f36dc03582970c693f366e8888a9f4b35b47d24cf399da183c60e8cf3063607aa685cdb311693a2e61c8cf699ab36cc2854ce39b5a0c1435d4ec9966231ec7344fb19cb21fa44ac82350c0a19447d88ec919c621a413e81590b4e33542598e8b03d53db665589a49bdf37bc4a24ce392b2338c4348f6d112d341e68383c10e5212bc2ce83651cc2342a7e5cb311f930f3c4154fc787fa0aba7a2c98317663d127e2c86f1d9d3f0e2a2897f0f8e20427bacc47189233dc7a1879d1c8f35841f888c4968f370409b4f69922e37546578bcb1b4a3da2710c6e305f213647108b471686391a710ce211ee93cbe42888d5088e3cba7e0c0271f730c44669c1b31d83094c742ce8501d20f04760832519a613847dc86629c97392c4ac4fbf878212ba72cc9591cb233e27dec75b015a3eee2f18d198b0a3d6e3878cf199e211547ad4d0f831633d667a8d0f1d5234627dccea906c9) (q (ReplayFast.packedGroup 6 0x65a609cc0d18263372934d1b719dd499e75388971e5e3994932cd0924c719447715261a36e443292fcddd1d3d497627a854b20f2345c670525b9c4a37a292ccded16fa2ddc8529257a49e46e292ac19b175a2792929cb7d16ee33ca928d1c1249f311470f51598dd62f045e1901f0df60c4c8ac91a51ebe2f747ff524d97de2fb42ba8eb0a497492c5bf8b7d16ee47047518c4f189a31147d98e1f1c49492e5bf8b771bda33ac924cc49188e38947d94fd59b9e3f52701cb851b2e380a664c0690a5e26fc557872d056e22ec3d58cc89e43373c6c88f209beb36dc63d8df49f1f32bc5e58f8e9dcb373c7724e3f9b7a2f2c71f4e9d9796329c74e50a180d214bc4df8aaf08424282923c0690a5e26fc396804d19913e1e6d88d8d1f0d49166a98db7080618d27a7cdd517ca3d3a78fcdd51e3d385e5ae8e1699bf32a466f52439a5e18ec3db874a9d232fcc0ba8a871d2149060ba8409201941de28c834f20ed48fe1e78b1d201948f669780ed13561d2a91dcd2f14ee186c3a550318b722894818505d970a16e417f905ca4730fc424f90309ff334bc38580590e9534b669686490f2e3fe291bcd2f0c9210b43a5523597e622842808e90a46722842939076a463228441e9030a45f2e14450896d20b948b669681f51ff148ae5f981411d2148a65f983291d21489e5f980bd1d2148965f987091d21488e0b79076a4431c9c83b521f8d4e40c290ecb8510f2417290dcb850236417290ccb8509be41727cbcdb10fee152c7cb4ccb9aa2332a7c9c81916c63e4a798cdb71e61485e61f8daf0669485661f8daf0295484e6eb82a0a423375c0df520f9b7631fc155520d9b7631fc0e6520b9b7631fc41152099b9a321c06852079b72040a902cdb90b793ab65e38eac9e132f1c78452039782372c2c952019782372c51351ff9782372c1db4b6b9b5e2dac4a951fd9aa636dc03551fb9aa636dc22151f99aa636dc12d51f79aa636dc31a51f59bae280a8f9cc3f1b5e14226e1cdc3191216d28f8cc7f1b761a328f7cdb718f616828f6cdb718f628da8f5cdb504ad47a66db8c7b03cd479e6e68c870d3547966e68c870569478e6d58c310ad538de6d68e36a3c3372c642827aa3bf372c6428192a3bb32146e587f49b7f32046df8c8b108d476e6408dbf19160b228eccdc316de2ae26b4cb670a3217ac6b44d719a520f3c1388d70a3af01a429789bf0e8642828eacd2911421f9c6b851d396ce22842028d689b3736e463e8d9a9b3b36e463e8d9ca3a32ec43fe81ab1015473e5d88a770abe202a8e6cbb113de202a7f1cbcb02ea27547f151cb979614643278fe2a3932f2c1e7826f1fc5471e5e588a10fca3f8a8e2cbcb08a63f8a8e1cbcb03123f8a687c9590402343c369879e9c93256472482009d4f25646878ea69cd70f1c73584470ad934461e38d1101e218e2751c1eb1d461ada78dcf1b03d53cbe79781eaa38307ac18d83aea37f07ac27b858ca37b0b4c427869f0a2933be169884f106233ba8ddc2d30d3e0562787cf0f06653efe209803f10f624da729c41306ca394c7df4cd1882600fc72987909cab39542094e5d9cba104a741c365007e3a0c2574f1586ca13847df4cd799ae0d927decfbd06a60d9275cc18504d63b0475c4d19830a09ac68c89f702593eee7dd829103093a7e0c28ec11d3d334e66986f904d53c161358f051a313ee617687e31f720ff478a4fc185da02247e08a150299392e176886319a2392a73fc2ed1cfe05328dcc6b7026a1e128dbc0330d6d3cee79d80c29d0b3a143168544a36b1f1c2a24fc78fc602247dc8fc6a3671f8c0448cf1161612328d8c7e31616031a7adcf5b074a1f8a75dc0891d7633c2667c997115e333c30b4e959d2a265a67ac03f09c21e42778ccf51de12ebe3fe8645175d346e3fe84e31a3546be3fe8358a35b1ff446551ab8ffa11428d4c7fd08d1469e3fe8052a34b1ff45734d418c760f946a051a38c76047c68d51a18c7609828cfc63b15b1467631d86bea33718ec3ab51998c76022a8cbc63b05513f760ba81231fb932e60ba88dd1971325e0ba85bf192d3b7e0ba8ede98f305d427f8c78a32b05d459e519382ea2bea8c8c17513e5463e0ba8696a31b14641028c96a317146409e8c78969b146452f8b4c9ac314644228d60a313146433a51878a3224c28c2c51907ed460e28c803ca30314641bd517f8a321f3a8bec519092545ee28c84969b130f3c0498d88a2f30f3c3708b4ca2ef0f3c0718d60a2eb0f3c1c95173879e0a328b8c3cf125545be1e7885ca2db0f3c156516b879e034a8b4c0ed143a41ca8b3c0ed12c235025c1c0ed11f62e0a7ccc0ed06923e628b2c0ed0606346a8b1c0ed15614586076825497e329dc4a88bf0a2bf29dc2e48d40a2bb29dc4e68bae9c6329dc29f8e30a2b729dc140515994ee05e28abca770e5d45562dc82771b11454e2dc889d18f141ae2dc87b320d5315e2dc859b18ad45462dc84631699453e2dc81db1ac145362dc8a18a2970fc40108fdca2930fc43218cb8a28f0fc41bc906aa28b0fc44268c56a2870fc44388b4ca2830fc42b9513f87e2074a89ec3f101f544ee1f88a30a2730fc43bb513787e214b289ac3f109153fae385832d1fd53fce38583bf1fe544ce3858289170544c638583b0a25f1c2c4da512d8e16214a895c70b0aa144a638585d8a24f) (ReplayFast.packedGroup 6 0x357c87353779a3a2d94869537597d2439a9b9cd3921a54d8655d8cb7196a4d649b05371996e32d478793691bcd49f66768ded183a4db29b7d36f18a249f466b536f99da37b460e8ee31cca4db67518b7125954dae7708f3b26d32fac6f15367963246f4886936596e246da9b1cb65153a434a9b0d361176647ea9b0d35915762ecc09991fd1bc634ec69c8ddf26bf037c869935d975a439a9adcbb3130647ea9acc5dd073a4d5e6f18ddea6ab320463e8cab11794d4e5f287c11c9937e66fc903ca6a3053c7f7534f8aea17741ce8eb0a69b3a4c7688abb0faa3aa45dc8ced1bda30749a68ea31cca3b8c3288235214e3dfc66b934923f6282c7f7534d8faa2ee40a78feea69748d42d5902aa6933bbc74985dd073a3dcc78753479cca47029a2cb7b16f2306c6088e2b214208dc7f75343990231f465588bca683306c7098c11248f38845a28b491696491a99fc00b254d4cf68e08ee31cc94cee6c9898b1f5237bc985532fa65e39b299ccc8f25394cde60e8ced221a384c7538f2f1632443c60d8c45236e2de47108e931da21f5499b8ba7029e3fba6b3ce9722fa30446b38f36a66f3a4c76887d526614cd6689843d19fe3eec7ed928fa51e335a997cda3265d4cce5da814f1fdd4cc65da9239829e3fda997c40f028a465476385031b2e306c6c9932f0642262c722922918e648e2997cd931f513efe331932d191e3efa996ccff1f063ef47bf928ea657168c8645239a2aa34bc91c5329a45e2cd483c4e5d991e3972993cbc91ca94c968429323a32e2342990ccaf010a472a822cc8318fe411298fc5cb21214c766278c4d21fd499e9338b1916fe2df45bb9249236e313c6268c451f6646f4712531b9e52198a98ccea90cc54c5e5dd92ff1d114c5657980691f5e453a989c7d5176a43844518feca6234174965530f9d96386a5b4cb6f16d2426a817cb1b205d4c3637f9078a617159c8f753099892311c6b05249a21a492467753078cc63a4c7688947194e333c942cbb725094c165bb8b7d1d4633aa981cd431b22363497f8d0f17664c0620191f8a5ff3bc477152fd998a423a97dccc7211d4be662891489f6f32d48554ce99f2a33a47db90fea5ef40ac71d8e1ca49f356c80b52f5a14a4bd49358ded221a46e4531924ea5eb46fc78d910b188a298c67552f38e522f247298e551cc2198a978c3d1128e4abc39e8be31ebe3ca4977c33d1bc54bb63588fdea5d74b9c66792e98d624262973c91104363dca972cebb1efe1ca466b843d1f6239ec74c52e39d4633aa721c5cb05d640f473688ab1d6d3a868df8f1b188a33aa760cec104061e647504cf199e2002c2d18e42a5c30e2c68552df9e26342a940d1c125014a6e6af929aa5bb134480e52db9186091496ccfdb1d754b5e36c901ca5ab353481252d38c0e4282968cdd120694b3e8c59224a59b30ec91752cba382387a964c34515e204ec9528f1313ea07cc7c38d871f51495e8528ded09b6119c92b52c7a0d2282c8fd52c59cf6429c8d892c3254e3f6a961ce7b214e46c40058fdaa58346dc70f52bda3824af295fcf1b237e2dc467552bd99de4ad488552bba1462c648db8b7123754ae65a28b49256f2bcc8eb52b596e23a8a7decf831f7a3dfc959d0a71f614ac64ca922ca55f2b9439e8ffaa55b1aa471852ab9c363442953cb631a4e4322683c7291a0e3aa476a4f81a14e3dfc21e91b51cf63f6c77491b11d3228e4112826d1ff948ce8a5844520a531d662d8c45197a31d46428c6b18ca303c6488d931cd21e545988ef321fa4424882916d1a2a3f246d18567254a48cc6428c1d10de3e049538e931da232ac6678d93197a32147348795221231ac62d8c7518ca44146a28bb11b964a4c7944f819f023dfc8538ecb1c363442919d23323be0b2c955834520a2485411d898b21894aae6c98cbd18b631146cb8c4b18d631946338c69181e324443792ab1b2632f463b8c4b181e32444378e6900121e547ac8e3922fa41dc88482cb1fad4aae73480090f2a3bcc71c917f230241dc88491050596159c33391e3133e42543e990c4a54f321476a92a7183a335c7bf90a71d96386c68852a9816641f2953cd090ca23b8c7449258a54b31ac633813b19a94a4e1f990e69e1715d47854f819f024a4c94f8ea919ad3f5e67b8fd721294a8e6228ded252e386c8868e57254304548dc529f99224a765e48cd0a537426c6e284b523b14a6670d8d10a52f429494ace1b1cad49ae6078fb524d62d145a491d6a52732443318fbf97923efa948cf291d26008c73a4f81981e3e0c7de8f7f1f024a3e853927e9cbb3a5472e528d957615d48b18ddf1e76008c6ab90ee9cbb2f2472e528ba2b6109a926d24d19f54a268d8928595ca3d3a943d26716322dfc5be8b77250e4a149355287a3822df45bb9280a50b44348de8c45236d4a0e6d480850b96416292dcbc1178640843d6901ea503442c6778c451d4549665bf8b7d24b24a045bb8c4519d631345bf91bf24b2496a940d26b1e3549fe11a8ecb0ca249f67339252a4f735ac81c527999da49ac8835277a4da379a93acb7719d6499c5bf8b7d236e387c676926b1cfe3a8c939c6511ccd498e7328e7f24c549c65f78bed24df3cec770926d9966378a935cc1924b5304e7788ee31cca2df45bb8ded24b2395c70d8f3d1a1249469288ea29f233e44609872d0e86)))) (q (q (ReplayFast.packedGroup 6 0x429c7bf8e931da20b7c42a8abb1e1e398468993b31cea50a469c8d471dea343c0e2875f027646d411d9232a85347dc9228db50392343c805813b1b9a48caa13d2ff1d5e00247798e390a6642548298dd104763e02a12d10d23823a9c7354df5986e3114a0b8df5162a0cfc84784eb24120b2c2b3909523da374400487951eb248bc67b8d6f0ea63e029daccc120a54cbe61b8eef1cc2344c21e8e7b183a30449a28e9911863dd61b78f74a68b3bbc6678bb71cc2344c21e8e7b1d263b444a39288a7cb4b9c9ad53fb9bea41328b5cc111b2639a4764800922d63d646b28cf6a76f3a247ca53bd9ade043c701540f91860dbc7a153f588223ffaa0ed38d016606ec6fd907ca7e74ce49f9941d26724fcc9c88b1919da4fd4a0793f3277a2d7c6d88eef1dc6194411a90a71cc2344c21e8e7b1d263b4413287d5176a4edc74c93fb02723ba49f28dc90a3a10bc73a8fdb1aa2348481253fb976a3bbc7498ed10faa4002a07ce1f2376503c9a053f5a7e64e4458c8ced27ea46ec8de934116be3bbc7498ed10faa4fec6678bbd037a4002a0ed41d1dde3984689843d1cf63b8c32882352362320463e8c3b10de4d1476782bb1de641746be8eef1d263b4455d8f0f27d6333c9ca8e6925fd4d169c88b192826443c9a08bb5188a33b488691b71dde3984689843d1cf63b8c3288235236221bc61d90a71d263b443ea8c8118fa4fac66793451d324cbc7678dc905764ed4779905d25fe35f4734541d99da3074a0e92caa847135485f54219dde398460d8c171de6315ca0fc1b723d94e5e28982cb272d50767538e6aa8370d1473a5419a09a135465c54179de64174a0acd7d1cd14d161c89344a8273bbc7308d13087a39ec7718651046a46c44378c3b190231f46b5921922f63f12a08cd512049503e5af8db11dde3b8c3288235214e3984689843d1cf63a4c76882650faa4e445da93e9276e46dc74c940f176a3bbc7498ed115761f546a6940ca81f4bfc0db91ed0012359c6e4842f0a3a3f6c73a8d211aa24092a06d1f727e3282c83453e59ace18dc9f253b796be0a7c80053bd9dde4e446229341214646dc6d88ee30ca208d48538f7f1cc2344c21e8e7b1d263b4455d82651e8a4bfc9de8e99276e4fc2997cd670c6e41329cacbbb27294ede6e493b6a7e3359c9f853bda72231149a090a3236e3bbc7308d13087a3a4c76893bd1b9222041f7846d1fb639d46b7810f265d502e34487751ee550262899052a80f3bbc7498ed1128e40245e99006a80b19f484553fb96be3bbc7498ed10faa2ed49fd9068a80719f4a00c15721114ffe5dd93b2a7fb3b446e582f7021e379c7ed8be926f14fd677793f51d4e39aa9fdcbb51dde3b8c3288235214e3a4c7688abb1cc2344c21e8c7f190236ac50588a311663ba4358908b037627fc7798e731d5e426497f8bb11aa64fe68fb8d3721c14fde61d886f268645ec90c4c059806301486e53f5983a4704851934116be33b460e8c451bda3a8c7498ed10faa4fa29f9ce891f294fc60048637209a4fbe8f682f727db159c72253a1a74241329f5c86f187632ac9a182bb106a41747398d871e8e3a4472253e9976a4f9e0a79068a7cb414c826899f05ee39129aacef31cd14c466768c1d259647048868d6b187621bc98882bb26a94f8e4368ee8a7c3037c5f190e69bfb37f47ab52b38afe0fcc7b953959a9a4e52782cf051dd24aca9efc6a91e514f762bf83f326ad4f6e9b893aea51f47048864f058e5210f467f8f051dd24a3a9ecc17322ae1bec81390050db21c64781538d98fe3204059938ca7af2ecc6a691fc9edb30e46408c7d1ed94f5617a87c1204e3d9c2bf8f72a7a71e548f74edb96ba2dd45b98dab0c0e3b6c12c8dcb1a46434a9e8ccab25d14f3e692883f21a54f3628d8ef4a793312c9e4536f99da307492992cb1896335a609ccff19da3bc479e8c13046a429c7bf8cd718964dba9d6d393275a3b8a9e5d3911632307485191bb2382312c6228e65236e4f265be93aea78f3ba427d8e98a78b34749b153c38596424a7e5cfcb20c94eee9dd9024a77b2dec5bc826527222c6460d8c11277a33249e0cd1f277f2d8c99553bd83ca3dea999d33319e54eee6a88e74a7734bfc73253b7885e156c28e8fdb236a39d469089391aa2408a9c1c0df1e524e0c6f153b59efe3bbc7498ed1157609947308d13087a3c3c9c88b190a3a156c2178e75236a3f6c6a793b317724d04851910f236e24e46909022a767353c7e791fd1bc6008c79453b198a24ebe66b8ee3275b3dfc32890a704694d1e60e90a31dc64d1a9d5ce7321314ea67448f94a6e72aec5dc8b5d26e647f29d3cdcb0b96434c6928fdaa74b3a4c7688abb1e1e2dcc6768c1b1c26428c8868e211a3a35345dc8b5d21a647f47e78bf91ee54e8e38a8e0121114e8670487cc9daf3b5c736539f9d6640da997cc4b1a2610f46418c7d1efe3f6c99791b4a73b0fec81b539b9222086c9ab539998f220d29cbce390276430a9becc8118fa4df29cad2e723f94e4e7548e6119ad4e4660e8ea71e5d4e3e66b8f7ea71b1ac4845538b8afe0fcc4bd926e9fe31f048044fef9fde2e9c7f85389a65a3974768924d1d263b8c7778651046a429c7bf8cd7196a32dc785538796ba40029c2cbe51c994e0e5d9813323f54e063549376a6ff3d1c8d8537d9d9e46c29bdc4a126f3) (q (ReplayFast.packedGroup 6 0x429c9c3910ca7eb5094a109437067e4fac63b90991c3a21fc16583051ba247b485f80091eb241ec3a98d671fb6346475d8225202240542d193f4a5d74ce49cf8eef1d263b44a1a93cf16ca2e147308d13087a33b460e92eb267250d45b28eef1d263b4455d8f0f176634f49d98f291bce39d46f18ca91b3e3f3c69c90d31b964e92975d345284250dc299833f18ee414c826909925d6372c1659377217e44344b18f60a7eb274c12c4d67807239e66d39226a84b3724a1a93391dde3984689843d1d263b441328cff19da307497f8f3d1cca08d48e090a71fb61ee41228e75221a354468e9024a70f08d493991c09ec347047ed8e65214e3d847715345a5fe4d129f9d04d1d3639b29a2ce891f294e968268e9113814e7e7778e611a2610f473d939f236208d43288ee32751506ea1a93391dde3a4c7688abb1e1e4ecca0d93a4a73f50d45c28b7126723bbc7308d13087a39ec7498ed10faa4e449e7939f268a4e7ca1a8b8526723bbc9f9938727e637247778e931da250d49e793391cc2344c21e826527222c649a38651046a429c7ed87b9048a39d48878d1d1aa240929c3d341176a4e1ca12942127d54e1e7498ed1279e3984689843d1cf61f5467f8ef11e7a4d1c11a9341270e429c14f8e791fb54d1666793bb21464d1c8db86511de206dc11a942123da429c9a284a90a0606bc0048fdb1d3210bc63f8c9318fa323c6b390371f4a41d29ddd341037a4cbaa12ce931da24f3c3ea8e611a2610f49a0938702720a7c7748d19085e3aea9f5c33f03763bbc73086b119be3df44cf90bea7e74e7c9f98bb526824d1c9f58ef0a7e74e7c7778e931da250d49e78b65170a4ce43ea8e611a2610f49c88ced27e650849f5853326824e1c829813925d641346e5937726ce144c0ab90bf12c634629f9d435170a4ce47778e931da21f547308d13087a33fc63f8c8125fe3bc479e8e65268e08d493e9341270e429c09c8ee90d62055c33e93f321154baea1a8b8526723bbc7498ed11cc2306c60b8d911d5e3b943ca8b311b96440468a90d318c234a482853f39d86414a9cfceef1d263b44a1a93cf16ca4ce455d8e611a2610f47878bb3273e34f49f993b31e52379c9a08e751bc604e40de8d9f02663f3c66791fb1a7232a48698dcb246a1f3430a904d25d61ee468c53eba86a2e149a38651046a429c7778e611a2610f47498ed1279e3f6c9c88b71214646dc0db91ed16623454a10850326722c646418c7d1cda372c4b19377217e443c6c8943516ca01d429980490a062e1499c8eef1d263b446498cb31e520b2c28986a9218a415486991dd1a523e949f553cf96ca4f3a9f5cf8720a20da4909532fa6822ed49c3539fa86a3bbc7498ed10faa2ecc9c393f3983a428c8e08ea71cd534f65b28bb3177e2aec3548be921a634f469c90e1028647da9c3d387268150d6a1a93f326724e7c9f99339276e4cbc77793b71dc6194411a90a727e630dc99c8e611a2610f473d8e931da20b7c07a93eb284a50749dd8dc927ea4bfc6fa8dcb05ee043c7228de71fb60b2c2b38d211b8a47b451c80091d323d6471c8cf70ea642529ddd3f3186e4ce477793eb283a50949db8ee30ca208d48538f7f1d263b4407a82651cc2344c21e93bb1dde4ce47718651046a429c7bf8c371cc2344c21e8e931da22aec1328f0f176635349d98fcf23ee491473a8de31b6a343c1658d8f027648cc11d91b5281e043c7ed8d21121a4b529ddd2ff27f60bdc0878e451fb60b2c2b38d2123da00247798e390a6642548298dd104763e048da83fb121a4eea997ceb51dde333c5f28ee30ca208d48538c451cc2344c21e8e7b1d263b444a38f0f268a2edc74c932f24c24bfc9fe842f0a3a3f6c73a94291e52378c34492aea7fb3bbc6678c371b2e3984689843d1d26323c9fd82f727fa39146f387750ace39d48f68d9300122cc47798f5920ee39f4299907d1b0a414a9cfcc37188a3bbc7308d13087a39ec6408c7d273e333ca1e8ee328261944930823525fe50c48d8543d9d123e52a1dce1520a550d66768c1d25963a9c735543998723bbc73094390dfe383c83e879d040e50d48a454399dde398460d8c17190231f48558c5722f638e47068f47217d50d67398f46a86f50dc37f81b7286a41f2a1bceef1cc2306c60b90ab215a3d646ff907d09ca47b2a1acdf123d950ce6d686ff1fa950c64378fc5282e0aea9cfceef1cc2344c21e8e7b1f2a4fac8d882350ca23b8c744516b98fe31f48b58d9307f64e7c764542f97ca3bbc7498ed1128e2edc957542d9032501aa15ca7908b643c2a14cd5b17ca1284a13c77521cd36161cc8cc1231636147d452619dde3a4c7688abb1e1e4e44676939527ca49829facdc9214e3bbc7308d13087a39ec7498ed105be2aec7878bb327ae35349d98fcf1cea378c3dc851d1e523f6c74c8bf91a422da651c8dc4a81f380c8268d8704ba39f47d45425a7e64edc6768c1d284a3bbc7718651046a429c7308d13087a30dc99c941d1dd23dfc73d8e931da203d4a078e99044a2da46e4834506fa091473a91b51fb609b451c93f496d33bbc7718651046a429c7308d13087a30dc99c941d1dd239eca078e99044a35ac7498ed105be12e407a8e031b960bdc08793fd1c8a379c7ed8bf705962fa451c8b6924aa11ac5ac8ba716c6096454689d3284e3bbc7718651046a) (ReplayFast.packedGroup 6 0x37244d68ec509023a629f9ca0126814e9e9dd8eef1d263b4455d8bb3269247f29d0ceef1d263b444a38f0f0d064acc5db8be515ca40229efcdff24394ffe4598ff6a84b1184722542fa7763bbc7498ed115764d248fd53f58e322fa4583939ea6ef3a9c7355395990631f46b78da320b5504617a900aa86b4eec7778e931da21f5460e91c121464d046798b5f14024cc29cfcd5721cd50265f286a9284f355ca1353bba7763bbca048ccf273e50d45c293391d263b4455d8f0f19fe33b460e9411187250dc9ca9411286a2e149cf8c39286e3bbca048ccf176e3a4c7688abb1e1e4ddc73292ff25ce50bc9fa5377a82250d45c29339273e4ddc61c94371dde50246678bb7277637247308e931da209946768c1d238249f437f8e0f1c1641f46f38bb10f3a3d64a179149284a019c2898d5f058242bc8738daf0eea39d41a28f7b22194e5685382350ca23cf4771939527fe399473a91c1068a4432a08d3bb1b923bbca048ccf286a4ce47498ed104ca1f5460e94111dde4ce4a1a939f2812333c9bb93df1cca2e147498ed115763c3c6408c7d27423bbc99c9435273e5024667937727be39947bf8bb7277637245c28b7516e63984689843d1d263b4413293911632320463e8be3285e4bfca1082bb1d9e372c2e593a71fb62d745b08d5f2682096487387751cea23e41a291b5221e1e4c7bd53a19bce13546588ecf057620d4a108e9125fe367c9ff8e74a823429c11a8651268e3b8c9a0932f1cca0e448e08ebb0a3a230ca088e74a85f3bbca048ccf17c64eeca1a93391d263b4455d8e611a2610f478793ff25ce39d48fe87b91a763f6c16090e6a7bf2e147498ed10faa3984689843d183a31fc6408c7d238249f48519341265e2d7405a93a71dd23b3c0ab867d27454dde9dd8eef2812333c9cf943526723984689843d1d263c3c7688ced183a320463e93cf26ee4f7ca12940b1cea364c3dc83451cd23f6c00490a722f608d470686511bce3b8c9c0928f9cca4a3aa05ceef1d263c3ca05942ea7774ce49cf93bb18723bbca048ccf286a2e147498ed115763c3c7308c1b1926305c64793a126724e7c9dd8eef2812333ca1a8b851d263c3c7688cff19da30749f990a7046a19447718e65238249f49ef8f3d1c1e379c5f593811bc64434289943aa7434e8426a94371bce2fac6f1941b24fa42ac8568c571cca3d648c491950a664bfc67b905327fe49841b78cc11cea41c47a8541b8dfe144c83e90531bf614ca9efcb65176e2aec97391fd23f634e409990d327be378a9ddceef2812333c9cf9435170a4ce47498ed10faa3984689843d1e1e33fc9dd941b27763bbca048ccf273e50d45c28b7126723984689843d1d263c3c7689391183a4e846e593a70b9613545d68b5d1fb6379c9a08beb1abe428c6f190e7238246dc28992e71cca414ca1c92fea837429c11a8651268e3b8c9a0932f1cca2d7405a927d2742372c2e584d521a6379c69f8d2517c6439c68c92e702ae3cf4a1c9052a7e73bbca1a939f27e64ce2a1cd4210a654e866408c7d27423b3a9ddceef2812333c9cf943526723a4c76887d527764d1c328823527e6429a9d4d0a7048a3f6aa04d409273e4ce4a1a8b851dde398467f8c1d190231f49d4943928364ea4a048dc9273e4ce46559435170a3bbc7498ed107a22aec7878e611a263e5472b8c1b182e3dfc69e82bb106a38248a68c57284239cc3e68f47213238746f18cb910fe25cc6e884d5211e3a442758c611a8a35fc6bb8d9f236a342c73a93b30e2e3bc49759018a837429c11a8651268e3b8c9a08e65176a4704a0d8f3d28420aec19f8ecf1e92508a9d4d409273e4ce4a1a8b8528724dde7778e931da250d49e7939f26721f547308d13087a33b460e93771b9250d499c8eef1cc2344c21e8e7b1d263b4413287d527222c6460e87b9048a10bc73a9411238239947718651046a3a649d4910f1a3a354481253779fb6429c11a8651268e3b8c99793a91cca083c96d91c126ee44329d4d341053e4cbaa08cced221a3474a0853b397664ecaa04d39f267250d4777940927e6429c11a86511dc64ea2a04d39f267250d45c28eef1d263c3c6408c7d28123bbc73088351c1239cc3e68f47283150267678d3d09aa429c6f3823517d619446f18ee31e8e399471c927d0c6e502269eccab1cc2344c21e8e931da2320463e8ecf134a2d9c9d3543ba8763aba9f9ce931da24f3c5b28e611a2610f46418c7d274e4fcc7ed52eb9a9638ca9cfceef1cc2344c21e8e7b273e46c411a86511dc63a247ca539fa73e50d45c293391dde3a4c7688e611a2610f478793cf25d6333c69e9345284a5084a1b8c771a0a3bbc74987b91ace39d46f38775285d34167ed90a7046a194477193b6a68b3bbc7498ed11e1e50d49758ccf1a7a2f949e78b65273e36b45c293391cc2344c21e8ced183a4d14a108503009214cc829904d1b964ddc8698d3f1a5234146e58eef1d263b446418c7d12c6416c6f38da321ce1dd473a4d059fb6477485382350ca23b8c73291c124fa443437f81571b223f54682836f1d7534f65db8abb1a7a4b9c9facf2923f604cc6f152eb9dde3a4c7689435279e4e7c5c28b7516e64ce407a8e611a2610f49758dc927ea3bbc7498ed1286a4f3c99c8abb1cc2344c21e8f0f19da30745d98d3d27663ca473a8de30f720d147e78fdb1a9a))) (q (ReplayFast.packedGroup 6 0x19447718e652382428c99993409f4740146e58ecea6a339d49788b8527763bbc7498ed10faa3984689843d183a37244ba90451fb6429c11a86511dc639948e08cf321464d449a04e799a2a49ea822cc3b190631f452e94170a0639b299bcc3b1b9250e49dd8eef1d263b445218e611a2610f47bf8fdb01f2281c0909337200646d46b58dcd245e4114230898b1c894cbe5c28eef1d263b443ea8c1d25fe39948e090a326664d029f9d3a11dde3984689843d1cf64fcc9d591b1046a3fbaa0ecf5b1cf6028c3758975221a46cc7ed8d9106de3c429a2cced14ce17549a2910c9ee72c1c5068f729fdf19447718e891f294eae6558f6d1c1620d418293aaa7e74e849dd8eef1cc2344c21e8e7b1d263b4452187d51e1e4e4458c93f31fde50842548503100a3b643288235214e46c47bf8cab283a2dc499790a3236e39e49c88b71214646dc0db91ed0f2a429c9dd8eef1cc2344c21e8e7b1d263b445218f0f18fe31f47d18f4b1b924e749c88b1914ce17549db539da73a3a6273cce751cf24d746e488f701461dc4801910f236a37341b48d0ca83b3bbc7308d13087a39ec9d08fef1db2194411a91b127e6508415d9391163246ec9a08bb519563a4c76887d5190231f48008b67134939e66e5834101be3f6c73c8de69f47372c06f93951bcd3d2e6c98cab1d8a3c7c6f153b7a68a443a76cceef1d263b443ea8ced183a4d1c771932f1cca4b2a7f7d3a127e63bbc7498c8118fa4e9c6558c3b1fde4e849f993a7187632ac6408c7d1b2639a4004917b13493fbe73a8fef1b96505c15d823e9fdf31149dd8eef1d263b4452187d51cc2344c21e8f0f19da37b460e935d1b9223dc375897520063fbc6418c81214e3f6c52e8ed89fdf08d43288ee31cca470475190a317423fbc9a0535d9d8a40146f18b071e514e9e5c293a11dde3984689843d1cf63a4c76887d5183a46c411a86511dc639948e090a326664d029f9d3bb1dde3a4c7688abb0faa3c3c9f98eef1d263b443ea8ced1bda3074622934d25fe39948e08ea321464d045da9350a7e74fcc99793471de22ecc9a4942f27064e9c0998d3b1a72378c869935d1e514fce7778e931da21f549c88b1919da307496591bb1cca4d0497f8bb5285e282c7f7534d988a4eec7778e931da22aec730939126924d6c8db90a3269a4d02a1acb8527763bbc7498ed1157633fc3288f3d1dc64d249ad8e6519e54e869dd8eef1d263b4478793a1199e50d49f993b7170a4d8c9e78d3f1a5234e47a584810be23e8c7778e611a2610f463f8c7d283a3dd46c98ee91a323b2475d8eb307f645aa7d1ce7527ea3ca46f38de3141a3e8c6548eef1d263b441e88e611a2610f46418c7d284206ec281833f271a387468c8dd11b4e41846e4905a9f473e5497f8e889e974edc9dd8eef1d263b449b18d1d1a7234fc54e8b8527e64e84667943507a2290c7878f4b276e4eec7778e931da24d8c6948a9d170a4fcc9d08ccf286a373c7308c1b182e50746c98e691d9200243ca83c51d8e3d6487e91011d6a1bfc7d193bb1b9e3bbc7498ed114863c3c6418c7d1b46417c82d91e11b9232cc69e4fa3999a4e548a4907d18ee3c7a7a5ce7527ea3ca46f38de31952283476290030dd621b460390351ba23d2ca108fa29e970cfc70e4df59b4e3d8c36f917b244945ae30e90369f473bbc7308d13087a39ec67f8ced183a3cf497f82351cca429c74c91c11dd244341b78fa2a72b32a4a07cd9f246950767ca92ff1d114ede7538ced183a4edc73592ca9eeb364c73480091fb24e32a1dd14707894ede77793bb2742333ca1a8e611a2610f47498f0f1da230dc9db943b11e212042f88f75186e364c73480091eb238e483e941d060a3ba484a83fb1d753dd673a93f51e52378c7ba941d1dd150ee9db9435186e3bbc9dd93a1199e3a4c768943b276e50d461b8eef27764e846678d931cd200248bd8f791dde3a4c9dd93a1199e50d461b93b71b2639a43ca940f1dde4eec9d08ccf276e364c73480091c720f147498ed114863c3c9ca8dc91d8a40846f18dcd0596159c8a5817b21294e5677793bb2742333ca1a93b71b2639a43ca90fd001238e47ac8ec91d8e30dc6e7939520fa45ac1828d6b213237d4917543b9cea4fd46f38ca91e9650ea7bad3bb141a30dc6228eef1d263b445218ced1bda307460890a71d7608d43288ee31cca470475192d71b92028c7ba4f4b9b96503ca0b92270f2a50966bf8e68a8774eec7778e931e1e3b449fa8f291bc628346228a431cc2344c21e939119da3b1480180a312ea1b6467991b71cca44347718d6b1d5e19443ca82351bee429ca1d8fda9ef33de47a59424a81f372c38c922f1bce361c65492349beb32a48ef4d059dc63a247ca53459f4a3f6aa0ccdcb0a364bae9178d6f1fb54ede9f992ff276d34f67628de29efb3f647be54399ade29749ca9377a0ba140a930cc3719da307460885d502423a647bacf7522194fce9dd8eef1d263c3c7688bb3269250bc9d381331a76378c794871926e950d677793bb1cc2344c21e8e931da24e4458c943526c62a749e78d291a7234749d393f3268e443c3288ef11b2208d48538fdb24c250ea9f9d3bb1dde3a4c76887d527e64cbaa1ad3772869498671e8e68a8774eec7778e611a2610f473d8e931da2290c7878c8318fa3e9473a93f51e52379c6f18da720b6) (q (ReplayFast.packedGroup 6 0x50e66e48c3b0dd61754a1c8e749edb3bbc7308c1b182e3db465582bb1c161bfc62b4f79801245ec61c8f78a7e746ec9a053a194724a9aa1cd4391fb54eee9dd8eef1cc2344c21e93a127e64ecc9cf93ab280a333c3808ee9214e08d47f7539f9dde4e847308d13087a39ec8d882351fdd501661c8eef1cc231fc64080b31c1641f4658879d1bf642fc7008935211546ce68e90d2a7674fcc9d093bb1dde3a4c7688a431cc2344c21e8f0f27222c6463f8c8118fa4ecc8d98e751ee64984a1082bb0376140ca028ecf1b964e7c9d093b31dde4eec9f98e93236639d493094210576320463e81bb280a3b3c6e5833f1e1e3dcc7688a431cc2344c21e8ced183a32ac7b08f4921322d9c85f86b10dbe4d1c7748fdb0b1e25d480e5347a14e08d43288ee3268e39949a092cb14fe434c6928d18a73f333c3b487012682428c8dd934716e219448db8235214e4e7c774901d0cfa373484454059cc2344c21e8e7b18fe32048d88f5b046a194477193471cca4d0493e876914fe333c77486b1280949867308d13087a39ec7498c1d190231f49308c3b1ec2333c3b49341214647047328ee30ca208d49f68ed1176232c47228de70ace355c8f692930012372c8bd937ca7db269415d8ef3282e47b423093eca4c33a4c7878f731cc2344c21e8e7b183a31fc64091b11eb608d43288ee31cca470485193410ed229fc6678ee90d62498484c833f04823bcc70091ed09ca422a7b0cc8118fa32ac4d282bb106a3bcc7399373a3da21fc84c52619da22ec463b8ca91c8a379c2b38d5723da439c3ca8dcb11824baa8d9d3a127664fcc9dd8eef1d263b445218e611a2610f47878c7f1836305c6408c7d1b2639a400487951de645ec71c8fd923663b3c6e593a72202498466792b30ed21c049a093470ca208d48538f7f1dd219f48459089126a373419c90bf203a46d436f8a071fb546ce7308d13087a39ec60e91b11eb608d43288ee31cca47048519341120e1da453f91b3199e3ba41fd9372a4c332ac84c8e1d0d620fec9e382350ca24d1c9a0890714fe49829e3ce7b278e429a9d3cc8118fa3b3c6e58e611a2610f47498ed1183a30ec9d3846114ba26946678de717621da494993411abe3d8485153738d6242529d9d3f327424eec7778e611a2610f473d8e931da22aec7878cff183a31fc6408c7d27664fcc9dd8eef1d4e30749b99435269208d47538e6b1dde3984689843d1cf64e848d890a727e64eec7498ed10faa33b460e91c12596428c9a08b5d176a29fc7748edb20d14dce66787692682428c73591c0a76739d49d98f3d25fe08d473290a72362470485193410ed229fc6678ee919561ac484c86150482382470089a5211630ec33e927ca6934eec7778e931da22aec7878cff19da30743288f3d1dc64d24732937327064b2a9b9ceef1d263b4467f8ced183a194479e8ee3268e39949a09373259550d69f993a127763bbc7308d13087a39ec7498ed115763c3c9c88c1d188a50d411a91b1274e333c3b49341214647048db8e6527ca4bfa9d3cc3b190231f465589a5106a39cc84c82cb1c8a367c2308e90a7e74e849dd8eef1d263b4478793f3199e4acc5db93a719e650bc9788cf3285e508477793f3199e2edc9dd8e931e1e4acc7688a431b264e1c6e490051b964a3c7948be3280d4e1e5db8eef1d263c3c959934d1e522f8ca0352f19cea4bc47778e611a2610f49c38c39286d4e1e73d8ced183a46c49c3941ca51f2edc7778e931da2251c7878e611bc642fc21b8d9f20122ec4913542f9dde4fcc667942f25fe3a247ca4d059eb241e2679d3a1274e3bbc9f98ccf176e4eec7498f0f25663b447308d13087a33cc682928f1a0a4e8477793f3199e4e9c6798c37176e4eec7498f0f25663b445218c8118fa364c73480091de645ec9d18bb71dde3a4c78792b31b924d347948be3280d4e8e8028dcb047e2ec4a03528f9cea4bc461b8ced183a372405186eb12ea41147ed90a71d7608d43288f431dc60dbc94752619dd23aea682ceef1cc2344c21e8e7b274246c411a86511a095076051941d221a0e1c9eacdff1d5d33ce61b8b85285e4eec7778e611a2610f473d8e9319da30747f792ff046a399485391b1238233cc9ea8dc924c239d405186eb221a3a641b78f42a7ab2edc77793bb1d263c3c9598ed1128e290c7308d13087a31fc6408c7d200a409c9ea8dcb1b9a3ba405993a31d9d49868538c371cf63724a1c92611fb54e9e9d08eef27e6333ca178bb727763a4c78792b31cc2344c21e8e7b1da24e9c76c8651046a46c477894210a064cbc9d093a71db23bbc9f98ccf285e3bc4a1081bb1cc2344c21e8e7b0ca208d48d890a727763a4c78792b31da2290c60d8c171b2639a43ca91011f4e42fc9a68d9f196237249138dcb20094cbe73a92f1273f429c7688c831b921bac4ba8fdb1ce2372c36f8de717c64e7a7d3cbb71d263b444a38e611a2610f47948f671ba61f047748a930cfa3e9a9a6c0051dde3a4c76889471e1e39846f190bf086e367c7178dd1205550be5db93bb1dde3a4c76889471e1e50bc09981c91bc63d9c79453a79dde4fcc6678bb727763a4c78792b31da24e9c9a6932f26a24e8477793f3199e4e9c9a6932f27763a4c78792b31da2290c6408c7d1b2639a40048795166245ec7558fa3170a3bbc7498ed10faa307499b90a7046a) (ReplayFast.packedGroup 6 0x4b9c75792fea7ab387c85684671bfe3abc97f5343a6720e242ab88750ff646dc7518e1f221a399497f93431ad630ec75780090f2a38e491784611e9239129a1cccf17ca2ef4959900917a6401a701cdcf118635ac701543f9f4e4e446768ded183a50fc7778e61272233b460d8c1726864d9c9ea90aca87f50fc7d38b7109b64ee4988543fa36e3a8c8868e6525fe119c70f93f79ad64fdaa32ceef1cc2344c21e8e931e1e51a47d39391163230749a090a3221e47048db8e6516f22dc45bd8b9b172e3b8c8dd86511ad608d485394651dde30749a090a3238239947718651046a429ca349391163246dc5b891bb187635ac7308d13087a3a4c7688dcf27ee21bc667921b20ba3b1c15d945f1fb650fc6f39429268e39d2a32d33905f64bfc6c894651dde30749a090a3238239947718651046a429c61d8e611a2610f473d8e931da20b7c42a8fa727222c6460d8c11195639a400487951c7248bca0c846114ba387484c8e451bce3f6c6e9884b17d24fd46af8ee926f239d42f8900b1fca24741fd88491dea3a646938cc8a8cb333c5f292b328ca372c2308a5d26f23f6aa32cc3b245e1e547344cc993a63322a34d469287a3a9c73553ef9de64fbca0b543d9f4e33b46f68c1d23823a8c85185cf268151a69c88ced183a51a4a1e946928ca4b949e5934128ce30746768ded28ba3a8c7538e6aa8cf3a247ca545da75a3e9c60d8c1710ea136c9e48fbf1826230c6c88eaf1dca37fc64290aca8cb51a49e59341176a2d7c9968e5d19da37b460e829f28ca51a49e59341053e2ed45af9391265a397463f8c8128ba399467d93890faa519c8db8fed1e7e36ac5ab88b31e0a1ac484581bb102e3bcc6fb8fd3265a397467d9389275a3e9c676855708ce3efc70f945f18962dfc99a93a104b13f4e7578c12a8bb51a49e59341053e2d7c7d3932d1cba33b46f68c1d24fa3a8ca2e8c4b1ad621d426d87d515de019460985751da244548cd8d911d2639a47df80090f2a33ec71c8df71fa6517c772922f266a372463b8a391c3a3744808546999da30747539469276e2ed45af8eef1d263b443ea8ea719da37b460e946b1d4e3e9c6768ded183a51b45da8b5f1dde3984689843d1d263b443ea946f1b2239a477993eb28e23b8c3288235214e3ba409c88b31fd951c67448f94a8df3a9c7d38ced1bda3074a3792ff09b639ac751546f9d123e52a36d33910ea39ac751546b999e06f47148e6b1d4551a68868e6b2381519e5af829f1c5141de4598feca76f3a9c60e9341214639ac8e0543da6ce44348e091b727923992a32d465176a2d7c7d3932d1cba2dc45bd88751c521f543ae87c915de3b44897915b222a446c7528ac317ca50f47269077276d51967518e65285e33ec752938917ca2b0c3ea89471c9a518e2be8feca8c328e42ea9010a45b2f9c916545f990631f408782451cd951766768ded183a470475190a326822d7c5da8e28a8b728e4a2ccbe9094211aaa2bc34121a55156299908ea8a71bfc6f08df120f951461b7944aa89f15d47b38e2f1bbe15fc6598ed2a89b207c871544b9b22378478b8f10a8934684830544781920bd43e088550c9a402a79bc36f11863cdc2548dfb016641ea9d7cc4b17024eba708ceaf06de3842a22c487141e36148ad9008a8871c646ab8b0722413fce53c8ff2a88345ac9da8fa8a87f320463e8461196222f29cfcd8b273d4ec65b190e0a4134134904908ea6cb36cc6a48d0ea797307485193cb26ca47045bb93b11cc950c605190249c17382c73a543d8f92456c57290089e973d2c81b4d858afe0fcc7814f058e5210f478250778f823ab29fec57f086e402269ec6eb141a409a5bfcc4b16fd4e365f19378a2d731fc6498c7d191e3a5c8c49075206d3b2626a922a9eeb369c91a535d8eea379a9efd3df1d5d4d0e61d886f282e0aec9a153b78506197c5fc82ef24053f4e6258f5b1b960bdc0878ddf266a2fa47e9539d93a6402a9b2d39121464d949e54f4b9d2e00229a4cbc1178e0a0a9ddcd371a6a43827d3cfa716ee4eec7ca934927623a22999cd5f22414de676893791bcd4cde69b813302863e245fe8f02a6934d2493e8ea71cd53e9e9a48ced183a3e9c9654fa3990a321c8474f5b8e5210f473d91b11f623d6a9a8c8b30f823f927d3cea71cd54cbe7cc80b09db32d945d991fd23f634ec69c81331f32435478190ef97d243baa0ec7c915de455ca0e911e9d173a2c7cdcf9b1c394e8e8ab90d6a83b34e48fe543782ae31fc640867d2112205c4ff8e0121fa39cc2228cdf20a6423c21791dca55b1aa45b28d3b1a724ab486b53879a9a47da929cc5124a54bc641f8d25223d494e92993aea70731fc63e9382a85f37949ed4b7f96fe4eba904c4eb241133ce17a87c101923f92758c57504362444758538f98963d6c6408c7d1f893d6e394843d1cf633fc8d88f5b24fe4e3a9f2c575177647f47e7821b1d614e0e461903c9db723448cb9022a7f3354c3ea8abb1fee282c45193f8a6df4f2475152e58e5210f473d8cff1d3249fc97253499d4e2e149dd93490ca208d48538f7f1cd64dba9a4cf951dc63a22a1ac30725a94fb65f4928c9a333c3c1ce85dd24ed4d1e6b583451c053fbe4378c3b1c054e7e14a8f64a7673bbc7498ed1128e3c3c9d98be31e523b746f153b3976e3bbc7498ed1128e4aba705d3f51bcd))))) (q (q (q (ReplayFast.packedGroup 6 0x40929a6cd1d1766298c6a68b611a562efc201938f264a0d5c29888d11a36446c88f934d254e465c8ff832b045640945fd8a1312fa4fac3fe854320654fae36e9124a46f2d846958b73177e446c88f91ff17f648dc89253ef95fa4fbaa37cdf3207940be6a483c3205d4b866358c6725c151b66358c67181e0a546c5939f166245b47e4946b99aa342c06292169c8710bc72153b7a04a42145258b6aa743264c82c894f20bd3f4e6a4859f21093c161e4901296af30ec6b78a5d245d51764b4859f26494c8e6a68f4526463d32992cd4d264a47daa33d32325a933267658f60a833506483c4fe5987233dca0ccf591b2200247b253b99bbe008c79d4d059a0a0022963ccaf0d9a3f8a8e6cc2b207550e6765943924d64a5c8865439a872442a8cccbd117fa0d043b4920723324732609c46715761f545ae8b75176a304c9635343984241425aacb5d176a41a480088a3120e4a9e6918d2b177e446c88f934d1f124b965fe91fea08b2dc47659044a47f36449478d6b247e3ce299acc3b08c232c4a2fcc79243948fe61d8c6b18ca31a46488c7b00121e54598918b245e44146588c7514ba48fa5bfcdb91d9d2d360a4829916994ebe39f8fbea793349c9a6538d9b220a5439f8f65274f3c5c67052319a5e48c2701cc3b10de380a930c1490532450a94ad2951eb54a3e7118f5aa80f37b4a1cd295237d41167118f1a9ec3386c688537d9a4e33fe1e490c8a5671fec1a0901ca1432bcc85053f39d6e417a9a6c3c9223950be6558e1ca72722cc9c94eff87163bfa969c1cb1da5304e5ae8b73176a1f5460992d320d14e3e6a392449827348c6958b5d177e2ed43ea90d3219241a48008bf907921e644518907072247fc87091d107c53efe1ca8d0a9dff31ac6338efe9c0b381484c4fc59da20b7c77a8d5b1ce94fbe1989142a5233a4c7878e752522072c6f154238dfe30e483e8dfb0a66506ca11904c9eb733ac85291bf1c3e49aa9c8d1f727971eb48fc52b9a57238929eac7f71f2e345c83c4f91a5723e42a1ece2324b14cb60248d871ada333491354699f4e51a4996943d27aa39949e5932d27aa312c689843d1cf650f473294691f4e4e446408c7d1dc6194411a91b118763d6c6258d13087a39ec7718651046a46c461d8fa7190231f44b4811525fe4ce49f782bb1f893d6e8db90a32682278c32d933925fe4fbc15d8fc4a7974f2c7ad93ad268230ec4f1865b1f7e304c9f782bb271d4cb69968fa7272233b460d8c171dde3984a178eef1cc2344c21e8e7b1d263c3ca348fa7272233b46f68c1d269a3bbc7308d13087a39ec7498f0f28d23e9c9c88b19183a2e6c9f992b327e630eca348fa7190231f467f939116323074851910f2382504c7324cffa682136c67f93ef05763f1267fceef10de30ec7308d13087a39ec67f8ced183a4bfc79e8e65046a47048868d6b243245ec9be52b3a67221d417d93412146443c8e08d6b1cca3b8c97f8651046a429c959946918763d82959cccf256641147778e931e1e4acc5db8c3b1da2290c7308d13087a15c4a1c94072766407c5f18e751b963ca482e928ea08b3a648228eaf24c2002473a917b274d4d368db8ea32146443473293411ad6504c7718bb5267219441c48557046a4bfc8d88c3b269a3bbc7308d13087a39ec7328ee30ca208d48d88c3b1f4e504c99c85571ec24bfa9a6cccf2566501c7578be30f2a4d346f3542fa4fa4d9c8568e651bfe50bc7d3939116322dc48dd934109b64e32a17d1b72146387c9a0846727194cb69968ced1bda3074753942f27923a247ca542f9cd63a8a996d27d1d4e39aa9c9c31f1fd94fde6b58c3b10de4f7a9c6ceaf25fd4d36230922ea08b36446b58c3b1dde3984689843d1d264ecc73a871d1d5e41143ca8ef31fb648bc9a68dcb08c24e3479453f39dde3984689843d1cf651a47ca91b1046a19447718e88a8d351a4a1e8ea71cd54f567d3939119da4f547d3939116322dc42e793f2a7ab46dc8518e1f28cb1b949a05469a8d233b46f68c1d28ca4f2c9a093d528ca4f2c9a094691f4e4e446768ded183a4fdc9c9946928ca4f2c9a093f716be4cb472e942f27964d047d384db182633b460e93c9187621bc73291c1221a36446b5922f0f2a39a2a17d27d1cca50bc67d8ea527122ef40de87d51c514e4e8db8ea3221a39949c9932d1cba33ec9c480f50faa50bc75281bd177a2d7c62593af16fe30ec4378d6b24363b1ca2f933526224b9451c8ac31fda4a9c7fe8b5504b14e4e70f84671826364460d8c171cd21e5477985331f4644029ead3d516be3e9c6768c1d09b621d46098fbf1d264e4c7688f7f0faa429c11a86511dc639948e0927d221a35ac6c89343199e2ef40de8e28a7ab3a8c7538e6aa87f002c953534398763e9c26d8c131cd200243ca8e39245e11847a48e44a62321bc61d8e02a7ef3e9c9c88ced1836305c9fb8fa7272233b460d8c1716e2136c9888c131cca4f249b38eaf0f2a3bcc2998fa322014fde8db910d27ee387c2338c131d5e1e5477985331f464402a32d4691f4e4e446768ded183a3bbc7498f0f1da2251ca32934328ca3bbc73094691f4e4e446768ded183a306c60b943f199e2f940de93d528ca3bbca34943f199e06f45de8b5f1d263b443ea8e28a7ab46dc751910d1cca4f547778e65177a3a4c7878c3b10de35ac9178795280e) (q (ReplayFast.packedGroup 6 0x2dc4aae95611cf639fc7b08fb51f22173c9f58065232e2d6c5778e7b1cfe194477187d51df615d45b895670cc6312c78a8fb52902347c7e9911d1b72198c73d8e7f0ca2332478095171a223b2c7198e35214e3a646c583951efe4f243cc8fdb1caa35bc52e8da91d2a33eca3d8dc920b2140c7798f2aa8f73d347bd8d5112723cec8da89e928f641646fb848eaacf3a247ad4f619e7a3d82aaecaf329023d6c73f86511dc63a22ab0ce7b2ac239fc328955caab347fcab2d20723560f8aaaecf1b1dc63a22ab1d1c70b5555867da8e7b16e2558473d8e7f2ac63ed47c88e7b1cfe19447718b711992557485395651efe2d6c68f93eb15de44746dc87d51df6198c0329197222215d42e78b711b7a3ed47808c4b29023c545e492071caa3a5467d95591e9a3dec6a889391e7646d43bc8da111561d3496380e7206d55967448f5aaac73cf47b0556195e652047ad8e7f0ca23b8c744555fa392035aaaececb1ec1556e6b98caf2315498e5ba8b7b24c64942a43ce1b1cfe3cf2aaad4872aa9556661d8dc9024233d443793faaaaf3cf470d55559d463b8c73255539ada4412a2acdfb28a9554611d9214aa9f267c847554d96ca348c9954c5f98be3afaaa5c51320a555261fd8e1c9b03360467052c99b1a4b229bdcbe926f54b4e2ba93b91e7632cc96955479e76356c6ef93b9094243baaa2cd5f21dd40be6988d1f205e54a2aa1d1ef10fe42529c7cbb3271e39229d3d3a7211d550628990b0aa7f44741c29010aa7b08944e99014aa7730e483e5539987233daa9bcd4d15762ecc7a291b71c3e298c9c08fcf26ad54d654c831721e154ce6ad9018aa631bfc0db907d040e37fc680552da4d654b46f6552fa26a0902980cd47260154b68dc8b711eb53e2e5af8f8aaa5738e484c552996f22dec3e54ff38db23fcaa93cd6f1b4642daa60cbb916c6348c23394c0aa4b135484755239c2a423a5cfcbb909b62e7aa60d4c1219154866cb8c6b18ca369c04c9155244d41fe61c907eaa3f0b2c7ef8917104e441a922cd47248939464cf89350532159c8f68e51210d547627a82cb20f61e7459a820727de39cc93c8ca7122e425aa8dc2cb23da3c7484c55199a2a42c2a8bce1b1a21540ea81910a9f974e7c6c58fca9c7f1c7471f55159a2a52e294dc4a12535544e61b87f72651396e75f8e5b209554466c38ce0a84b3bcca129234a74f414c01c91dc9dfb06dc77e8d91274d543e6d291c6aa1b2804a85c55720015426898875ca7474e8c8fb4d839af6360c92e5507a9a6345ca6b5505813e2a7486d4fd59b5a230c7ea55039c4646faa80cd1f219153fe8df8f5b0dca442aa7ecbe917f211aaa7dc26d201553e65d9938ea9ef175477a54f582920a64844537796ae06c40ca93771afe3c42a5dd36b1a9e47f47e794baa9e7260c8fb54f19c66395a7f8cbe5176e3fc29ffcbb502724ffaa77d2b91f6553b66bd9102a1771c7477b8ebf217630ac348903aa9d74a0c74d904aa94f322c64394a6a9d336748e354e797d24572a72d2b919b9538e872871921dd454656388ab22a1532668f8b63299153866c3922ea9bf2f943419008a9bb455c86754db8b3e408aa6cc8951ead535e44a907a9a0b2254682939ea9ab052484454d3832a230c75f4e1994023fda9bbcc3b1ad629749bb8e18a9a32d8c0058d27223941de5da813920ed533e461948ca99b136c9f354cb976a260c26d91f6a993168c68d54c7a0b2417c3368eb6a98b3b2ca0354c18faa2d94a6054c38faa348c5b286e5176a4324a60d0d312664002a5fcb5f053e38a2a5ecbe921c152e66c694b8973f41a45cf91f6984f309c67054bb80464d5aa5cc73f19c152de59a8df70f3a44f472fd05f1cbe4162a5acf0b128e4f742b894b4a8c72ed48038e2f175a518aa5acae51c5d52ce30a8e1c9eab19f47aa54b189aa503a7f7cd6b1fdd52be13f82fb25c552b626d846725c552ae6dc90c8a95321d43fd9122a94f1ac45a354a5995612ac7ef54a3853233e472b8c8b190e38cca51939f184a00247ec9088a7272ed49c954a399f2395c7198e35273e4e345988d751f924ebaa50c87528d71fec9715399a732184a89ad1351e2651aa960c115013e4b02a4fcc6518d236646589102a93b39cc8594f079b2e31946348cb1266a462c6c39224a5c331ac6338c691cc63c4c9708cd518be3c1aa4dc8811edd52666a89497a04a292c84254959b2238cc71a939f27972cc468a8fc920a235d49d7524588064f2c92254939ada3f6aa48c3f92191523e6e48f7f087a0e6c2ea91b51fb62b1c6b6904ea91b30ec4379488a917152c6f08f171d7d52266b58e792435521e73f8650a5734ae45a58e24a90b32bc04287aea90730e4a39879d20f951fea409305189e3134a3f54819892311ca3fd2b919b951f6366903ca8f73f4c7bd8e331b5e0c8483254719a3636e47674cc98e5210f473d8e7f0ca233248538f7f28e2335c92c8ee31d1151e65d9940d8faa2aeca065477920e40048109475a2c202c2928d2511bd94d4605a9350a8e708cc30691469ce337246fb90fb214e3dfc21e91b51d6e24347ed85cb1ce151c667c8ee31d1140ce8cb92d4a7d72ed45ad814f0b9e41a29f3cbb516b64f9a91bcd991962462a9a6ca6726992dae5a08a631a9a34745b892d5210a292c4408a6716d648dc3ee52a78faa0994864900107f2) (ReplayFast.packedGroup 6 0x398466494091792198c72a8caf18723b546458c8518aa314c30982bb1bf6307c8a74e3d9cfe19447718e3c97b7195c77b53599f06398467d8663196e32d46438c8527ba4d62ac5c331207550265e49408ab073e0c65a8cb719f64f745db9573128e39fc7dc8e9f0d064dec9fe9356a8133e0c7308cc926e23a945db8cfb2ae6251c3318cb7196a2b94a048cf92b063e0cac593711d4a2b0c72c8fc0ab0719447718e88a81333d49ee94df1f7219447718e8919f139667308ed5190e321462a8c53209618dc7ac8d610cae535a9cdccb7196a4e6aac5cf831cc233249b88ea515ca2edcac58cfb2ae6251c3318e59196e32d4a048f832b16332473086631caa36849b88ea515ca2f345db9573128e3b5465b8c87190a315462995831f064dc47528cf917ca3ee43288ee31d11560e7fd89c519ea424431b825d1eb23a5c6b091751cfa55fcac486570ef23d4481d902b1156560aa04ce2f27ba33d4a048e4d17ca2f8c7dc8ddf1e7a24446f15409990e3214ab58e159c2a4152ac1cd8f1dd5562e7c193711d4a33ec67c8cb7196a4dacac58f83196e32d47308cc919f64dac9b88ea51daa315462995831f0630e465b8cb51cc2332467d936b26e23a94abc957307a2251c76a86631f62429c67c8e57191632146258af328122bcc61c95731f62322c64292b11b720f746fe8ec0a813395439e8caf28120aec6fd8c1ea81322f430986cd17ca5024ab9894719f23b7440c8fc10ca23b8c74454099bc6377c3ba94091aae50a48738e9f041e39fc74c8e2f200e19449e08bdb0eaa2eec99e90351d72521c6778d431a96528aac1d0ff19ba45dc3e692b901ae55d47328ee30ca239fc73d843d1f0630e47308cfb0cc62e246458c8525e632bc30995912b0633d2ac5d58b17ca3ee43288ee31d11564e34484371ff55646ab98947196e32d434193f51dba4d5a9acd09119e9562e39e9573128e32dc65a8ae5176e50f47fd958d9bbe52ee3448de29bfb195c44a8dfd1d9d307e83e8c1f19ed560e6438c85209538f67448cf8ab0b4f0495e522d9f0630e4ab98c8b190a356495888ad1d4a48b46558612aaf32f247c195791cc2332467d93712ae62aec76a86631cb232dc65a8c51189639546d4958519ea38f4ac18ea5194e52ec6648e610cc6395471e958ca97752ec9b585832b16563ca5786511e7a3b8c9ac95871cca4af46ca92f6a95f39fc7e084fb19a552ee7c18cfb2ae60f4465b8cb51bb252ec7e08fb908221bac9fa8ddf1bc60cf45068f5ea977398476a8e5918a2312c3288f3d29763b8c73294aeab133a9c7308ed518a2312c73595892579563e97680b304823804a5355839f62560c34185711f8d55f63fb907a9c7b32246428085195e3b5cabd52efa5de377aac5cf831cc233249b88cfb2af2198cac28cf52b063a9472a8da92ae612e476a8e59196e32d46448c8518aa314c6288c4b2b164d64ac68f3d25fe3f047dc8e652aea2d247128fb32782168c5b192bd29fa35b46ef90571bc60514506919526c24daaac5d5792b16562471e558b9f063984664937119f655e4331958519ea560c7528e551b523b5467c8c89190a3154629958b2b0a35b46648e610cc633d475395731576398476a8cf918a2312c7448e6b25fe4af4a5793d6ab17415c4c981451ac24654579958b2afa4d84ac78ea71cc23b546288c4b297639aca57558fa5fe3a22ac6d5791c7a5626753957319f231546298e6b1d1255d47718b491c4a1944ac48fb29c7b3a9c6288c4b199239843318e551b5238f476a8e6b257949a68f7887f212538f66448c851b2235b47348e3d20ad4d862c18d95205555f693295731576398476a8c5118964af473292ff2afa4d849ad9268aafb49946288c4b04fe55f2ac5d57315763964ac38f3d2b133f049e08fb8ab0f06649eb557d85f649a2ac1ccb7196a4f74ac15585990e3214ac28cc91cc2198c72a957d1b7236a476a8c5518a63d646b08af3112a55cc6448c87190a412c83e87cd16ce37dc8648d2920ad561631b904aab072edc5729573128e3ec4717900915862f947e3558197c6377aa5dd573157632dc65a94baaaff1fdca6b557d9912321c6428e6d1bee1f3482554bb976652eaabdcc8b190a30e445e5579999239843318c89190e3214abc8bc91caa29347368df70f9a3c32abccea72ae6315462995790cae3324730866319ea55c45268bc91ca955e666e92b91cd655d2abbd1cb132555d66f68e611daa3144625936caae73e0c65b8cb51e1633ea958cbe11ab24ac2ab8cf8307a2251c6de8e611daa3ec48538cb7196a32246428e6d1bf2264c0a4833111563a5c8c68f6b1d3a37443bc937119f64dac752897b2ade3ba4742877101b23d7aab7c7012adb1d547174ff193123fc26fccc89190a37e4736556b9b2639a2ab4cca921312d2e684865124d6351c6a68e33221a395c85251d79bce51eaa1ecbb70eea4aba93fcda10f724c847dec7a720553c068b78ec71d6e39b27c8cfb51f213a566f694871cae46fa72ecf151d26198a822d0451d964a527c1cf831cba332474a8f009e5f2c64932c8971cca49947538f2e9f073e0c7bf90a71f7a49fca1e4b4996922d145798b4b23ad51ee7498ed5983a3b546644e35995e30ec70487aeaabb39ecaae8e7f0ca23c6c7718e88aacf2d3c71394ee9ec32ff48e75561a2661d72aaecfb51cf6))) (q (ReplayFast.packedGroup 6 0x37f67c193711d4a3ee45f28bb72ae6251c5728ffaa6e73e0c7308cc926e24ee475294091b9233ecab989470cc632dc65a8c391792395465793731bfa4dacab78f831cc23b8c328957b1f8233243318bc91caa32bc61c937127723a9473f8ed51916321c6428c5518a6206444d861319a60aec38a80b31bf6453c7008f57184a4222ab7d56f1f06398467d8663196e32d462993dd273633d497f8c7b28aa38b4ab5556f95ca38ba6fed57307a232dc65a92b11bbe378cac6c6892b230cf47af52b1928e2f8ca1e557b9f064dcc6648e610cc62f2472a8caf26e24ee47528ee30ca239fc73d94091b9233ecab983d11daa32dc65a8c5518a61b34abd82bb01ae453c958936b2b2233d42ad958d1d094ac62918da123914dce7c18cc91cc2198c5e48e55195e4dc49dc8ea51dc6194467d8cb7196a374439e8ac326d63f046d086cd26e5563606c8f5f0eea5632ac8cf8318724dc49dc8ea51dc61944ab98c8b190a2bccac892b10f320f746fe8fc0ab233e0c65a8cb71cc2332467d93dd1cfe55cc4a386631916321c6428e552b221cf465786132ade52d438a8cd31f823804a7a53b99f063b8c32894091cc2332467d8ed50cc632dc65a8c5518a64ee48bb80d7294e32acabd93cd19ea391c3dc922d26d5391e6648e610cc6529c61c8c531daa31549dc917701ae32acabd8e4706c643fc30a8b35281256645e58d9b035233daaccce55193a38729e6cf8318a6398476a8c55277245dc06b94a7195655ec6dc8c391916321430990ff0c2a3b8c3288e7f2812372467d957307a20b7c65b8cb5279a32ac77186511cfe39ec21e95951c394f369b594a3245a3a7c6ad93cd1a7237aa916cdb92812398466493710cc602140c18e55245a3f02a53cf8324ca314c62a93b919ba4ae47308ed521fe205c77186511cfe39eca048dc9199233ecab98a430cc632dc65a8c5118963ee4a538cd32b3239846298c5527723b5487f87cd190e3214847559999ea56642f894bd26d6187438e874d1d3e4d9c742851b2582257c81055999f0649947308ee30ca23f0473f8c5518a63b549dc90ff102e529c6698fb919ba4ae430a87951c8e39ec21e940919f655cc65b8cb518a2312c2409599090239ec6e49573148632dc65a94a327ea377c6f1886d238a3cbc93284811b9255cc521885518a2312c0b5886d203e34f454e92c129f547168e2901eab334dacaca959902ca4d9ca9b92ff1b26550aa5ed2650be23724ab98a43196e32d46288c4b29464fd46ef8de310da409c80f92c10a364d9c4d68e9ea38b146c74f54a78166529aa7dce1f237a46dc0d380c929f63a12accccc91cf610f4aca83631cc2198c74f8d9d2b3239546538da123894ee67718651191632149dc8ee30ca239fc73d843d171252f47d192f2a97b3e0c6648e610cc652f467a8ee30ca239fc73d843d19f62e2465b8cb51f4233247308663297a33d477186511cfe39ec21e8b892b1e329c979558f9992398473f8e7b087a565444a8af32812198cac78e1d19a60cfc4d385f11bf6562472a8da1239236e4abc865720f555e66e4957301ea3f04326900e9f434dac9798f83196e33ec65a957327ea377c6f18e7f05be2bccacb8e9f294650246e483d1194e36a419e8f5f1ba210447e08a4d0cae47247d053b99f7230e46558613057637ec60f4fa39992398477186511cfe39ec21e8663297a33d47d1959519562bccab98da126e60214a1f8e9ea6e7557cabd4fa39f0632ac5798e7b087a50246e48cfb2ae60f4416f8cb7196a4dacacb94a327ea3a7c6ef8de31f4636a4042957b067a035c7af8dd123913e8e5c492f2ab132d8cab984b917ce0f74235851b1d3e18740b29588ab2b2e24aca54bd9f062bcc77186511cfe502467d9573297a30e460f8f590c6e3e8aa5ecfb9297a1ee4a1f8e9ea97b2bcc5b18d2b190e3214a5e92ff28aa423c63b86370a6638e47799372a97b32dc65a936b1a9e52f40e58de3277152f65d98d532ae62aec65b8cb51d1e47e46f18143297a377aacac58325e551566438c8528aa307aa04ce611daa322c6428c5518a65024aca95791dc619447dc8c391956184c15d8dfb183e453aabcce8919f1566675381ed17ce55cc25c8c5518a6146c2358b631f664ae47359574a9d343dca744e598cae225481d8df31ead5656aca8e611992198c5e48e551cb250246538e611daa321c6428c5518a6424431b8f5922f638e46b0957f1c3a3274abd9588ab2b3324730866317923954a048ca71daa315462995950b0656646648e610cc62f2472a95952af23ec499e8e9e9f6350247d88e3d1cc239fc3288ee31cca2bcc6d094090b06329cab98ed518a2312c9e092bd1b2a4bda71ece990cae38f2accd0ff0c2a3872acacf831cc255e4ab982df1992198c67a8cb7196a33ec9b5959515e6565c74f8e7f0ca23b8c7448cf8ab2f349c00593ccab2b3a9c62a8c5319ba4ae47359574a94755cc65b8cb5141a4fd49ab5359a7823a6299ecaf3287e55ca9e6cd5b12ea4f3271ecca70b06387419f8dfb29ad50267c195791cc233249b886631d4a502461c8bc91caa38f474f933d26b24cf4abc8e3d1d3e55cca1f8af2a6b33e0c6578e61199233ecab989471daa32dc65a8c8b190a315462990ff19ba45dc3e692b901ae4d64aba88bd26f639943668ddf1dc6378c32883831f822b0c40c8e2ea67b) (q (ReplayFast.packedGroup 6 0x55d636691c6a64336a49904c558c9a104480a541181925042acacb5b072240029b8ccab1c3939867538f831cc24dc4aca8ea518aa39acaba8b4918a638947d994091f222d6c67c8e891dc61944ab987d51daa31446258ed71d4e33e47448ee30ca239fc73d843d18aa39acaba8b4918a638947d994091f222d6cab98b8925e632dc6dc8a4d2192349c74f4cb79d4e3e0c65b8cb5199233ecab7936b19f23a2477186511cfe39ec21e8b89294239aca0495751f224bcc3bc8c551692314c7128fb316b6561466e9573191232147b5834b01ce37dc9638e6d173e3ee276bcfc11dae38ac8648ea31a4633aa5cfd43f1d3d56567538f83196e32d467d956f26d633e47448ee30ca239fc73d843d1cd655d4a048f9129422e24aca8b9f17724bfc6c992b925e52e7e753956f1cd655d47308cf91d123b8c3288e7f28123e44a508cc90cc62e7c7538f83199232dc65a8e6119f655bc9b58cf91d123b8c3288e7f1cf610f4aca8c551cd655d45a48c531c4a3ecca048f9116b63374a5095730faa3b546288c4b2b0a37bc7769573102e0a746fb8eb326e652ac7b54eed9dda322c643814905324222776ccd30272285c7dc90691dda562c95e4b9f9f823b5c6f78b9f120e33d26f7cf83196e32d47308cfb26d639ec21e959518aa55d45a48c531c4a3ecc5ad95730faa3b546288c4b2b0a4004a5692ff1b2640ac6f78e68a84f2f8ca13556f9d4e332473086631792395467c8e891dc61944ab78fc125de33d47728c551cd655d45a48c531c4a3ecca048f9116b6337473f94a12ae6099476a8c51189643246dc957118aa55d45a48c531c4a3ecc5ad95730faa398476a8c51189637f46758bb5277155c674f9571032a4af4a18cd5113c650c2772cea718aa39acaba8b4918a638947d98cdd1cc233e47448ee30ca239fca5095731daa31446258d1f1a4e4af474f8195149a55c2977cea71cc233e47448ee30ca255bc7e08cc90cc62f2472a8e7f1cd652849778ee518aa55d45a48c531c4a3ecc66e8e611daa321c6428c511896347c69392bd1d3e06545268df91856396a772cea718aa39acaba8b4918a638947d994091f222d6cab990c91b723a9c62a8e6b2aea2d246298e251f6633e47448ee30ca239fca5095731916322464286370f9a45ec6fb8e6d1d3e50fc7678fb8a5df321c642904aaadf3a9c7c18e611992315473595751692314c7128fb328123e445ad8cf91d12528467d95730cc63b5c8648d392ade2e7c67a556f882255bc37592ee9daf3a9c62a8e6b2aea2d246298e251f6633e47448ee30ca239fca508c8b191232146dc85a307923ee474f8ed71d9d2e7e62a95751692314c7128fb316b655cc55d87d51cc23b546428c511896540486492bd1a72348c6758ea3173e4bfc6c88ee4a67f0a548f75373991232146948d2720ae3a7aac2d5731cc2198c6d18da11d3e395469382032191558eab1902aa573368465392f6ab1732ac6ca8e611daa31546298e1d25ee0cfc30a89a71b42453c8838eb3032a562aa50cf831d4e528469c8cb7196a33ec95c936b19f23a247358ee30ca23154aba8b4918a638947d994091f222d6c7308e7f199255cc76a866318a2312c8649585257a4dcc62a95751692314c7128fb3199255cc7308663267e0f24a358fc10a3a33d29b9ce9f0c3a1ee47e08cf5278251aa9dccf5d1d45561662a95751692314c7128fb31cc239fc66495730cc60d140b28cf51d3e50fca3554a19d4e39ac7c18c552aea2d246298e251f6632dc65a8e6119f64ae49b595731daa33e46288c4b1d123b8c3288e7f294250fc74f861d02ca56147e052b99d4e315462992b91d4e5024664957305be398476a866318a2312c9dc8ee30ca239fc9b98d391aa239ac95e95751f222d6c9be8cf528d6565c74f89ad26563f029b9cf831d4e39846e493b91dc6194473f8e7b2812332467d957304ca3b543318c51189639acaba8f9129424dccac18cf51a7e356ca518e9f25de10447e089ad0cda4af474289e3292d560e7c18e611b92332467d957307a2198c9b98cf5294637aa95ccfb3257239acaba556f996e32d45068b0726ad5286a0495751f223724664957304ca398476a866318a2312ca358cf526fa4af468f8eed20494df65ad8e7f2ae6230c1228fc126fa3a7a776d5730faa398476a8c5118961b949f592e2a8d739847dc8c55168a314caba8e2519ba50247c88e7f26e23b546288c4b28d63f0477694a1176a2d6cab987d520013bb67c1876914fe3a9466982991b8232ac7764dfd8ff6515aa35cbb516b655cc3ea8e611daa314462589071eba51ac80053739cfe55cc9b995731cc23b546288c4b278250fc95e82451d3d4dce7e0842f267e3a7a977d57307a232dc65a92eea7733a2467c540999f2502474452ef9bd63d7c6ab92eeaaa736a4aa954099f0650247308cc919f64dc43318cb7196a3b8c32893b91d4a4dcc7dc8be51bfa2b0c7e0956f26d6147430e95829bfb3e0c7308cc926e24ee47528ee30ca24dcc7dc8be5176e39fc67d9573128e198c65b8cb51916321c6428dfd27ba33d47618f8319923984331937127723a9465a8cb719f64f7467a93731dc619447dc8e7f1daa321c6428c5518a620644c4908f1f82334c31b80b31eb2358432b907a9d8739346e987c119a602cc8478ec3168d560eac18cf4aadf3e0c9b8873d1d49) (ReplayFast.packedGroup 6 0x51848078b7b1ba2151c8da805b1ea240ac4c58e04a757344c21e8e7b1d32429c7778efb19da37b460e91b118724eaca029453199e4f1c77494471d453d8e689843d1cf64e241b78f951d12494c7778ee30ca208d474c8e931cd63d8c92993391a2610f473d938906de3e547448ee30ca208d474c8d95068a45ac7778e931ba254f45618ccea2d7344c21e8f951d12494c7778ee30ca208d485393891cd64ce48b58fdb068a3dfc73d836f1d323bec07a8fa719da37b460e92891eda28e4a1f8b7b080e23947fa90131d4607148da83690c1a34348294f639cea104499c8eef1dc6194411a8e931e1e3bec4a38fa719da37b460e8f6308223bbc7718651046a429c7bf8efb07a203d4689843d1cf63724122837d1fb646d46ad818701b2404c80c8a391a9e504c8d892ff197649f27b1cf63199e3db4a0d841126723bbc7498efb1f4e33b460e93f71fde49f49658e0f171e3a346f3541ba836344c21e8e7b236233b460e92c52a9a4b2c61b93bca8372dec20388e51fea3a8ca0d8de30c4a0cf48714e059b3e4522a30c48128c138967d38ced183a38929d9d0a71dde344c21e8e7b23624ecc9d58cce9d1b355c5f4802321cd34367468d0c9edb3b8c328823528263db28b5c3451b2a35b47d285031bee39bc3e6905120a64134630810f24f94a26929933927120d14689843d1cf60dbc7ca8e891dde3b8c32882351d323bec4a38e6b199e3d8e5db8d13087a39ec7b19288aa7b3c3c97b8de717d6378c9da82cb21294ed64d38e391cfa18dc9da8f50a5ef367c65492f69feb2e5c5ca8ff49c17405480888e50b462dea7b1d4231fde49f29fbcc3919da30747778efb01ea344c21e8c8118fa3b8c97f86511d5e08d40048795078a37fc8538f5922f637dc4e0907d27ee3bbc77d80f51d26344c21e848128c23f6c7b18fa51c154fde99c8e0d27ee452493e92cb0a2629ecaa690531dd22dec6e4953c96f72dec8b58258a8370b2ca0d851318ee38148294e5d9cc23972932d2652575508e73094229e2b398478a930725e54d9e93293669d0739843948e83263233d2729ce611ca53a967528f82a49b49347c1510f9e5e443a62bce6118ad42ae73090aaa28b39848a251b7a4ca46da735cea71cd532e67308cb8a17b398485e50c19cc2430285fce61217d45267309148a213398488450ad9cc242b28ddcf2f2375440673091009ef3398478a51bd9e5e46f267dccfb1f05335e7308cd69a273984689516b99da30745b98b7924a12dee6768c1d16ea2dec928532b96c64caa65dcc3928a53db67308d13087a39ec7b691b09c4b09fc17d9250a85b2f94a1653b39cc2344c21e94052766226c7745389a7123894608951b1cd200248be8d65197600248b58ea7128e09946ff89c1166239f48b68fc900123a5c6ea8f9519da307463f8c7d18223a24735925323823bbc8868e931dc63de47878651267208d428e90a7206e414c8268dd1281651042898cc7198208ec9d68d77242e4d929d6ce611efe3e9c28e90531a2610f46768ded183a5104289823b1b463a8c8da8fdb172a24346909062a8173984853800922f61e54689843d1cf6320463e8de32212383417b91b124fa2edc21b8be502ae39344c48ee8a2d7398475382651eb23754689843d19da37b47ca8c1d22d637247448e6b24a64704777910d1d263b8c7bc8e750ca24ce46a88235085e429ca058fdb1872348483e8f4d0dfe3a8a65dcefb1dde494a9c4cea71f2a33b460e8e891cd64704886936f25fd546e7538ced183a546c7ca8e891f063a9c6c58d931a8635fc7d38ced183a33ec9c48cbb1d263b8c9d68e750ca208d4853940b187239ac68791c127b63ca43ba8be31aae54cc7308be30eea355c8738dcb1afe35f4689843d1906320463e9219282e45ec2818ecf20be50a47ed53db9cc23e0c67d938907a2344c21e8fa71bca4f6c7878e751dc6378c344865117d62a6411a8de7214e502c61c8f3519624ce46fa80bf249e3f6aa8dd10d1cd64702a99d0e7171e387a65dceef24a5502e7308d13087a39eca0591b09ef33e9c6768c1d013e04549284e259d4e39849298eef1d26333c7ca8e8919da307473591c1221a4dbc97f8c7b1dc6194411a90a71df60f441328d13087a39ec7d38c1b1926304471280090f2a2cc46ff8f791eb238e48be9175138246c46b28cbb1cc237dc6768c1d26de4bfc7878d13087a3e9c6f68c8318fa35f46bf8d431b26362c73a8d0f2a66159c165951b212a31dc3a9953120b63a8c7ed8b951a423142a99ce611bee344c21e8c8318fa378c8848a99195238746e8875320b63f6c1839532997732ec7308eef1d263bec1328d13087a33b46f68c1d1e520b2c78f909518ee0fec3a9907d1cea1bfc6a893f524fa3a8c99c93bd1fb634841838f4c9977442465495691c3a25cc182887f07f61d4c83e8c71186e387c93e809f2672414c826860d18c232ec4b192111f9647546254e259dde333c9b792ff1cd247b46be81b70ace21fc712927d1c8a38e4ab44e259cc23e9c6768ded183a06dc2b3927d1d4642f461b9219022a0bdc99c4c4ba4624412628c30720c54dbe7d38ced183a298c4b492509ef339849298eef199e30e460d8c1700120f147bc8f59228a1bfc83e52539d4e33b46f68f95183a3a24735925326de49f2730cea71cc231446258e6b24f9314e5ad8d4d28f1)))) (q (q (ReplayFast.packedGroup 6 0x541a783cc3b08c23c1a7f7cdcf1fdd4666483893323313e766d68dd51f393e165db8dd51f09360e3fb8d82aa1b2ee45af950c9bfb2d746fe524597664912a82cb651a3a5412850cfaf21412e065c0926b28fd34be6979030a43f34bc90f524396da490a7fccb6d1ff148c66209230a49330d48ed4dbf986a36fa8eccbc523b146d666786629d273a4c3314fbba36a3eeaa38cb5b28e13f561b78fd4a81b2ecca064d678a66359a95cc58325714b861c592e0a66b366499a53f997724fe2996cd6b26594ef66e793bca65330dc994515988224562aa9cd732aa54d866d09360a05f224c81755139ad6544a9d7cd8d275d4f5627a93d4a8bb088ca2e4cf38e0233ca9fecbb727f94abe5db92ae9ebb2ed47ae4e9d9b7a3a726fecd251bf9563639e958cab2b2ef4aca4c538cb6314aa2bcd2528ad3f961b78fe4a0ef2d7c83b53ff96be4ffa77fcd8d1dfd4ab65f492aca7c30fcc9f0529397c64a4a952cd8f25494c065d99300aa8b1284aa2550196b65402948d2911da94bc65b292f0a8d351a492452bfaa5a4afaa34d46916914ade7da92b6a9033ed4a404cd79ee61c7466b8ca70596425430a89a7220e39f46084cd79ee6365438e8cd7212e4ae47994c118be63d4284bc24103e6425c63fccbf1ea1335e55385f3212e38ec7a84f5598d2319c33386ff1eaa31146d58e131daa3bec3ea8d090ca23b8c6f4926b1832303c7448cd7214a3d6c851924724ae2d748344e139a1219447718de91832303c5da8e89248e42948514cd79ee63b5477d87d51a0e10f473d8d090ca23b8c6f48c19181e4aac7448ecb1e7a42947ad90a71eca428c7748009248e38e45ae90771fda46c405a8f49199d3dfe1a2851320a53aa61a285130c6e414a7becb5d01be50de3fd90d298fb34243288ee324d6443474490a49dcf374480c4fa7a28245246cf9210a6db4db46f652cd9ad611849664ce79ef2339c3314f31a6823d6c7718e88a6832dc47718e891e3550f65f1943c99db3bac7d44cc99ee63322a10cb311cfa40aa7cacd4f03963a3a689c2fb04fe06648dbd1b7221951a68868b7316f246de8de8c45236d359e4b18d6720992da62508b68983b18341be905299030c4c80f4c93a82e489a986cc3926194ce60db8c390dfe5062777cd4f23f1494e1a29052a963442465894b09ee73dcc777925296f747a478b90509ee7494c7b98b7b267239ac6494f4b8a36407a5bdcb7b1d263c3c7a58efb128e1f546408c1d1ee651a4689843d1f2a3a247358ee323825084676865121464bfc11a93411b22429c5da8f311f4e32047b99469188a344c21e8eaf1de63b9ca1b8c7c9e63333c5f281bd1f0a39346f18dd30f82144c7988ee91efa002260dc1bd200d31f683b8ee896f72dec689843d1cf63e5474c82350ca23b8c7444f4b96f6344c21e8e7b1f2a3d2c7ca8c7d214e08d43288ee31d113d2e74c82350ca23b8c7444c7d9f2a31f47a58f7318363aa47bf8cd71ee6384c6c88dd1118631fa709d3391cd6324a60dcef11cd650827a5cee31d1131f67b98e6b19d931fe63f8c7d1e9639a27d3cc811ee651a46228fa71836384c6088b5f171a46ec9234b7b96f6494a676d469188a3e9c6768c1d23824b2c851946522192dee7778efb0faa32047b99469188a3e9c6768c1d1cd62deaa10d469188a3e9c6768c1d23824b2c851846726812dee8e092cb21462e349a0829f1e7e55345bd4c8199da30747b99469188a344c21e8e7b1f4e3e5463f8c811d1239ac92991c12596324c77790a31dc62e3499c8efb268219443ea86e508ce08d488692ff214e46c4a1081bb1dce3a649c994031dd13b9e2998d9111863b9caa54c93a8d231147d38ced183a470496590a30ff64d02aa5d54b217d3dce9298f731b6e344c21e8e7b1f2a33b460e8eef1df63a4c4a38f0f1926333c5dd92e71d1239ac7128ee323824dbc99c8651221a08d48538f3719da3dcc7778c93199e39ac9b78c1d238244346db8e2526724e2463f8c7d187250146e88f631fc24c444618c5ea80b3bbc7ca8f731926333c7448ee30ca208d48538e931e1e4b9c77d89471a2610f473d940519263dcc7778ccf17763a4c78792e71f2a3a247718651046a344c21e8e7b285a3d0c74c5405a80a2b947748f431c5e226c74c4f37a3623fc4a168ee91e6e3a62745ccab1d15324e7b98db7271233b460e8c93191e39ac71291c126de4ce48869433182e4d148c88e730f3a003c75993831f9a387484a8ca905964522a19cd95068a4d14a19800f1cf249f27b9d3891f2a3dcc74492ff182e37fc83a907b09ca47b260bcc1b182e081c67b907b186e1bfc85650759ce631ec60d8c17166a3d6473491ed1af606dc2b390ab197230dc65495690386440a7b9cf7327123e547448e6b25fe4d141038dff20ea546c7344f73999e3bbc92950759bfe3aba9a2ccf720f630dc9a24c5f89523c6493e8e6f18bd3d0e9c48c7f192631f46478c3919ee3d0c0078eb322e63f842919074a68b1bfc93e4f639a2610f473d8f9515863a6411a86511dc63a22712cf951d1239ac71292fea7134e241b78d13087a39ec7ca8c1d1d1239ac92991c11dde3bec7498ee301ea194411a90a71d323dfc7b193451dde3a4c7878efb01ea1bac7b984112766120470553459cea365471292ff1d5e1e5459883c51bee39f49a28fa51fb64eac2408a39287e) (q (ReplayFast.packedGroup 6 0x518421e8e7b23623b2ca8b53b79cc24edaa1ac54b29a52f3e6648b87179d4ede7b98cc9170e506c7689461087a39ec73f86511dc63a4ca3d8e891a2246fc7508e1b1bda3b2c8d88bcf1da233ec9db92d31d624a2475286151e6e55d479953b7a8362bcc6918b611b7a3b4467d8575276e37b45d9941b19f615d4a1a8cc9266e506c5798b611b7a2ecc6a98d2b1da23a4c67d8575200241a43b488a3141633d48fd835729ca2ebc6ef8be11caa46ac6d28f3b0ef22d02a1acf910cae30e4a9c8b351c1250d4a0d8af31a462d8467d857506ae14c4a728d1b223e377c6dc8dcb19621ebaa1ad1fd27ae353c8858f3b0e3a4f529dbcea5276e3b4479b8cd7286a3cca9dbcf3b1e662f2c8d54bcf88ce09fc97a8f9119ea152ca834cd79ee63cdc7689461087a39ec73f86511dc633eca3d910b28061c7466b92f71e152d0628e8f8ea66f506c5798b61266d39867b98b871da2518421e8e7b1cfe1944771947b1d1234448df8ea11c363b2c8d88cc91ba236f45c3941b15e63b447498cfb0aea3984664941b15e6348c5b08dd116823b447498d4d14c650d472a8bcf223a14c441087dd29f24eda730d10b032a152c7998bcb195e1b3471f8f3b25a61cf47528e6111fa46ac13f94d319e94cde3e49157266d46ae6a78d2316c22ecc8fe83570a6223448d58d1b223e468490387a5128637aaa1acdbd28362f2c36694352aea0d2c30a928927ae3dac4688dc9206550d6a0d8af319f615d479d92d327ae0d5c46891ab1a36465ca1a92069cc332ac71c8e1c9d1b3dcc7689461087a39ec73f865128f63cc2a27cc5f257d4fde65780851b52557ca42541b9ee63b44a30843d1cf651ec73f86511dc63d0a707ced119f615d4707941b1e763cdc752843717c24fda707ccc91da23a4c67d85751caa18947079461087a39ec7688cfb1e6e1de4a278ea49c1f3cec5069590a7ef15fc7fd541b814628346ac9060ab23028cac8544f9d3215c4a274d0d9ae6343265dccab1e3955d66578da12ae9504e6558e391c393c76165930b1e3a424a686c7951c5a30f46209104a25744ac6a5924d006a126481a8d331aae3eb47814ff597c235647fd9035234202827b6d17b0f5d4c767b9931d0f2a3782a0ecf73040e39cc59a8ed119f651ec655951f1e663c2c6d292c6a29f3dcc8a751ff9da251ec8df92bf1bda52025aacd2308ce2d7467d911b27922d5488f933717f24d3c8ff533795de1d745d98d53249a47f48fd9337283942867b983571ee214c45ae8ed128f6518421e8e7b1cfe19447718e652382428c9318b5520d2181c85052899da233ec9698eb11d4a32ac79b8e1ca9cb0d5c8d48cfb1d622ecc5f18ae51ff5389e17d935a969f3dcc768947b169e389ca6294e4aa7b2b9471750b59956269c7688fdf0ede3ccc6b990b4a29f3124623914ea2d73dcc6278c4d229d3a4661d84611d2220d43d754479da251ec3fd88751d413bf62a58efca8a7228c8cc90e09c0b348c13f9362a8c33b449268e5ca75724048f64f439d1246fc6f68f4329023d6a95ac15720a551a68e0910d221651a4a7792b49f4b33bc88694809c173dcc9d98c4f189a35829d9cf731cd63a069828f311cba3a04328551b8c6e1f3483acf591cf1394e61b82f7209a18dc7ac8cf698c731dc9544e799ee64c7432b94d6a97732cc7998f0f297639d293ecf73196636646cf86910a461de47998f0f1bc615fc4889191253a49f46c98e791cd24e0c0048795166237fc4b1918d138230546328c1918d6414c880910518c63f546b8527d9ee63ccc6f2843d1cf6521c688529da53a33228c8c7791e66379421e8e7b23221de47998cb31e1e378c768894717ca37447c287790d22148c341927c9bcb37945e48e52a4fb33247b98d991792334473c9383197a1354ab58009231a49966b48c6918ca462a9b6cf9126da49949a24e7985ee4e0e82685331de655aa8c8cf73290e34429a2cc0f1832491c6f44c179d4a46d46f28f789ccf399c9b654338f1e06ec924908aaacf3dcc76594072acd3cce7998cc8991f2fd47858cfaaad33dcc65584d5244a38e48c68e1d194655a276fcd730f3a081c8a48d991b4a3b7a7a1ce89268246fc6278c4d1bda5392a16d251290233ac7518c5f989e3134a72534b99922faca3d929f1bce39d426a83451962367c9a552e395e64944a77948125c54c9e6648c91236a4c9a9d2d0351ebe35146e493a4a623442c74491bea6873dcc6b59309268649ea7b1d10b1d1246faa02d1bf1bda3e429c4d10b1d1246fa71dcca71c753cde6648ed11d26160c5e48e54a6df3dcc6d08ed1249a397421e8e7b1cfe1944a3d9465205a442c09d94f1a9e246fa712d1bf22154b9e69d8bf723f1552e57994ef29024afa71dc58326c238ec84954039b2a3ed68858e89237d2e36768947b16f22e32931cf731da2493472e843d1cf651ec9318fb4a9df313c62694eea8cb0d149b04b8da4a22d22799ce93264d425e6598ed319f530465f693f51da239729abcbed17de4d5aa6cc65729b154b66548e1ca98f264c17394c696db2f0c5e0901ea06339d49388e5c9a4b20fc6928ef4a8ff33246468e551ca63794749551d9692195ca8e53d996fa4f62953cb5b254d4fee5c293faa90713d4a4153479b9e4d1a92ec7f724b93dde6db8dd51eed4a6e5f6929aaa4335bc65495209f970a547e555078fee) (ReplayFast.packedGroup 6 0x3a2478d898323f23c9c0b988d117c646846ef8f032a260cf47ed8d5b2069560674c958125a615d467d95811e7630ec437948d1da233eca3d85751a9a353c79d93471c495236746841117663114768947b237e3c6c4c191f9276e37242368fef2215560676895811d4a52344378c3b188a506c5799461087a51ec79b934727ee3a347ed91bf1e36349c885888126455606a46886f176630ec5c2941b15e62d147688cfb28f6498c926857515863ac45729581291a2b9467d8eb1158632bc5d9941b15e6518421e857506ae14c48d48ffb175a2f8c6ef8da51d2202149e48fdaab0356046a68d4f1e7653746d08caf10de30ec768947b244e41746b58e24a9bb377c5f18ffb0dce44cca6e8e8d237d560667d8eb1176615d48fc8e8f1306425cac0934c9c4b3a34712548d9da23ccaa6ec9831bda2ecc8fc8f4526b6350c88584db068a52243fb8f90aac31de4799555f9da2245c7994cd790de30ec7688cd710de2ecc61d8c4528362bcc7688cfb28f615d4758955f2ac246fc78d8ded13062b947938f3b0a3a53741ab8f71291a442c9f58f9117b63cca66bcea51956387430a8e090f5e1b34799548d8a3a06546ca948ca9bb260c5d98f4523f2442c6a18195291955867b99461087a39ec73f86511dc63a22aafccc91da23a4c67d857517622f8c5f08ddf2abe3952793ccfb1d62353c39e91f91e4e3feaaafc6cd1b4a557c3d7512f92ea405aa89cc3b1ade0bac6d38f6d298d55567b995551da233ec9a79461087a39ec8d88c3b214e2e14a0d947b0aea37b4a898b85225e558467d934f28362bcc5a29263249a4faca6e9586a25f155ca0d8af316b62e14ab08c3b1b2e518421e8ed119f615d4885912f26621da453f8ea51dd232ac66b8f3b28fa1a1c7998d73122e440c850547da836518421e8a7f1dd2052414c8ed1032a51f467d934f0aae4d6c8ab814f1306506c268877121be4edc6d78dd122f242d2a3ecfc315ba51f40ca9150a8fb12a4a3e8f32a25f3dcc7688c4528c210f473d8e7f0ca23b8ca3d8e891e35544e7c888950cae536459a800f040e37ec68a8eb31ce6544c0078eb30f3a3804a30843d1cf646c4a0d8657112a3b4467d934f1766429c5798b4524c649346a681992b0e05cc1ab88d122ae44bc898913323524684784898319e63dcc1038e73166a518421e8e7b23623b4467d947b19565074a8f8dd11c1e3b4a679cea519e63ba40a490bb214e518421e9263225e3c248988cf31dd233ec9268dd11c1e3b4c781893517c6421c7fd8dcd117215f4a3390dea1773f843668f32aa27544c8858dcb08c229747858ddf1fb6357c85d8f3b1a9e25d4a248ea51956547aa24cbe30e7a5124876546792723f0a850c61525d955567b98b852ac23b4467d934f1766518421e8e7b2362429c622941b15e62d14a3d9263249a3a64aaa8b852ac23b4467d934f1766506c579947b05f64d6c298911929ee3a348df90a128ce4fc2aaad55522462e0c298807d2b0e53dc9f88b5b120e542aa33cd1f28cd4286a0d8af316b6053c4838feca7e337b47c888952a254ede46891a102e649346a78f5f20c2355c19e8f029d1b3dcca30843d1cf639fc3288ee31d11544e6f6910b2a263e42a7bd461087a33ec2ba8dcb08c229746ef8fdb1abe0f2469394f6aac333ec9a7941b15e62d14931924d0f9255848ab8e26a16b3b443b490b51d4946ae7b99461087a39ec8d593b71d1946aea438d10a5bf363496f54e58cae54e25d7ca4d238d53c6a78910aaa1f32c4366950ea24b449481a8a991ff14d365d98d5328362bcc0a181c91ff639866958b4524c649343738a6522662d847c4546794ce519cac353b79ee64edc730934d28362bcc5c38ed128f62ebc7508d2316c246fca728dd128c210f473d90a723623a645618ea51a2232ac8d58f731992506c5798b61176611ec5a29461087a39ec73f86511da23a4c23393f1214235346a38b55221638cc577854b071640049c989071dd233d40ab949d25d946ae7c891ab22164bd46a693e506ae234468d919712fa4b529a6cecb2a2d39867b98ed128c210f473d8e7f0ca23b8ca3d8e611bda3a248df4e619ee633249db8e611766506c23d8b8715e62d147689461087a39ec73f86511dc63a4ca3d95171d96429c74c8e891a2246fc7508b61269a350c6a68d47221638cc2a5838b25be3e4423390a116aa2bbc80090692726241c5058ee919ea47ec0ab949d25114d36a0d8af3170e3b44a3d8ea11a4646fc9a693f11f2230e4a0d93d519922ecca0d8af3168a3b447498cfb240e3dcca0d8af31a462d845d9847b28c210f473d8e7f0ca233ec2ba8c390fee41e43ce800f040e3c4c68a8e73266e4a24719840326024e8c0b988d11e76468489552079f22119c85091fd269e4b4c1a28cf4a69b442c97a93e511a2465c96a934d16d546aea0d87f71d152ebe7b99461087a39ec73f86511dc63a22a72cf731da2518421e8e7b1cfe1944771947b1bda3a248df52df872a0e2c2a58c390fee4b7c986539798724f529f2cf7319922ecca30843d1cf639fc3288ed11d2633ec8fe8fcf23ee4f94a7c934f25a64a247698db51d4a38cc9cb8cf4a7e3506c5798b6117662d1423390a116aa47dc57793f0a7473324a30843d1da23a4c1a2816519ea3f6c13f834127454cde1c594b91aea4eba96fd25d0f3a35d496f4e619ee6))) (q (ReplayFast.packedGroup 6 0x3f067b98fc0a78f3dcc5e38bc124aa3ee2765cf731d9551c67b98e4aa2bb46aca30843d0e3a05946785577999246ac7688e931b720f7482c95771ca947fe72b8c5f23fd54266589234a933361c91a4cd7836e47b2a0dd3d11b7d46ae7b98cc92356506c5798ed128c210f473d8e7f0ca23b8c7498cfb28f615d466b8c45170e52646a18d911b263a2479d91bf1d4237b48858d232a123e44a7f915d1ee65424a30843d1cf646aca4c8d111c363b2c8d890a71b22335c0db91ed00121e541e28dff22f6461c4e09470a2bb33d4051915d204954267b99461087a39ec8d58d111c363b2c8d88cd7036e506c23d953b040e37fc8f654999ee6332466b8c451da2518421e8e7b1cfe19447718e93293233d4a8493c7013e3a247ad53c79ee63b449e3947b28c210f473d8e7f0ca23b8c8858e89237d54266648f732a120f1489f8b311cfa3f24004917d1eb237fc3ca8f2b1da23a4ca4c8cf5278e46ac66b81b728362e1ca30843d1cf639fc3288ee328f63a2468891bf1d4237b4885930d292e3dcca0d8c2318423b4470d8ecb214e2bcc6919461087a33ec2ba8dad22ba358c6168f7328c210f473d8e7f0ca23b4467d85751aa2352479d8e3320ca04ec7858f330ef2543a616d0251b92028c0908f3b1fb6368c81587791e65525e7c88c39183d4c366648f731da2386c765941b15e6348c5b08e971eb23a4c67a9461087a39ec73f865119f615d49868f9122ba525c61683951e6638cc6a490251b92299c0518e9920823ceaa4bccc91ee62ed47688e1b1d96429c7498cf5235606dca0d847b28c210f473d8e7f0ca233ec2ba94971aa2352479d8e33082a3f2c8598321027637347e18f0b23ce2c0c6588b4d281e3a646e59476a0831de43669040a92f429c21e8e7b204a525c8428a671f8636bc74c88ab215145765da8d2316c22efc6958a0f0d1620847b88d1b223e4004834919911464572a84d1ab19ae06dc7b24f2b9ee6518421e8e7b23623b2ca8b54999ee652648d58cd7036e3cac6ff89c10012461c8bd8f59078a1e549e3941b08f6518421e8e7b214e46c4a9d9470a9333b2ca8b54719ee65184a0d91ab19ae06dc23d94731f862e1c6228af31da210f473d8e7f0ca23b8ca3d8e891a2246fc7508ded22162d846918f9129fe51c48a384151c663524a4b8821223e372c8475471a8362bcc67d85750a26055c7858dbf19621354a0794711e761a2ca4c53c79ee633248d58cd7036e506c23d8b8715e63b44a30843d1cf639fc3288ee31d2633eca3d8f251bc23a24688800916620f148df8ea11c363d6468a8ded16c23b2c8d893c719ea144c76990a71b9a10f473d94352a7651cc0ab8e991f223f0c774826d27260c7c459816b2a114f1e768947b237e37b4a0d8af3170e3a845b093c71992518421e8e7b2362429c8d58de1166234540048f59078a506c7928dcd036e11ec7688e9319f632ec7698c01282633d4a1a953b28e6055c74c8f911f863ba41369393063e22cca8453c7a8c210f473d91b1214e46ac6f08b311a2a3c946e6854b278e506c5798b871da251ec7508d2316c246fc6f691ab1bc22cc468a8f251b9a06dca30843d1fca06547888f9129163f6ca238dc906824cbc95953c79d324f1ca0d8af3170e3b44a3d8ea116c246fc6f691ab1e4a37341cd95130fee51d44838f90a78f3f0c19c93c7291e51d46e485d529264142a47d1ab1bc22cc468a941b28c2523ca89d41b15e62e1c768947b1d422d848df8ded23563c946e69461087a4ce477e8f911ada2ed4a238fdb068251daa3aced128f646fc6f6941b0fee3e445da9447200251d48135509aa12402aa09ced119f615d4506857f1e763a9479b9412997733248d58ed11d2633ec2ba8cb30a26377c67a8b0707e632ec79d4cd79ee633248d5941b15e63b44a30843d1cf639fc3288ee31d2633eca3d924d0aea545c76590a723623cc47448d11187646fc78d8ded19ae33d4a898f7328c210f473d91b11876429c8d58db728362bcc73f86511da233eca3d924d0aea347caae8115112a5124a0d9461087a39ec8d88c3b00123d6460f5449a73e51247198d7d1a86364c2cf8f3b0146408c2438821232e44b488c888f20fa2cd45ab922f1fb6372c2308d5b2036377c8ec8b0725b9512673491aaaa27442c6c88d6b2a2600243ca8b3116ae4b349178d151fb63c2c6ef8dcb2686357ca24871d1d3253dc25e8a471c62361465d4e319c622ec45f18f1f1d4951267b98ed128f6518421e8e7b2362544c00491ab1b222cc468a93431b9230ec6b58795245e372c2ba8cfb259a377c78590a716ae3f6c8b88e39283639fc3288f3b160e51246a58e33072a1cfca5c8fcb032a02dc72054499abe518421e8e7b23623b44a248f491d4932ee7528f371975544e75791aa99af3dcc6f68c3b235636dca0d8ed128c210f4a3d924d10de335c885955d112a41f459a8207245e37fc6be8e6899af46ac6c88d6b245e1e5473451ab9ee646ac7659516aaab35bc0879328ab0348c488251ab9ee633248d59461087a39ec73f8ed11d2633ec85391b12a2e3cf4ac08ed128f655548df8f7328c210f473d8e7f0ca23b8c744558199ea56046648ed11d2633d466b956119923b447498cf519ae557c7528dd110de3dcc2ba8ed119f63cec6a792d317663114a30843d1cf639fc3288ee328f649347998caf15ca) (q (ReplayFast.packedGroup 6 0x3f6c7bb89631ada38cc9138d2f22aa3644a438f9525a644ac0b94fe59da2518421e8e7b1cfe1944771947b1a963a2468891bf1c3638cc8858fe51d953fd67688e930dd633d400f84e71b92323c2088dbd2356518421e8e7b1cfe19445f28bb71fea352c6888c2d1c3638cc7658fe59eee429a8d2ced128c210f473d8e7f0ca23b8ca3d8f429977323c7689461087a39ec73f86511dc651ecac68ea52a7e3d0aa22cbe7288954fe84b841115e637549979461087a39ec73f86511dc63a2468894872a7e32ec4e190a9234a2ea47f24cbba8c210f473d8e7f0ca23b8c84b84111d12344499794872a7e3b4484b841115e646ac2d18d111c363b2c8539461087a32a47498bff1a7e35146ad8fdb067a3d7c5068cf512c632ec912838520261934a09553f9da2386c76590a728f646fc8d58af30b462d8c65484111a7235448858eaf001254fc8d59461087a0894a09d4131dd14cbe6ec8cfb1f2a4b4c9db51ffa8c210f473d8ed128f6521c74a91fe97ff41845ff90189feb3fd47689497212e51eca30843d1cf639fc3288ee321524cbc84b833d203234fc65d532f870a14c47ca8fe515e63d0a7f2ced1292e3a9465491ab28c210f473d8e7f0ca23b8c749947b0b463a2468891bf1c36521c76590a7202212041128cf51dd2504c0048eaf1cd2442c6bf94c9244a1b1c6e5896328ee3f6aa09ce3925d132ee7689461087a39ec73f86511dc651ec65d8af31e8532ee8d58b630b464472854ced11d4a32a484b91ab28c210f473d8e7f0ca23b8c749947b13861f4429a91a7223251148b18f2b1f2a36947a18e891a222bcc8df8e1b290e2d8ca6485a322163b2c8538eaf0f2a48d46e594771fb6258c36f8cf5090211aaa3bcd271fa13fd684b9461087a39ec6648ff50a6a458c7ca8e549feb3b44a4b8ea51d261bac67a801f09ce11b46e48ca9212e33247468ff528c210f473d94771bb2518421e8e7b1cfe194467d8f9525a605cc688912b1c6551dea438d10a51730cc617918a9feb51847bb90a71d96545a7bbcd8d087a3f6c7e194ef1ada01040d890509d1b3b44a3d910b1d1a46fa664ced1292e3a9474986eb19ea139c2368ca91992518421e8e690f2a53bc7ed90a71d96545aa77cda712c648d2664ced128c210f473d8e7f0ca23b8ca3d8d9122163a248df5497a92e3b4484b857519f6332479d94ef1d262d3467a91ab17ca10dc3448ffb014246847bb9461087a39ec73f8651067a3fd481a8f2b1ab632b47ed89631a22521c71990351a8a48d43ca939ea92f429c7659516a88b35640f68d2c9e9735641ee8d2ca9df46ac5f284370d123fec05091a122561b9a5a6d1ab17ca425c21b857519f6332479d86891ff61b9ca30843d1cf639fc3288ee31cca498c9268b4d212e15d467d8cc91e76518421e8e7b1cfe19447718e8923562a745b28b71177e2f9421b86891ff602848d086e714ca3b44a3d91bf1e3637b4a778d231cc2447c19e958d066e050c7f54b4d971a44cc53c86d9067a3faa664d097199230b4768909723562f947bb8d631992367ca30843d1cf639fc3288ee31d2651ecab08b4d1b723d2c21b91ab17ca3b44749947b24c649346e4851d190233d4853868327fa511476595670dce540c5a28b531e9a525c8124f4ba0561e9c7a18af307ba3cac65691ca969b55846cf8ed1212e10dc8d58be528c210f473d8e7f0ca23b8ca3d8f431d12344457991bf1c36521c5b1910b1d96364c8538b4d195a32048158f4b2ac616ac0a486cd246a3ba46e5898908d64a2c7c24b4d9da23cca859d1ab1da251ec8029027153a1b647505041a4c6493408a9496985b46ac5f28ed128c210f473d8e7f0ca23b8ca3d8f431d12344457991bf1c362d8c8858ecb1a3e3a6440c85a31f0a456c8664d63a8c210f473d8d931cab521c6885497813e44ca640d1ab17ca518421e8ed11d26372428e861d0e9a33d47ed8fc30afe1a0c9fe851b021a46a46404f4b9da251eca30843d1cf639fc3288ee31e862bcc68f8d931d1246fc6f691ab16c655845f2902b0f4e3a5c8b2865d1c9a06f481d86571f215586768956099933b4484b91ab17ca3ddca30843d1cf64c346648d11290e55849874cc9a12e46ac5f28f77199236546cf871d2056425c8d58be51eee518421e8e7b1e9600147798eae9e97521c6884cc99a2246ac5f28ed1212e518421e8e7b1d26386ca438ecb214e3a6440c8f8523520c4c6648dc9068a016c0b28cf51f863f6c2bf810d1e954c3e7689461087a39ec73f86511dc63a246888e1b1d9651ec8df8ded1e862bcc5a28d9523562f9474c88191f0a1b9c050865d23364c3c7c88eaf00122cc468a94972356518421e8e7b1d32206472a54979f2e4d0c7984e559b923952987d16123562d8c931924d297e56548998b8b22c93956a30843d1cf6404474c4cc99b2a367c81580051de63aba7bbc1331eed4c367689461087a39ec73f86511dc651ec9868cc91ee636e46ca8d9f2356518421e8e7b1da23a4c1ee85a31caa32b48ae95630ef2344474c930ea61b2bcc7a154af9ee652ba822cf7320893a567b98e94a90f3dcca4354c59ee65312a1ccf732871370e7b98c431b854c567b99314a6133dcc9844cd199a233227dccf731f7133d667a8cc8a53f4a7c6644e7f9ee639fa883cf73220d46367b9918c992f3dcc64b4f2b9caa33226b0cf731ac1) (ReplayFast.packedGroup 6 0x399467d91ab24c649342ba8be52a7a19748d4916321d63b44a3d9461087a39ec73f86511dc63c9ca9e865d22c64c047689461087a39ec73f86511dc651ec7fb8f431d1234448d291bf1c662dc47a28ded19d6442c6c7873f29ce3e446b5905121ca23f28d2d53d0cba458c5a291a51eee2ecc69591ab17ca354c5b18f891ca6498c5a2924d22462e3c69191ab16c62f94a30843d1cf639fc3288ee319f615d469d91211d12377c97a930d22c9394e0a191f89e4f2bcc7a150eb9e7654647ca8983224e355c87586a9171a448a872cf591fc946967bb9263249a4d6c8d291229fef2ecc7bb8d2b23562f946a98b631f122d14931924d037a3fdc23384db22453fde8b1916117663fdc2ff91faaa7b54f48d58ff117ca2ecc7689461087a39ec73f86511dc633eca3d857521ca323c09984371e4e402479d81bd1d1234447a191bf1c3637b47658f91214e3a6432b8ee90a3a394c95f92b51ee639aca8d8e80a1cb33ec769953d23563fc45f28bb30aea43946e8873d1e762b9480481bd256553c6a30843d19f646ac2ba8d451b46367c7ed8ddf09424482959ced128c210f473d8e7f0ca23b8ca3d8e891a223d0c8df8e1b1bda3b2c7c890a71d32195c774851d0292267c81d8ecd20a543968d58be517662b947fd4f7797663b4467d91ab14ca3ddc7528be51d6243946e88ae51ff543962988ed119f63ddc7528eb126024394a3d9461087a39ec73f86511dc63a4c9598b871e8a389ca788cf521aa3b44a3d834529c61e9c0028e6f26863b44a30843d1cf639fc328947b1e6143568858e89237d4ace7689461087a39ec959947b1d4239fc3288ee31d11538e1a28ed12056368479950e59da2518421e8e7b1cfe19447718e6525662e342988bb328f646ac931924d2a32260c9718b83219e34ac5b190e4a9e3518421e8e7b1cfe1944768947b1b2a363ca7854e7868a3a327bbced128c210f473d8e7f0ca23b8c959853128f63ddc7a28e891d4143965d98d5323564934099814329ce43927bbced11d263ddca718cf528c210f473d8e7f0ca23b8c9598531176651ec86a89832a322e2c9c450d59da2518421e8e7b1cfe1944771947b1d123a82a71d461087a39ec73f86511dc639949598b8d0a622ecc67d91ab24c649349a78e2723fa47ec5c18d3b0266538a7bbd2b30a623b44a30843d1cf639fc3288ee31d2633eca3d8f77256643547689461087a39ec73f86511dc618442988bb328f6373c02789832a32500c9c490db1e653dde67a934f1c4e3a24750551999f615d479d92d31ddd43567689461087a39ec73f86511dc651ec26d8e891d414ace2988ed128c210f473d8e7f0ca23b8c7498cfb28f64acc9698eb1269e3a9467a90d529f2298c799951928ca4c4286aced119f64acc9698eb11d4a3a4c9a78cf51766518421e8e7b1cfe1944771947b21aa298c23394031eee3c2c7998ed128f6518421e8e7b1cfe194477194031e6e54649b750d59da233ec9698eb11d4a3a4c9a78cf528c210f473d8e7f0ca23b8ca3d90d51a9a3ccca8c9465262143567688cfb25a63ac49a78dd923562d9433785311aa6518421e8e7b1cfe1944771947b1f9e201c3548bf721aa2bcc7a15519994e3cdc3d38e391c39436e1a292b8a1ab34ac69190d521b63fe46a04b8b9b2a0d1476892b91e654ace532853117663b44a30843d1cf639fc3288e9319f651ec2ba93011db233d48d292b323f23a3c6da90971da6377c9a092b317162e3c5b98d531da2518421e8e7b1cfe19447718cfb28f646ac2ba95191e76355c877923d22ce34ac5798f42a2ab43bc91e9166aa33144c2338b7128c210f473d8e7f0ca2546472b91551c655466768947b237e4bd46f683451f22317c2a59518a2ab144c2338b7128c210f473d8e7f0ca23b8c7448ed128f646fc97a8ded068a239c7c88c5f2a3313d4a8c8f96a567119c5b89461087a39ec73f86511da233eca3d85751a9e3cec95985751da233ec6a78f3b1a86119c5318b711766518421e8e7b1cfe1944a3d91ab212e367c7bb8ea517ca3fc4a9e84371ff637449a091551cae386c76590a71d323ba464081572056504c82952b39e164acc8df8f1b25ea37b428983451f22317c27a8f970a9627d4688914715e238ca959d461087a39ec73f86511dc63a22a09d195138145562ba8ed119f6353c79d8d4328f646fc97a8ded068a3e4462f902b1f2e34be73780049eef367c7689461087a39ec73f86511dc651ec79b9341189e3134988834520561e9c0028d611cde3e5ca02ce89280946965d98cfb235615d48fe91fb255a04cc84b8dde9db346ac9268a9d04fe3b62664c79d001e3c4c68a9336aa7b33ec8d5881915863ac4a9e4fe58fee225461b9078a153364c985553fa13238e431b904caadb1dd4ab64ff5991e10448d58ed11d263fd4647953f21522ea46478ca908223b447498dc90dd611b4273801f19ea3f9466491a528c210f473d853522c63e5472a50a9991e46946ea8411215154fea9f8f769feb3a945f2959314ca0284a2291a11e5656346568ff49eef3b44a3d9461087a39ec73f86511dc63d0a65dcf3d2a05359e7798d66ab272edcac951a5a34a30347688e9319761bac67a801f09ce11b46e48411191e3b447498bc91e5632b46d28d731b323764a30843d1cf639fc3288ee319f651ec7448d11237e386c8858ecb214e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46ac931924d13060becaa2915705f6260c05893d92a323cdc67d934f191e4b5c36c8ca91b92189487a8dd71ea21e9c71c8e1caa8b3b4c8938be92a8a43bc69f8d451aba3cac63f84d105ea2e747568eb124c63ddc8898ead194e54648ab91ab090254f479b86151c393ac68028eb1174a168c992906e9d633ad492a4c7fa7b2546479b8cfb22ae4d3c7bb91132356498c801901d090217c46e48ead2a7a18542d58c7f2129447e8918b6504fe447c6918ba4a7db46a47528ae529bd3b6667d9157269e3ddc5c69263249a389c76c9122aa7b329c9ec95191e6e3ddc88a9461087a46ac8e38db92a7a1ffc5b18ba4aa7b55d404292d8a7b3546479b8cfb22ae4d3c7bb8b8d2356498c92685751b961c644788a9d1bbe449c8918ca9272a04cc36c8e2705f64f6430a85ab02e637247a88dd71fd6374c849551999f6455c9a78f77171a46ac931924d0aea3ceca8c91632a7a448c4c193ed0e32449c36c8eb0a7db455c67d934f0aea3cec5c695191306458c7bb93ed0db23ac6312833d21e94fb667d91ab249a425c9f69126aa7b3b448ab8f7728c210f473d8e7f0ca23b8ca3d91ab16ca2a7413f911f1a462bcc7a15157971a3b447498cfb19ea455c67d8eb12a79455e75291571da23a4c67a91ab17422d947bb9461087a39ec73f865119f651ec2ba8f3717162e946918bd914c6447c6e586a92622377c3e68615121216ac6598ca91b3e3d448159093194a363c77593410c1a42425eccf771da23a4c67a8ba1171651eca30843d1cf639fc3288ee328062f628abd2d322ad4c4667d91ab0aea372c35493951bbd2e2e7689461087a39ec73f86511dc63994a3d91ab068a1ee45c587b90a3a46ac5b29461087a348c678911c9717559ca3490a714c64bc47ed4ba19da23a4c67a8f77171a518421e8e7b1cfe19447718cfb28f646ac931924d22462e849698eb11d4a2e2c5d293111db64e247a294c906ad4c465d28b871da233ec9698eb11d4a3cdca30843d1cf639fc328947b0aea4c447688cfb25a63ac47528f3717e63c2c9da82cb21294c466ef8ca91b3e4c449978d8f28b94cbe81585ab281e0bdc7984ba1971a3b447498cf522ae51849318b8d1eee49348918ba11da254f47528b8b1db62e949978d8f28ba3a32997ced12a7a2f647524f638016349c94d545d9766518421e8e7b1cfe194468f8d1128ba38ca76dc43d1cf6372428e87b911f23a6475d8fdb1f8650e469089391a9a3d144b48eda97b33b4495c8f3297432e94768953d1d4a3ddc8d58ba106ae2f6479b9263171a49348918b871da2518421e8e7b1cfe19447718cfb28f646ac2ba835722c65324a01928d181630349888ddf17d25514a788fdb0f7240ac3d380051cde315c9a18f6297b353248538b8b28712e869318b8d1eee49348918ed12a7a3a94a30843d1cf639fc3288ee328f63d145c59388a6234a346068c0b1da251eca30843d1cf639fc3288ee328063cdc654931129c600142d58c5705ee503a946ced128c210f473d8e7f0ca23b8ca3d8f42974b3b44a3d9461087a39ec73f86511dc62bcc7a14ff7a612465e17b9224971b518421e8e7b1cfe19447718e6516e62e328abc57519f63cec7bb91ab249a54640b9835711a2458c8ab9129232e467c8d08ff717d2449c0998625067a43d476891ab17d23a4c7bb924d224e3fd45d28cf52a7a3a94a3d9461087a39ec73f86511dc6498c9468f77249a449c19e862502663fd46a78bb308b62e745d08b9b042e2f6499790351f3e356c842906ca51b448c94685751da233ec8d58be91bbe3a4c5f38f2b1b4a2eb47bb8d231e4e046488e4f279a462e147bb8ed128c210f4749947b23563c9c88f84d512c6346c9618cf11d962d3ca6290451c36395c5e7528d95e63d0a7fbd51922c615d47688cfb1e763a4c67a953d1d4a3ddc8d58ff7251a2dc47688f77223651eca30843d1cf639fc3288ee317d62e4490195471eee53448d5554795e63d0a5c8cff51306458c1ab8ed11d2633d4a9e8f77222a444ca3d9461087a39ec73f86511dc646ac9318625067a43d43f78b9b1d5a2e44aa38b63235e3dc414193e900e5551e5798f42a51b425c769928d2a8e372c8758411288a4edc7958dc9194e0b2ca9f50eb9b9643aca30843d1cf6429c74c8fdb085e4492875cecb2a2d3fdea8c85751da233ec79d8e9319ea3ddc931924d22463fdc8758ed12a7a3a946478ca91fea455ca30843d1cf6356468888fd1c3638e47658e1d2abe3a627fbccfb2356493484b91270d524a327fccc3719ed3e368e38f8ca24b557c8928e390c6e4132892c2cb21292e4675a91aa9e4f32a49138e6f1ab346ac5b28ed128c210f473d8e7f0ca23b8ca3d8f4326823a246888af31c36348c76590d71d3250d497a50eb9da254f47528c8f19523fd48d59461087a39ec7498dcb107e43ac6a28d59244a3cac6888e1b1d96429c74c8fdb2abe3c9a875ced12a7a3a946478ca91b9646ac41f8ff521d62bcc6958b91026623448d0916302e6353c7bb8d531a8244947fc8dd11532405c6e48ff71da236947994ff7a46a1f3430a90931ba643d46e690549e4f29348e550eb9952518421e8e7b169e429c74c8fdb2abe53bc30a8e1caa3315d467d8f3b1a9e3ddc5d991ab24c64934a8c8f9523fa260c893912317d2355c5c79120aa7b3ddc5d99461087a39ec73f86511dc6) (q (ReplayFast.packedGroup 6 0x51ec9268d3b1aa2352c8908f431d12344489391bf1c3638cc7fa910b1d961cfc74c88c329293ef66d28d0c9d77355c8904b7ba61a3b445c39461087a39ec73f86511dc651ec7a18e891a223cc48df8e33221627ec39f8d6b16f54c368ab9461087a39eca438d109cef518421e8e7b1ba22b0c73b902a991f455c6b152559da23a4c8ad8cf522ae518421e8e7b19f615d492a8c8f0d123cec9868dd115864c3ca438d10a61b15d467d92550d123cec9868dbd185a3aea986d2550aea3b4467d86891e763a4c8ad8cf522ae538c76991fea61f455c6b18d9f28c210f473d8ed128f646ac769902b0a3a4b6474c94d12acd30b66478bb7185a4c349874ebba2ae518421e8e7b290e3442a71d1e1191e2edca4b8d431b3e538c815851d18593b4e0028ef32ad5495692a924d1da2449c67d8ed31d26456c67a915717923aec79551619de642a28ffd461087a39eca438d109d7715d467d87751e763684a30843d1cf646ac6b191e11d7647fc00592d920560014779930b290e344275dc5751da233ec3ba8f3b1d76478488b911928c210f473d8e7f0ca23b8ca3d91ab22c23ef494d8d2715e63d0a8ffd461087a39ec768947b15e6559c8ff8e9921521474a10516197f2445488991ab17ca498ca7e87ff13123ab275dced128c210f473d8e7f0ca23b8ca3d91ab16c62bcc7a14fbda5b23ef28f0d461087a39ec8f052d98a3a1ee496c4fbd9b423aec7de5255a49a449c5fc8bb723562b947a780a1158620648cd9254a1e73b44a30843d1cf639fc3288ee328f646ac2d18af31e854a368d58b6315e64a3292ad115222646ac9318eb523524954756864d1ff946a6768947b28c210f473d8e7f0ca23b8c8d585a315e63d0a8add24d22b615fc1f99126a2b746ac3418bb717ca2e3467d9263249a15d48ad8719153a377c893912327fa10dc53c86d90cba46a4879831322c22b0ca4b94891fea455c3509168a2c32edc8d5868322b6493438c912724c62e3454e9123086e2f949fe86d9235229e487983130aea33ec6ef9161022a409c5a69263171a49348d58a9d224604545db86830e32449c5f293fd0dce444469b8d350e723e244518ff2969b2f545a65161976e46ac3419263171a49348ad8a9d22462f9438c912727fa19748b09111288e2e34931924d295248e2a23cb870aea33ec6ef8d990a36372c8ab9461087a39eca2390a71d323f6c6d392951d29511e5db91ab0d0649347688719224e498c5c68a9d22462f949fe91110cba45845c38dcb28f63b2c5a790451c36395c8df944727e1522608a8a67204d3a567689461087a39ec73f86511dc651ec7a152959da251eca30843d1cf639fc3288ee31cca470494a936d1f2235bc8868e951b2226b40ca8f11291206c4638938d2b014a56a30843d1cf639fc768947b252a195c6068c0b1da251eca30843d1cf639fc3288ee31cca47049948cef220236440d88f10a52b521c79e8e57252a46fc9f853298cae35bc44a9328a88f511c91c51119da251eca30843d1cf639fc3288ee323562d8c5798f42a2b746ac3418be5249a456c89393fd23520c4c32e857519f6377c88a911322222edc5c69263179244a48918b6525e246ac9318b8d249a44a48918bbf0d062f948ad912727fa2edc7309263171a4934894912323562d943418be522b6449c9fe86e7086e445488991311db22f7443681431fd53b667568eb5050544c69318b8d249a44a4891809f23561a0c5f2915b224e4ff48d486e722622edc21b865d0aea33ec6ef911322ae3b64756886d201617fc879833d0d422f548b494969db346ac5f28683222a498c5c6924d2252448c5b28eb5050539867308ed8a5e34bc47cc90031a72348c4368b4d1d5a2b0c9028558a25346ac3418be5249a456c89393fd23520c4c3739131225210dc88a9113176e498c53c86d9200643cc5cb8bdf17ba402c10b8ead1d6a2e8c141515ba3561a0c5db8be515ca40248d4831322b640146e491ab0d062f945db912115ca40248d483130cba15d47688cfb1aae3cec6a28d3f17e63c2c8ab947b28c240146ae839b267646ac5b185a322c94cee579956723fe429c99d8fc29abb46ac3418be5176e44846ae8ae5201246a418980a1233e1b9c6af8d572226498c8ae900522622e34a0882f506ce400c820906ea2bb3ab475a915ca2b72edc8d58be522423574926868315ca40248d4831322b619742ba8cfb1aae3cec6af8d451a7e2fcc8ab8b8d28c210f473d926322463b6486b9263171a493489191ab16ca168c8b250d7a1ae4786ab0934f9d3234447658e1a9db33b44a30843d1cf639fc3288ee328f62bcc7a14ebb995e4c848e58fdb0d9a3aea802d0051736407a8aed11522220a0c92a8b632409435e6b18ed11d263cac6e791152226518421e91ab24c62e145b290d7013e45747568ed9087a372480f895f269e1d344f492d89db340ac3d380050b563bcc6fb90fd1db23b44a30843d1cf639fca3d91ab264247842358db920b235b479c8cba9db33f6c8538ecb2a2d45767688e931e564454888947b28c210f473d8e7f23560a0c2ac8caf1b7248148e580090f4e40ac8ae95031cd23cf29a7cfbb1f86187475d51579da233ec8d58bb322ae4d3c76c835727da4f648ab8f77171a46ac931924d223e458c05888d1233e4f64a8c8dd91da233ec8ab934f1eee44548898bb31d26) (ReplayFast.packedGroup 6 0x32a49868e1ca08b258c6ce4f4b98ba440c3ca91eca61b3b448ad8ea51d2646ac9868be71e56369484b8ff51952518421e8e7b28f60cfc30a8ef3246a3d2c64794ef01323a6467a90451d963784a818fb50fa256427a5ced11d2646ac9868be71e5636948ad8ea51952185491a90fd067e3bcc75a9097067a518421e8f4b214e3f6c88a8ed128f646ac6e78a0d12ea33347af914f0fa22bcc88c9596a22b33d417b8cd71da251ec9d94f4b9d96386c688530d9da2518421e8e7b28f64c3473f86511dc62bcc7a1530d9da23a4c8d5930d1e963cac9879119212e3fd4a30843d1cf6445467a9597222636447da8ecb214e3f6c6478e98a2274c3488c91ab1da23a4c88a8cf52b2e3d2c7958da522b63a949878ca9212e518421e911329c649a45268fdb214e3b2c70d91a119523b44a3d95031d5e002471c8e1ca9c7425c7fa9461087a39ec74c8c2c991f3694768915b1d4a32a4aaf8a4d238e185470e4fb59da251ec70d95032343395c8d05269a396471c004861524d1444e768915b1d4a3fd4a30843d1cf6557c74c8ecb2a2d44567688e9323564c347a58f2b1b4a425c5b1915b1d4a4c3c88a91131fea32a48ab9461087a39ec9318fb523563b44749930d1e963cac84b8ff5191e347c6d291ab16c63b448ad8ea5195244746dc94e32a593ed67da8e692a0a1e5485994ef246a557c6788dcb09aa3a643ff846b1d5a04e45a754e3a392269a647ced122b63a94a30843d1cf6557c74c8c8ea1673b448ad8ea519523872a82c33f1de639a28d0ca0d171a46ac931924d2b22028c22491a12082223ca8290b3224623c496b5577a3562d8ca30843d29a244747ed8963085e55da986ced1212e455ca30843d1cf63a4c3e8930d19ea5644a718fb5290e3442a71d0971fea538a7daced128c210f473d8e7f0ca23b8ca3d8d911f69538ea30843d1cf630b474c930f1da2456c752955f1cd2002471c952cab232834ac84c2d9d96545a986d30d1d96545a647cecb1c363442986c7d1212e3fd4a30843d1cf6429c74c930d1da2456c75290971fea518421e8e7b1d32557c987952d067e3bcc734530d9da2456c752955f22ae518421e8e7b261a350c7688ca9212e518421e8e7b1cfe1944771947b2a5a364430a8e8929de46fc7ed910b060e356c5ff530da90e3442987d15728c210f473d94871a21456e67d91ab0aea2f948ad8a65261e425c9868ed1261e425c21b915b14ca2edc8d58be528c210f473d8e931b3e323c6168f851ff61a0c40c8cf529c63a6493e851d2056455c76991fea9c73b4474991ab261e425c5f2915b14ca30b47c2868319ea20648ab94e328e14c3679d873d2b2530b69878c8f1b3e3b4484b8e93185a15fc67a930d1cee3b2ca8b4c2da61e323c6cf8ed1212e10dc8ad8a65176e46ac74994df19ea4c3473b8ecb2a2d4c368ab8ed323fd4c3e8ad8a65176e46ac7688e9319f615d46ef930f0eea1cf4986530f9e764c3c92a9461087a429c67d8f0b22b629945db91ab17ca455c6169461087a39eca628e992ac214747689157266633ec785899f0a3a46544e09052a6673ccc6d08d63205530b677489890f8239346b18c2d000a47fc77990a8a61f33d43418ae51ecd30b67688c2d1ced53168d5915b14ca2edc5f2881915862b947264b4f9da251ec7658b4f28e25314a818f911cd237c4abf4c2d9b423cca986d15b14ca2edc8d58be515ca3fea92acecb2a2d456e8d58be51da23a4c67d857522b633d492a930d185a3744561873d1e764c3c7858ddf266644842ba8cfb0e7a3cec56191ab17ca429ca7891e0a2433b2ca8b4c2d985a15d47688cfb224249348938ebb1e763a4c8ad8cf529c64c32999c4a12665538e76994e2985b493489091270aea33ec75d8f3b261a36f46165121a61a15d47688cfb1d763cec749915b19ea495488a9113176e46ac5f2926317e63c2c8908d451abe2fec5728ffb0142466c8f08819251a43cc2ac8ead0c9a3ff2890ced119f62fcc78585751d763cec749915b19ea4c3492a91ab17ca518421e947b2242372c25094971a5a0f740f6956725b2429c85494f120c1525e8d58be524aa4484a4b84a11da233ec5f98f0b261a15d475d8f3b1d26456c67a8f2b1b4245846e58d9328c210f48d5881925b242a45988dff1cfa27047d48cc11e1945868b091a901424a348cd9115222646ac5f292631d6a197c756864d1ff945862ba8ed119f63aec79d8e931e5636848d58be524aa44842508dcb17e63c2c9868d9322b633d4a30843d25b2418498551e19b26518421e92d923c240ac8b08004a0c3364c5988dff1cfa27047d48cc120a9525e92a8bb723562f945728ffa9d7749548d58be5255e3b44749915b19ea4c3492a8bb723562f9467d85751d763b44749915b19ea4c345db9461087a39ec73f86511dc633eca3d924d0aea525c5c68cfb2356498c9268bf309421aa4785912320c23b44749915b19ea350c6a88d4b16f63b44a30843d1cf639fc3288ee328f63a24a8b91bf1d964ea48855061a4aa33ec5f98f0b1aae372c05091a10dce4c348ad903520c21c1c8958dc91da23a4c67a9461087a39ec73f86511a22386c7198ecb13f6362c8538fc3047638548f454979bbe449ca4b8ff51aa2352c7a18e891a2246fc70d8e3322163b2c39f8e991186525275dcebb1bbe525c7689461087a39ec73f86511dc6))) (q (ReplayFast.packedGroup 6 0x46ac6e88bff1a8634e46a88d4f221639ac8df94691d12002c97f8fc51b964d549134ddf9cf610f467d8d031cba3de498d926719ce39d46ef8dd1082252cc7e38ecb2a2d377e73d843d19f6340c72e8e751e1e3de498d8de328c22aec7ca862524ce0cf46738cad1b4a36646ad83d11a0e2ffc7af8d431a72352c6a88c032216540c8df8ecb1cae377c9e98b431cf610f473a8d5b28c20b7c42a83c91f8a3be46e591d9246a28fc30a91ad19be3c24669864d289a3fa29e9cfc11f8e194479e8d631c660a549e94f8d9a0e442c8df8cfb1a0639747e28f8d1a0e0f2473594689f1b3f043288ee31d1144667e086511dc63484a3082651a0e34447a18e891c362bcc8df8ecb1686002c6f68f4d204a3f1c5c18f1b0dca159ca418f90971b353c0118deaaaaf10446888fc12aad46ae6568da5296653a430a8e1ca96732b46b194b29bbf341c57994691a1a3994687933f25fd499ea3083d126d22fcc60b8cfb1a06397475e8e752b1a378a681cd031a4e34849334c31a8c2397467392b11ce930d661a8c31168d33be6b78d6d19dd56466dc80851d3e139c6ee4d639b4a135491a5045995a08c491391c309aa411284bcfb90ca13c2e7dc8f3c9e7715c42bf8e2ea6d333ec9ab8e5d19ce4da47874de59bca3cca8abc7791bca3cca79bce7f1cf610f4a3080f51b920d140b2871d1d063a7c7e083c9120e4042926cee31d1153e68ad8abb29f12e7e8ad8f3d290e2e7c7dc515b9da2456c752924d1e6e33ec8ab8e391e7654b484b8f0aa2af3cec004924d22ae358c7344ca5994a40b279dd15728c210f473d94871a21425e768915b1d4a49348ab8d631e6e3c746538f32a8870204666524da49a510c41087d1212e2bcc695857519f63cecac88ddf1aae46ac5f48d55171a44646a88d1f1f1a1c6458380a321da43a480b91551a82410436e90229f1b3b448ad8ea50aea33ec79d95911bbe425ca218385223235443e88d571d2633d47c692632aee10447fa5577a8863b448ad8ea5212e15d467d8f3b2b22377c57991191d2633d47c68d1f1aa2498cabb911d0a6e46ac5b18d5717d2518421e8e7b1d3201cc31394051d3a128477a86c7234e53443ff524d9d96545aa02ced128c210f473d8e7f0ca23b8ca3d86572809498e768915b1d4a425c2ba8cfb1e7656446ef8af3288644647c68d1f15de46ac5b18b8d28c210f473d8e7f0ca23b8ca3d9263249a0c1c2368e9d1d32195c8658d1b1d1246fc6f68f9127d644cc35486e521b14476768915b1d4a425c2ba8cfb1e762bcca2191191f1a347c57791ab16c62e34a30843d1cf639fc3288ee328f6498c926911d060e11b474e8e990cae432c74491bf1bda3e445da93eb1f6a400288eced119f6456c75285751e7656446ef909728860e1488c8d51214e20846ab8f0b28c210f473d911d1d32557c5798d1f23562d8c6958be91aaa2e34a30843d24c6493486590cd2346346c7a69063225a457c91d8ad30d8e44cc597929b0d523f0c7ed846b0ab608ec17590531d9a3daa7c6d0a715e6518421e8e7b1da23a4c8d58db90b46002c1ee8e991fb63cacaaf842f194e36a47c654d19da2456c752955f28c210f473d8e7f0ca23b8ca3d8e8b1f2237b474491be9d3b518421e8e7b1d323b448538fdb085e3a74799511d8822404288cc5751da233ec79d959122b63a94785915728c210f473d8e7f0ca23b8ca3d8e891a2246fca43910b1d5e002471c82cb1da23ccc6539098a8873b44a30843d1cf639fc3288ee328f6510c88c91ab0aea3b4467d8f3b2b22377c84b8af3222e456c7529461087a39ec88e8d111c363b2c8538e991fb653446d48f62a9a33b447995119a2163a248df511d9a3e2d8c2d1911c9ec7329caaf8baf2965445e88b91191ec5510e7688e93235615d467d8f3b2b22377ca218cf5212e2bcc8ab8b8d28c210f473d8e7f0ca251ec931924d29a2349c6919123170e49548538fdb048a344479894871b2239a40048b311a2a4d0aa68d1ab212e2bcc5b19461087a39eca68911d0b464b6c0ca934ea5b73b4467d8e93235615d479d95911bbe510c67a8f3328c210f496d8ed122b63a9474e8ecb2a2d3a7673d90a71d323a747ed530d9b122cc27fad01917ba404aa21cbe92885425e768947b28c210f473d8e7f0ca23b8c7a155919da2518421e8e7b1cfe1944771947b1e8656445798ed1212e3fd4a30843d1cf64c346168e992226429c9878dd122b63a948ab8e7f0ca23b8ca3d8d111d12521c8df8f69191e37b49618fdb1f2244548858d912a0a42caac8ced1212e3fd4a30843d1cf64c346168e991ba2456c75286572b21444e7688f32a22b349c6a883072aed5646768947b28c210f473d8e7f0ca23b8c7a1952d067e37eca6b5577a3562d8c4108aef171a498c92693eb219640947dac6e522654c3e76890971fea518421e8e7b185a3a648538e93261e33d488c8e7f0ca23b8ca3d91ab1e66323c7ed959715e63d0a987d30d1ba23b4484b8ff522b63a948ab9461087a39ec9878fb51afe35f46548ed128c210f473d8e7f0ca23b8ca3d8d911a223d0c7448e1b15e646fc765910b214e3a6468f95769f6b521c688530f9da2456c752930d1ba24c3ca96833f1de639a2986d461087a39ec8ab930d1cfe3cf4a8b530d9da2425c8ad8ea51fea518421e8e7b261a557c74c8ecb2a2d4c36768915b1d4a) (q (ReplayFast.packedGroup 6 0x34243288ee31d113c8685290a3268a1da405a929f1dd213547a192bf1e4244346a893a4a89b3b2c70d8d10a35b31ac64a8c67052a46b2784d32728f639d4683843d1cf63c245f291b11d96386c6884f09a8f63b444a392aea35b335468580c5242147c666b8d090ca23b8c74492bea0872cc473e879518d63194882902b0f7235c28fad47b1e1e32cc6f18ed1128e2ec465493270d064ff2711d1b9188a3d6a965d2ff1cca4b2c70f8d09214a3cf4711543ba2b61f545798c0f237e3c6c6f6943b221538665af8e189b872d7c5009000a233297490c4fc5810a471a5cccb9923f938866ca816520552e665cc91f899bb388466e543ba7d63e426d9c4612a11382e5ad887527d135de8df8ded289f5204a27522b9ad61fdc81c4f3f96be0a7c79f53cb8e7e0a549e5939e984f1fdc6b58c371cd200245988f591a2a309c83c530ba2b62aec7a24c41995e1e7459a82071ce63d1c6b191489dbb3de475e931b1dba378a77ccee31d11536e6538f32a57b456c55d8bb31a9a298c8698bf923f933a6aa5926b237e49648ad8de51ef240c474991b51b42160c7878ca71bc60b2c849833f0c2a269c6fd90f719d2471c73e8db9185e442ca808f91112a545c95e865720f54af66f28da10b0649647bc8ca70596424c4d38e7d1e620cfc30a91bf21ee471c617910b1a223bcc854931b1ae6367495e8d1f22b62aec1328dc90f72191c74193b31eb63a846cb8f45022a56047788d4329b638ca95ed2bd1a3e456c55d93b31d423d1479e8fb9277e3f0295ed3b51d054ece68f80df013e2d848694f319b1e04ec8164c2fa6c21c740b28d9ca06b0cf41e88733006a352c7d68d3320693d3e6278c4d1ac151865728bb728c2251c7a74c33986630bc88152738f4e38e46f28ca70b0638729e9ce7b087a371c9e990311c5b364c6f28da118f635cc7348795166237fc73e8fa920560c844c58c992b024da46868c3d281e302c17b8e2d215940c68188cfaa7a739ec21e93d326d208ec6e3856723da37fc4e090529bbf159c8f653d3a51639ec21e8de51b8e32b49e98e7b087a37949458cad1b4a183420e8cd31bbe39ec21e8de5195a518416f87331a0e372c26a82f712c64afc74f8d5b24e600248f68eaf273e3a247358f31276636d443f92bd1a1e194460b83071a4200d424c8cd91f72426477a83c3067e002c98a4ddfa46a1f346f28cad1b4a48d42c48cb324114f4e9e984d51c5a377c26a82f724e618dc8294ddf99a6180c6ef53d39cf610f46f28cad1b4a48d43e690549bbf414c31b8533230e3f647799249211a21fc8f64e2d98f6313466b81b7078a38b423d9472a4e737946568e391f1a305c9d9d4611966251c68393b31e623c3c3288de31f72262476e4f8d922e3872945ce7b087a37946e3928b1f1a369465682f7246a1f348264f8da5163e346e38e7b087a4da4673823b24e6043c82a85330ace3bcc8f652739cf610f474f8ddf24e54a2e7c68dc71cf610f49458e9f27a64a2c74f8e7b087a37946e38da5195a3be46f28cad1b4a32cc6ec8c7b1ae62f348c19185188237649858dd1231238e46f28cad179a341c8408cdf2456372c6bb94611966356c1e882df1a0e30346268e0b1e623c3c3288de31f823ee419e8fd109ce34e480c4d779aee2bcc6938db30ca23cc43068cd708f606dc119943aa45746146f28cad1b4a32cc6b98bcd246a48ac91387950dde242489e8fc52232370c6c58c0d187e47d48f89042988341148e58ef31b3a13546b1922b24521bbc484913d2232370c6068c3d187e31046c48d8b23ea411c821841d23e13be6004922519ae372c26a8e691a0e36447358f31257a19446908db2a7a74da4673823b1bbe49ce5be8b771bb233ec6838d0309ce0c1c7e0927325014d566058c0d215536cea3082df1f823f447dc4d7798f635cc6838e2d1ac244646198c2f1c9d4c2e8c491851c7237946568da5196631ec6b98bcd09aa358c91592290f2a1bbc484913d2232370c6068c3d187e31046c48d8b23ea420482193d123e14a2e73d843d1bca35cc6e38da925163e346e38e7b087a32cc11d8ce71cf610f49858dff1382414a945d369195a258c9139225245648a47638ef318f6335c7e28d7d20ae310c945511998f6335c945d28b22893f167798e689e9f3f047a78fb8a617341c9d58e6b26093e3673d843d28c2251c5f68bf31ef24da47c6943d23693e366f28ca70ace0b2c84c833f1de647b27a1c86f18764fea6efceaf1bfe27048294dc79b8e39ec21e8cfb28c20f446e4837d11f213ac142855b1d3e340c6f28e5d1cea356c6ef8bf325624da460b8ca71e863e345fc8deb1a860b2c2b38f1d261637441e28f5f1bae452a7c6cc7b194e23e46e4837d19f6340c72e8e751ab6156ca3083d11a0e3e3447c8dc906fa33ec6818e5d1cea356c2ad84eb1b8e51841e882df1aa234847e2901b16de47642d49119082240646eb82cb0ace431477991ec9f1b3e3469c8d2715e651a47328ee30ca23f0420890191bae12646878d8b13f647bc5988d0d1c5a3f246bb8c3f1b653d0ea3083d119f6340c72e8e751ab62e346888e1b1cea51841e88d0725fe3bc4aab8f3d1e863a247e08af3237e0f24693910b1f8a2fe46654ddf9d3e39ec21e8dc919f6340c72e8e751e1e3de4673931b24ce378c6ef8cad1b4a356c6e48cfb1a063974a3083d11a0e) (ReplayFast.packedGroup 6 0x341c21e8e7b1da24fd46f38ca926c6521c8a9947b1a22341c21e8e7b26c6521c7878ed11cea4fd46f38cb31bc64a441e88d090ca24d9c688929128f639d476883d11a1219446a18d8b22dd4d9e7348b311f9245d48d68e331a964d9a8a9cfdb1b4e454c04c92d7244e30dca0b52d7a5ae51ec9578d111a0e10f473d9363290e3c3c7688e7527ea379c6598de3195236646e78e1b1d96429c94883d11a1219446358c6518d23644757800916623bcc8c58fc922ea3f346b4932d235a54846c48e331fb635146a58a99225d4b5e96b8d090ca23b8c9358ded188a3a249508c7ca2a73444683843d1cf64d8ca4392d71a121944771926b22a6364474490a51eb6027c8865153a8f63b4473a93f51bce4abc6548d111a0e10f473d9363290e454c72f8f0f1966378c70d8ecb214e4a446848651183230546338c691cd200243ca8b31230244047e491750dfe06dc8d686671c66374c3588a99062e4f8c8784e5f9b32306460a92650012507c7db5153a8f64abc6888d07087a39ec9b194871e1e3b4473a93f51bce32cc6f18ca91c363b2c853929107a234243288fcd1cd235f48a98d431b163f6c8b7ce3326cf2a649b351539b3231946348da70dbe489c914915322de3b1c5678e5ea6cf356c8974fcd98d24abca3d8ed11cea4fd46f38ca918ca3664004918b1c721e547878cb31bc6344470d8ecb214e4a441e88d07087a108c91a952d1b4e37447ed89751f994d8ea3d8ed11cea4fd46f3947b1cea353c9488ed115763c3c6598e8f1bc54b5ea3d8ed11cea4fd46f38d07087a344470d8ecb214e4b5c4ba8fdb1b4e028c7878cb31bc6366455d8e7b18d631947ca948726c651ec9578d111a0e10f473d8f0f1da239d49fa8de71966378c55d8f95290e386c76590a725ae25d47ed8da7014632a46cc926b18ca31a49b3947b1a22341c21e8e7b1e1e3b4473a93f51bce32cc6f18abb1f2a521c70d8ecb25ae1bac74c90a712ea3f6c0518d090ca23b8c9359451221a3a248525367a6ce369c6548d9918d631946b68d911b123cb29b3d367013230dc9675363a6c635b46c8930d1d5d40766a78bb923f94d8ea3d8ed10faa49ac887934516be28049988dc3236d4b5ea3d8ed125223c3c73a93f51bce32cc6f192d726c63d6c68486511dc63a229b1c3d114862a749b1901d1a7e34e46039016a5af51ec7688a4325223c3c73a93f51bce32cc6f192d724d637b45c28e231a1219447718e88a5af1b6496b88f1204d505663d8c6518d230ec437918b24320024a0a52099c7231149578c7b18ca31a48c5909918ba4ba4165887f23da0f146ff913f138248229ccd2af195631946348d97187621bc9cc8e4f22a644ec19f941a9b872ed4a3d8ed10faa1fec6e14fcd867a3d7aa5dc6a926eb355c9ba5291a52234243288ee31d114a46a3d8d112522341c21e8e7b290e39d478794bb1966378c506929f255e32a48528fcd05ee2ffc73491ed1afe21fca9592249f9b4294a3d8e751a0e10f46888e1b1d96429c78794bb1966378c506929f255e32a49488e7b290e47c43ca94ef1fb6356c6348c651b3200248c591891c723d6476883d11a1219449358c951922387484c8bff1ba23f3426a91d31ff2338c719836f1a96548c8864bffa8f639d478794bb1966378c506929f255e32a476883d124d6325464880090f2a37fc71c9189246a270470e8d45209a37447e68dc911862ffc6a8910c9ff34abca5d8ca91966362c7968fc922ea46b26b3cd6719ad3dce472840721c53cfea3d8ed10faa3cfcaa687caaa470c1c5ff51b38dca46caa5dd47b1bce52ec73a8b07253e3c3c5f58de32a464e9c957856723da002471c82cb213231dc84a8c6918ce46043338dff138246248bf8f59188a2e14a3d8e751a1219447718ed10e660994683843d24d637b464a8c911d12344495590a51c463b2c8538f731f9a3fe47088753221a51b49de8d511c663f6c817859f18a1548e9488d07087a39eca438d10a7574eac2899522a74f3ad4a3d8f0f1bce2fac6f18d090ca23b8c74492bf19ae144c3ca8dff21fa27049d34f73988a303c7b991e2a97751ec7878beb1bc64a44a5d92aea3af2d749c94f73933e3dcc49a8cb323ae51ec73a8d571daa3bec25c8d07087a39ec6f48d09183230546489053211e37246e58039199e372449a8cb323ae51ec73a8d571daa3bec1e88d0918d6306464a8c1518ce44e489d8e01228245148a5886f1bae476c8468a892426483c461913528da350c80b80231e7a4aaa667c3c50482333c1d9900c999f47b4a138ccf1e8e425497490b91762375c87390c30046461c7ec8f3d1c96476c67290a726fe42349238fdb14de2d7c74c829f28b542e62a982411daa3bec1e88c6b18ca31a464891dd1b2e316c62e8e4f2172488c6a18ee7212952ee683843d1cf631946348d112556521c7658c7b23624dfc655833f1de6454c61d91f0a55f51ec73a8c91264e4abca5d935ca55f51ec73a93271da2251c9578f0928f639d47688abb1a0e10f473d8f0f1966378c7ca94871a214abea1e8de69e133c24a3d8e75264e3b444a38c1918ca30546348c7b1d6a4abca1e944d1762379c61c918b2206454ca988b350f1e42ac2309399255236faa26d47b1cea4c9c784944d214e1cf476883d1128e3c3c683843d24d64abca1e8ae51762379c7178cb31bc6563419e8dc91e42)))) (q (q (ReplayFast.packedGroup 6 0x4abc6c98e68a0b751ec768926b1c3e4f148864eb79ada41441b48eb720b6150482b53c5813e4f12842c009255e42146c98e68a10b4abc3d3876b0c6e0ac464a90851d5232cc6cf924d1b2a3bfc1a28fa9183a3baa926d29928f63c3c7548cb31bc642145c38ed1157634243288f3d176604cc92693871df24bd2926cd0924d64434852865124993aa68428b87188a4abca3d82b10d26341c21e8e7b1da249ac6848c19181e379c85e85131d5246f46e487b90a3a23e4a3890a716d23a647ed936300ce47cc857867d0dfe3ba49c78f3d169646dca3d8ed104ca34243288d212376298c7a051bb9eb646ec72b93451a4a38ca8dbd1b7221e304a9c7d47b1da21f549358ce5271e4d148eb92caa8e33b2c9c79470a37b421485e85130c6e414a609cc132689349632d94f8a71f51ec70d8e571da22aec97a9363271d2da6a3d8ed105be341c21e8e7b24d6429c74c8fdb14722da46af8d251a4246f29bfcd9f196213549124bbba8f63b4455d8bbb24ee2e62842cc19182a51ec85592af1da22aec8428d8f26fe47c43af90bd26ea4c9c5db8db5216e4abc8428d8f18323054a3d90ab26fe47c46da8f0f0ebe378c85e9375264e10dc5db8c67056231ac90b90670642375c5c28ed11576341c9358fc32a4e49dc8fc942b1a9a46daa93cd07210a4abc63382b118d6363c60c8c1528f642ac9bf921720ce0c847e1843d2a4e3f6c8f8875f217a367c17b92251962375c9488ed10d8639ec9358ded1a12521ca388f3d1cae4a5c8dc8b95173644348d8890d213a3dec28e8e992782151ca944f7b8c6e413285bd0a728e250e493b8d4d23f14dfe9578d8f1b2e31ac6328d6b26fe42dc6cf90bca10b342484292af1a1219449358ded1b2a3deca798ef923713dee6848f3d25314216842947b1da22aec68486511ef6306460a90ab255e4dd485e92151832305485592af0c6e23f43498c0f29e60d146b590512aa2414a7bdd32724ee4c047198d10a10b3cf494c55279b2e4abc6358c652a4d4dd66cf82f726e948569358ded1a12194477c91b8a4ef51ec787821b122249daa79d47b1a1219447688abb24d63d148868ef921494a469488d4329e54a4660c8c152156365c957863711fa1a4c6358c65181e4a441a28d6b216e41446cf90bd26fe485411d9052a52351ec768873304ca49ac6f68d092522395c85291b9221a4c2c79e908524d637b49488e5723724294886930b28e2429c60c8c1528f642ac6cb82b1255e3b441328d07087a31ac6328c6723e21d7c85e8d9f216e35bc7ed921720ce0c847e1890d12723dea842ce491a92167c8179084a9e751ec7688abb24d637b4684865125323be479e91b9176653ca9bfc2b126c5485e95791f10ebe42f46cf87a70d26303c022921711f23ea28f8c2b10d264abc6358c67181e47c2948c2b10d264abc683843d1cf634243288c6b18ce303ca4394f9176638cc8f88c19182a51ec85592af1da22aec7878db523f61d7c6f190bd1222367c17b9375264d47c666a8d0b0642485a9bacca924494a96957947b1da22aec7878d090ca253e45d98d191c6647ec6da8133254a378a97dd47b1da21ccc132926b1bda46e48178fd2a6c74abc3af92a4a6cf362c99f52af9a22386c76592af1a0e10f473d8c6518d24d9c94f9363290e31ec97d937523e200243ca8e39252232ac26a91032212108c9bf5291a8f64abc9b3929f1a22341c21e8e7b26c6521c9ba91f1001238e459887951c363b2c85392911cea3b441e88f0f1a1219448d893a7196632a4a778de3235a3f6c7198d5b1a962a64968952ca6eb4bec6e59367253e51ec6888e1b1d964a4473a8d07087a39ec76882f710de379c9ba91b0a5f73444683843d1cf64d8ca439367253e4bec31b85331de647c4a0b8c7724114bee6888d07087a39eca3d9363290e4abc9b3929f1c363b2c85392911e1e3b4460c8c1525f6341ca3d8d111c363b2c8539367253e4abc826908f09d63f0c6e4843d1cf64d8ca4392911cea3b441e88beb0e2e379c7af8ca91ba2387419f94250c294bee6f18cb327564bf497d8de723da00243ca8e39220242649bf8c7726f64baa9b1d47b1cea3b4455d8f0f26c63e546f15363a8f634449488d090ca23b4455d936328f632cc6f38e751a9e344470d8ecb252234243288ee31da22aec683843d1cf649ac6f6939923622ecca5d8b991d12388a9b1d3011c654e66a3d8e751a9e4a4468486511dc63b4455d8bb31dde47f45cc8db52732363474492f4a7334d9c94f92af195651ec6598de71a22386c76590a7252239d47688d07087a31ac6338c0f27324dd49bd8dcb1fb64d8c97e908f209a426428982452a5d4e666888e1b1d964abc683843d1cf6306460a937f27320cfc12092e118ad4d8e9578c6b18ce18dc2998e39229a426465f8cd4a6cf51ec68892911cea34243288ee31da22aec683843d1cf649ac6f69367255e344470d8ecb1a0e10f473d9363236232ac68486511dc6454ca9a93631a22386c7658d07087a39ec8d892af1bbe002471c8f48aa6b54d48f681b71d124afa9b3d48719b6389c7448e22aa6b51ec7878de3255e344470d8ecb214e4a4473a8ed11a0e10f4684865100122cc471c93d11dd221b40b591ad2a6a38ca8d6d1751f92362c8d6515398f631946348f071876462c0048ddf21794d8ea3d8d111c363b2c85392af1cea) (q (ReplayFast.packedGroup 6 0x38e4a3d8f0f1952379c5f58de3059642527d3d26b1bda2dcc5bc8e22982b3aa46328c691872462a681cbe528f63b444a38ae51ff533ee6818cfaa6af4d5c67d536ba6d633ea9c5d38b19f53b867708cfaa4df49bc67d5271a4e233ea91bcea918ca31a491b4d69a55e51ec6c98c7b1d523b44132926b1bda31946348e690f2a35a494f8c15170a31147d38ecb19ca386c72b8e2318ea30545c2926b1bda51ec7d38ecb1c36395c7118d69253e4abc6c98e690f2a43f463d8ed10faa31ac632946d247e35ac7ae910516ce367c6d191df27bd51b67d38ecb1c36395c60a8c451ad24a7c935946d28724a8c97d8e4898eb4d1461b918b18ea48bc6948d6b28da50e49518fd31c913e9e60a8d69253e4abca3d8d931f4e39a43ca8d07087a39ec85391b122a63c1c5ab8bb11956379c7ed932707e623049bc4c159ad24a7c957947b1b263e9c7348dff0f2a341c21e8e7b1da249ac60c8c15215a2e1c66a917f1f4e30649578d931cd237fc60a90ad1a0e10f473d8d1d1d523d6437f8c3920f934768d88ecb255545fe9558ecb236245fc8528f5b2146443468e93451efa2d746f391b31962372ca074cd59f4e30649578d931cd237fc60a90ad1d523d64683843d1cf6335437f92991d9646c461c907c99ab4abc6c98e69183237fc60a90ad19aa42947ad90a3268a342c9578d931f4e39a4683843d1cf6429c87d91b09a173b2c94c4d699f4e341c21e8e7b1ad246c476592aa9ad335a463b8d0b255e364c7348dff13821e54a4f91090ace45b46228c7525f945b69578d931cd22cc47e487951ad231dca4f910926c6159c6ff89c122da3bcc1e28c7b18d630646328c15181e42b4a58851320a61ee447c8d7123e644148a38263060a43126b4cd0b255e364c7348dff0f2a31ec7548c1918ca3054634918b16ce35a4a0a90ad170e52c48bf91b31b9642126b4cc6918ca31ec754918b1a164abc6c98e690f2a35a46228c5d281e3d2a8d9d47b1da249ac6f690a51c46428c88691b32689342e7d38c7b1d52341c21e8e7b18ca31a46858c77255e364c73487951d5245f47ac8c19182a303ca988cf7220231d49a393fb0a3a3592685d18b187246c476592989f4f4abc6c98c7b1d5245f47ac8c1918ca30546348c0f1f4e39a43ca8d0b220230dc8c58c75245e35ac6fe93fb19ee14746b24dfda53e37f460c92af1b263e9c7348795182a342c8808c3718d2319463d8ea9231631d49178d6b22fa38e47ac8c0f195244241658fd69bfb37f49934d0b9f4e342caa48d0b1f4e4abc6c98e690f2a31145988c7b1d5246046358c6518ce31a40db86ff1d6a199c6628c772a6133168428cc51b3e53bc6b89104aa934a7c6fe9549264d33166ff89c10f2a43f4957910923ba33143dc9052a10b4abca0793ab221155269578ea922fa38e47ac8c0f0dfe54c483d8c772a923592685d2af1b263e9c7348dff13822cc473e91751f923bcc1e2879518f63aa48c08c6b18ca32546338c691a163e9c9578d931cd231ec7548c6518d230e4a58918b253e32ac6fe93269a1706dc37f8d0b0cce421416591091b3e32a4882932d068a30746765085a64e2edc8428ea9255e364c8c48c9519220d147ea907120563d446cf8cbf221137f65db8dfc9f4f4abc6c98e691de63aa47d38c7b2302324475a8e13188a06dc9329043188a34243288ee320b63a248525043a08632cc91082cb1ea9410e94f87951d524abc6c98db718f6462464a8c912212367c6549043264e46448384e139d523e9c7098eb5255e51ec6c98e691de61e548c08d090ca2306460a8c6718d23244880954f18b24abc6c98c7b18d631946cf91f5220a316ca074c599bce442438c856718b2488416586671b563be4a3d8ed10faa49ac6f690a52372428c88681151c324d1262ccc1928f6305488092af1b2631ec7548ed118d63194634918b18b244146a292931e3e4c9aaa7cc19255e364c7348795182a44047d3946d1d6a2cc473e8ea91b6e462464a8c91253e3d2c6598d9f05ee4e54993954f1cfa45d49578d931d52462464a8c910a3a23e48388eeb2059553e815919120e145fe68486511df13d2e60c92af1b2639a43ca8c15220237fc4e08c7b18ca31a488485671e964abc6c98e690f2a44242b38c19182a44046ff89c11de63aa48c0917f18ce31a46078c9118ea488416586672a9e478a7a5cf4b25fb3aa48c0917f18ce31a4607908f25fa267c8f186669f4f4abca3d8d9318f63b443ea926b1bda31ac6328e690f2a335485290a3268a2d7c5da8fa719aa429485193451d6a4abc6c98e691bfe27043ca8c7b1d5231147ad92651b864a7c1a28f7f221232f49c14fa7a57e46e46b5814f220a3fb46cf8f5d037a442494f93271e3e0d1463b8c7527f5335668486511df1342e9578d9318f631ac60c8c65192a305463382951dfe4d8c6858cd5220201047d38d6b2209421694f8dfd8d062f94a3d8ed1128e3c3c9fe8de31966379c1f98f6717a6401a87dd2af28f6364c7688d07087a1e5459890fb1bee3454a588dfd253d52c66ff89c10f2a4abc1a290530a2652c2754d2af00123aa46ca8e69210a34426fecdfd1fb6368c0b28eb6a10b421494f82b11a121944a3d8ee31da22aec683843d1cf649ac6f694871a324a94713827f1d12388a754d085253e0ac4683843d1cf649ac6888ea9290e344c9524ea98012) (ReplayFast.packedGroup 6 0x3a4c73a8cf102ca38ea9adcbe929fa477631387fea6d71fdca6b8b35001e3d6487e8d150c6e3e5c1a2824526d64774289908eaa9731a48df8ded2a962d8c8ad935b23ee260c7508d230d52434a8fbcc6926b653e48df8ded2a962d8c8ad8bb3157647ec9c391f717f2442c6a18d3921a63d6c750948101921fdc6b58fe5001e344468a8ce1297236bc5638e3321ba194404a8e7f1d0a39ea9adcc69237e37b48ad8abb26b631a4a7c91bf1bda552c5b1915b17662aec5b88d23279e3c6c8698c0518d246fc6f68c5f1a863534683910a980b47dc8648bb31aa62d8c695915b0232050c870535b9eb63a84a40930b26b6442c6028d6b186e372c90c8f591fc9301660288851a113016634915b15762ecc750898323ee350c7ad91bf2616442c6f694810fee35acaa59259180a36bc67088fd1eb23f92602d15b15762ecc4c191f71a9e350c3fb80c926b62d8c25c8c0521ba3c0c937809517ca262475a8fe508d6003c0058d1524f60d140b2805b1d063eea683c7f729ae1fdc2a58d06a8f740c4a078ce69a0f003c6648d1519c235b46888e9f1c6639fc3284d0998d22ecc8df8ded24b2456c55d8f5b1d425204985898326b6032488591f71ad61fdc6a18d4f1e0636bc67088fd1eb23f92781cc0521ba3c0c17a8287100d31966598de6a6a7456c4a3935298d331a46328d091a0e51ec328843d1da23c3c73d88551dc63aa471c8e551ad24abc9b19277264e339474492ab214a3e9c76590a3214e46c46338de71b3232cc66f8ca91bc63ba48c58c01180608949a28d07087a49aca3d8ea91ad24abc9b19277264e4aac76590a71c7239546338de719be3ba473d91b11a1219447718e891da21f549ff5345a68a30dc7ad8b752a9a1f2c546939c98cf51ec7548d69255e4d8c93b93271c723c3c5f58de30596319c64a8d090ca23b8c7548d69255e4d8c93b93271d12429472a82cb1a0e10f473d92ab1d9646c485390a319ca38e47ac8225053e42647748c632689325684a8c9519223954683843d1cf649aca3d8ea91ad24abc9b19277264e4aac76591b11da233946e88f0f17d6378c16590a71a1219447718e89214a346494f91891c7212e407a8ded1c463d6c985910d21323eac63b93bd1fb6516c51c8b632a5223947fe4c679caa35a4957936324ee4c9c1658d07087a39ec9358ea925563b2c8d88d090ca23b8c74490a521463e9c67291811bda319c6348b7116ea3cfc8dc93450dfe019c3334d699ad2341c21e8e7b1766521c68852af9caa35a475492af1a121944a3d8ee31a0e10f473d8ed124d637b46328c6918324c9c7448d1125564294a438ecb21464f5c85391b1221a3fbc9a292ad24da3424328947b1dc64abc60c93271d1242948518fef268a33946de8d111da22aec6b48d07087a39eca4393011c66363c93593d7221a39549558ecb01ea37b45b8935f23724a7c77f88e70dfe0e2c1a292c9091e3f248589109272a055c30692f712c637447c0526d9c463d6c17d8d97186e4a7c8c5834519524ef46f3937b1fb54ab672a8d07087a39ec935947b25563b2c8d88d691a22521c68486511dc63a247688abb1e1e37b49ad91fd23f6388c956813324da379a7f7cc19264e339472a8d07087a39ec935947b25563b2c8d88d691a22521c68486511dc63a2476887d51bda3fbc14f8e171c453396683843d1cf64abc75492ab1d9638e474c83fb19ca387260ccd090ca251ec7718ed1128e341c21e8e7b24d6306472a8d07087a39ec5618d0323623b2c9554c1998322f947f893631d124aac85293d71d96428c88690a71d323ba492b8ea91eb202cc1b7907aa4af4d1492b8b5f037a4fe260cce551a0e10f473d91b11d964aaa72acd691a0e10f473d8e55290e344272ace551d5238e49578d090ca251ec7718d07087a39ec7878ed11832303c5d98eb51e2649dc68c9327253e32ac7a383fb1d124aac6f190a51d962fac63590a31d32379c6a68d991c3e30546094f139a1219447718f131d124f5a789cd090ca251ec7718ed1157649ac74490a5221a3c4c5b8935b05f6387c94f4f13a8f63b4455d93011a1219446888e331dc63a2472a8ea923124abc9358ded192a324471191b91dfe3c4c8a689f526be4a7c7d592c91f0e42fc6c38cb11d914d7e5d9947b1da22aec787827f23fa47ec69d8d390266378c659935f1bcd4f5ea3d8ed1157636c47a292f527ad395672a8c75264d395672a947b1e1e4d2c5dd8c6b1bc54d8e6b48d07087a39eca438d109cab35a4683843d1cf62ecc72a4fefa8f63b4455d84db26b5387e957926b221a387c1a28feea697350c69d8d691a121944a3d8ee31da22aec683843d1cf63c3c9358ded1d12344485294871a9a351c8868e3318ea4c9c93b934b1bc632cc9b18de7231e2f8c87392371b964294851926b24ae2e3c9a28f5b187235ac90e5237a6b647ec711814317264eea9a5d2af1bb251ec7688abb24d637b4099934b23f6389c13f8e2298eb3aa471c8cab1c392eee6b48d07087a39eca3d8d11290e34243288ee31d123b4455d926b1bda49dc5dd91fd2602388c63a827f253d31aea3d8beb18d6379c61c923698d735a4684865128f63b8c7688abb1a0e10f473d926b1d123444852948721463f3c92b934498eb4abc68486511dc649ac6f68e891a2246e497a92c91c654ffe92b93fea827504c7a84ce59d52))) (q (ReplayFast.packedGroup 6 0x427a84dcc95213533f69358cfca3fb49ac8fe51fba4d647ea834d24320d1418e6019062a3f349ac8fc520f96ea0a0a824cb750ab130fe5ba87fe9bb74d146ed4f5fa3123d7a77acc951de940966019024a03f324480f501b992a406a6eecc951bb940668c49018a02b4ffc80a539da7fe404a808d3ff2021403e9ff900ea0174e748055009a53e4022803d29f200d400e6489002a003490c8004c4396ea11aa7ffd3ff1ffd3ff69ff8ffc9c5f4a7c7174ffba53e3fea726d29f1c993fb69218fec9fd34e747f44fe7a73a3f9a715d2431c55461664a8e7f1f823a7c7b78d270792339c5fc8dc49d5731a44cf893520a618dc7ec8c3504ba3aac8c28bcd1b7a35dc6b08c43187e4124907898b208d41264cf905304ba3aac31b8fd9126a421c82484e51d0a48cc0c38dd7027654a401a8d0f1d114de6561864d11364a7c9ce8e4d17c6339c5e18bc71fcd540e634950318d22f8c6738e6b2495540ea81821b19ce39ac925550398d2456c935930115e635dc5db8e6b2a063a2492586511a1e39749b48ce71cfe3ee49bc926b18d21d7c5db8dcb17264b8c5cc8f451a9e51a481883450276504c6e987c119a6267c9195379a84e439c9bc903125ce3a7c09d81c90f72172ca09d29f1ff63744a09904c972749ac8ad8b93171e47ec8fe81432775361e6c38caf1bc9361e7dc86511b0e42fc92c4d879f7219446c38c691dc637b474491be9b0f32b49b48d870ed23e447658895236231dc2b887011f8e334ca6c8935029237eca194d87a53e32b46738bb715ca3d9a85fcee31d113ef693593f92b0d32b66568de497033bfc5c04c05801230147de54bba2b63764a8e8c65004652ea9d8cc6922b62fa4a5d92e31a564ec27c3cc69194e441a860c2cb2181305648b91c298034a7c8038c011c99304e64a8d3b1a723bd270fcd95068a4ae2635cf3d2a2d3c4e8c48d5b09ce104480c4c0fa982456a853d0a71d954fe668c88851d492d7e6558e1d18ce0cfaa88cd7f2a2136066bc8d80a8b7516c74955158fee3f946b59515001d4e469359390a8331fdca0c4ecb9d96545aab2cc0322b62ed4a618d1f16b634ac6a892a7204a0c1cab29198a8a7490c8ad8d2316c243246958bbf0ff6434c5da900128a641a292bd0b119e9340e32b903a9c2f147495c4f8198d236547359280a6a34e7473d8cd3087a3de45e18bc726a142c673a8e92a59332546e28ef51ab649ba77fcc6916ee2df49284b8da312355c5c6535fa2b646249df86eb1a7e34e46f554319806347ca18526da53e3b72a1bd15b16b62a746919436a55b49ac2ab901c9fdf490c5de81bd1c51446661d8d6f22314d668ad935923614f5e9ce8cd31366402a60cd54d22b546e66d08779258d516ea2d8f0ea50b4a7c9425045993e328464e940f208a02048414f3f992a0b046e25529a2b62b9456190e2a8b731946f150cf97e2433a7d5c009036e47ba947cbbf251d399e6348e669c4731a47bc8ee31cca4c12a81caf31aee3b8c744540798d2456ca0395032a023e428c4c3d122b54a7e4a3915a9923290c8ad4c638d86456a64ac2df22b54e7642a915a96eb12e48ad53ff81ea456a935cabb22b54d16399915a980709948ad52438faa456a827cc3d187e413a6a0d2431a81462e63491bf1aee37b460f8f909b3345c473e902d238e220c042908298cf3bcc7574fa798725362852c173025e400c60491faa9c3118461d8e69192653843ca4c93996230ec2308c92a557364c7344d7798d235da672cc69220e327471a53279be2535a972cc691e9e002470351d197fa47428cccbbf176a1f54800906921a6228c870919925c949de63485cf0dca3a8267fcd2716b633faa27cc69237e37b4a2793639b2249ec75f854b257d4abe6c88e6898372ef45f28c1a9ad33f947cb92bea8c7251c3ea839128c5486e61d921a9cab31a4a1f92e2a95b31a48a7916b26da52b480e4ea998d2001473787a71e9e152c75f4ed182923eee35894329e0738cca43846729f134266228ef91a0f31a4695915b0faa3d6c8df8bbf16c237b47c894ff176a43844519068980b31a4656918ca1bb0524930897328654c76634931d08f637840048f592af936be65682f72469465e6068c0b001247dc66b8d7f2156377c85e8cad232d47de0048e68aa0f061c80a54db9d2633d26e0c3990d0e450a7f1c3732a114d6e75a8c5f0fee2d8c8ad84b926b633c48ee8bb117ce3f8c8ad84b91d6a33c46e094db0a96541c8ad84b91d6a33c43fb8dc1196647dc1a2837d2a3a13d475294d719522f343ce8207227239cc906909912e6450a8fbcf9711fa3d64abf54db9bce152ca8387f709ea3a945e694d729b61e741038f59227239cc31b9099183a25cc90691429fc733d46688fe3193a3e6c8da4e3b800a39bc6704f9b9f36535a8eed1dd08d533c65f2898908d554768ad8abb1e1e39d47ca8de2a6b73ad48ad8abb1b720f747f1935b087a3de475e8de52636378c72e8f95122239d48da8d95068a4ae29adcc5f0a96541c2d18e7b1d323b2ca8b4fe3a2b62aec67a8cd11d263c3c6f38cb3195a36946f18f95122239d48da8d950b063f8c8e59563159648940b28ccca6d7317c5c7827f170a34ac5b1915b1aa62ecc25c8abb17e62fac5f490e102864b9c873802304363ad49b58e8319ea10f49ad83dd19a23a4c78791b51bc6317c2a582cb2a3a) (q (ReplayFast.packedGroup 6 0x37948e58c9f0d9a510a5b6d3571e6237946b995811cd63a248e092811dc633bc38e91850ca13cde8ab8dd118f63a845798de51ae636847358e8925023b8c75786510f2a39fc7e08f3719fe4f2c74f8d6d2b0144ce572938497572ed45798e830ed24ab45ad933128a63a8493d8de51b422b947178f6729be40246e88ac317aa2eac7c0913317862f045b690031b92155ca10935ea2672ed45798e8316b64cc4a298ea124f62d145a18f79226642945798b5b1d064cc45a2945316862e0c2e38f7928b6448c868927b1bb2480469390f50f4a432287acd2716b634ac5da900113c6155c0a990f5062e35044179072a14b516c8528ea128623f047dc95750f2a4aaaa18c6511dc63a22852d35f0aae4292a10d42125554ab65ad89e320014d7e97f8e88a4f73a0c818927b20623a0c6d6935f120e280453f92ad1402241c579943109da2834583945b1ef22ddc5be8c911f823bf47dc52ada55a3eec7418af316b636ac7418af316b63d747e192ad15e650c4a298b5e9b573f047ae8c909f773ee47e392790ca232446698ee3170e052414c8fbb2a2e3a2479e8c6728754d7e57990311d0650c45ad933128a64d7c27688f7141a2c1c648945b1cfe3de45e28bc11b563f047e1901b1d3e3bf47dc93491762379483b8da919a62ebc30a92e8a6bf2bcc5ad8e832662514c7509031255a4d7c97f8e88a4f7305c3b4938b15ca1cf47174efd9f862d7e7508e6b1d124a045af92fea037349c6ad901a9b5739fc73d8af316b62ed467f8e9f1fda4e4c6d58cd3278e40566068c0b0822541c9e886b1202a3a1430a82411b762d5c70091010672421a9e3cfb90b464f1aa17cda9175d4d7e5799431255a3fd45ad9331192239fca298e6b2502319c19f935f285e3f0c7e09393172550be633833f285d4d7e5799431250239fc7dc959726be3a7c7e08d6d135a065477e8ea319d639a478b927a97274f446694fc3922e37927fad45316b64cc47fa8d911cd64a027facea11de23be2648c6511dc62bcca298e891d414cc643a9330a3a3348c8648bbf176a34ac63194870f3233fc233919921a641a4aca83e311464744870528f9aa63cf494754ad9956455c70e4d6195e601a47d78d60983740c4847d51d004631929d7c21b1222516a8f3d2ff2602343a822c6511a22545c71993671e7932863288ee31d114d669ac8eca993f327c6508c9d1ae631ec6c98e690f2a2cc46ff8ef322e239f44e0902d2056220c8228d93193a32847348b311cfa40ac816888318f6327c6868c0d078a44fc6b98795186600247ec8c8d068a0594a7491e71ae635ac9669581027644228f3d10108f63c9466091e722124ebca078c25003223bc845876f22054ebe6ca8e69036e3bf46338b311aea01d47e493af1dd600148165045a08a44247988cc12b02191ca7491d5210621bc8475199a332456a67fccff22b54a7e94f8c1aa8c7518c8ad4e559caa456a935d26b29593a1e8ad86c31a1e126477186511cfe39ec9e9843d1d0a3de45e18bc5250e08545978e86aa0f4ffca8351dd96ea4772678cb7519e14e1694f9384a00b3244802501da4d64072ac8cc952b214ece9d9915aa8ef3254a3b4b99a4d62e627fbcc691fed3bbe9358eeea68731a49a14f739ee6456aab6d29f2ad93d3e6348f4ea92352448ad53c5a78a456a79dd29f1e7540d681a915aa31346249ff8ff49e0b4ffc73d8dc911f21ee47428e9f030e3c12ac9d29f2b253b7694f8edca60349ac980556998d255a273ccc691cf1546e634951aa14f3f0c853516b98d245aa601cc692685453e634914ea84f509c8ad542d98d250b2750cc691d414b8e63492e2a80731a4a014f95a4d63e525b6cc9116d9389e9358e269c0b38148ad546998d251a29bdd37b22b54a6e64a929aa5634ac48ad5597992a565aa6fd29f29bd5536aa6915aab0f49acac3558da31256327c5cb751f1531569ff8c54a87b4a7ca1e54c1a982456aacad2432b29314e629915a9fe34a7c7f85245a4d64912a2bd45722b52dae6018b6aa9ff31a4a7f4e719ce23b2a995d32b22b55436921950ca99749aca6554cda48653329f5d24327d552fe92194bea727490c9c95077a48641daa80d50122b554a6a61915aa4a331a492853e7a4864f9a953d2a722b55036a06915aa8f351e48ad5387a4d64e1aa2ccb7528b14efe9df915aa6932dd49a45047a782456a9fed29f27f94c0e9359302a62b31a498a5313a626456a9f4d24327d14f869f0915aa663490c99853f5a7ea456a9e7d3cf22b54c166349304a61331a49845381a702456a864d0c922b550fea1f915a9fa332547e850d3a1a6456a760cec11d953ae675c90a69fb73f6c853525f992a2f045e28dc902ca497a747d26b1d1d3f3e9358fcea49731a49255279a3623b2a7e3cfc71d953c6e6348f1a96932d2493c510798d2441a7d6cc69192d438e871915aa1e343c48ad4d6198d235829a2d3451f593ba677490a698c73a647654ea398d23a8a8dfcc69237d470663491c0a50331a49404ccba312332a96acc0325a93d366018f4ca4b7324492d4f6f992a3dba9e3cb75278d439e873915aa1c343848ad52c3a5863b2a962cecb258a456a7aed2431eb938a69218e289bd746246f54f9fa3123e7a66dd26b19b53d9e94f8f669f0b4a7c7c24f9396ea3e4a6e2cc951b8933669a28cd89d8b3244762509f98c6) (ReplayFast.packedGroup 6 0x40b27fbcaf31ef246047418ae5158650f4673945b195a36947fb833d1ee635840348faf0012335c8554bdd982e2f749428c1697bb2f746768f7923023a0cab580091eb22edc5f08de515ca2d443ca8cad1ac63ee46b34b51a6d23a2477186511cfe3ee45a98cb31bca36845e68cd326f23f0428e91b922ae1b345a8821d01ce3e3c11d920b206d2d4628e91b91382414a5a9cc392551359e74486511dc53cee3ca8f7923023a0c6ec8bb117c651ec67384d51f7219447718e88a3032b0c2b8918117c6516c3128f3aa3032edc9fe900707e6516a676d031256f3de4561943d15ca516c76e95932b1a1a2419e8bad07f23dcc7cf90c9256d2f765e18bc5178234248188bdd1dc6194473f8ceb213e3a0a5eece8917c1427e73d93d31d0a007c06c8187213d33ae2b88cea9a132f846848de51f7230e45ee80091eb2364c6de8c7b183e53f2684c6511dc63a225eecd931cd133ae375938b203d53f69938caf28c12dd69428c169f0b2f945db8f85200e516c5ba94fca64f3684686531d981a302c6c892af184e1e5498e910097c335dc8df8af31bda2f84823910b1b224c9c92c8ceb206246fc6bb8af317c2411c8858f152806319c19f8e1ca64f305c9938f91184e4c7495f53279aee2bcc7158c191d4133ae8df8d7715e62f84823910b1bda33ac14f8f910fee4c9c9574ceb97c235dc20891bf15e6411c8858d910b463abc0048b311a2a30648088ceb1b92300a7ffc4110dd64fd47ff945b17ba28347af4be1a37e2f846bb8af31a3e34225f0d10b1b222f8495f81b723de1e546bb8af31eb6348c5b08ced206249642089181237e37b46bb8af31ace349c68f8b5316a2348c8858ceb1b22319c6138e69067e3e440048b31272649ec68a93431b9209149ce8eb91b761ac414c93d12865359e8df8ded1aee2bcc92c8c7b25e6359c8858d911cd200243ca8b311a2a52b46e484e70dd64d8c9e58c031d061fdc91892bf1eb63e44aa98f2516c24e4c0ab8eb8a95b46fc6b3910b1b2239a43ca925925e6329ca568f1f26d1460660b943d1dba339ca488cad2959342667690311a12359c60b4be199da40c46bb8af3170a3a845f08b851d4246fc6f68d7715e6442c6338e69184e0cfc0048b311f2234545ad8e2b19fe49ec6019393182e091475c8e9f27a249e25f0cd1f1aa211b47a64ceda37e37b46bb8d9319da2f846768c451b2635dc6d8943b1cd230dc0048f59183d2f868858e69184e00245988f911a2a49ec1a28c0299db364c6bb8af3237e4afc7ad8b611a4643246dc87991bca3684716910b1a12305ca019269994e49a2716cde51b4251fc6c981b723de2cc473e9175237e37b46bb931d1e4a3e4493d83451c5a144c9e58ceca95b49649798e5d1e1e35dc5798cb31b4a378c19e8f5f141a3a0c6d794ef1ac652b26b3d25925e6329c6bb8af31aa211b48128f4d24ee3a8478d8b61013e432474183c9232e3d6471c940d213249e41658e9f1ace4da2684cd7715e6411c68f92591ef22b0c68492591b2635dc5798f7917c22fcc5f193690ace42a40048f5923024da45db91bf1bda35dc5728e4d26f20e447c8940d2316535c44a927918de308c7a98cd297c3339ca2d8cad086e3cec7418e690f2a53bca0782f709aa52b2684d03108da5634a1e945aa95b3d6c93c8b611d3e0f24864540da37e37b47c88c392315532e69394caa88749cc3dc851d1b42500c79891ab26d1532e2508dc4a807160c6f2531396b634ac0de8be526253be65798b5b1a8636546c98ef91a862bcc5ad94032996510ca0654039b264bfc6a18af3176a545c74494031e7a347c9f592771d424a9ca948fc11bca52b47dc4ef9982e3be477894cb2886503277cd27b1b9e2bcc5ad8bb51b5a3be48df943b221631146848d1f2a0249dc81292a71eb62f945f18be121a6250caac544388ce196c7c0527b95e63a0c93d94431756364c77894532a192eae5d58de4aa1b54349218e0aaa1b3be47504baba4f62eac60b950d288632ac5798da10b0652b45b6833f0c2a269c8e391711cfa0214816902b11063444a8b908318ce521c79e8e9f19fe3f025b6c58319563872a21ce832386155c579924518a649ec5ad8bb51cd6510c7718d0f0ca20e54a2992810e7e400473f890714fe3f04669915702921c740ca926116d9510e744945327d12db6464903aa3872df48e153e9a4b23a848e1ce5d1a32389aa86d50d1d06470c1c48fb90ca23b8c5798b5b27d2514c7448ea0a38754347dc86511dc639945d58c1724f63a0c5798b5b176a4cc4a2992ad1d424a0472b8e1b23862bcc5ad8bb50aae40028e1cf3d18ce30bc6f2550d9d0654345da8af31d0628049568b5b26623ad4a1b8bab182e49ec8e18b6d18ce30bc6f24b6d9cd64a028e1caf31d062804a1b8b5b26623a8497f8e88985f00141188da10b06329c61791c29feb05949b08de4a95b160caba861529592eae5798e831baa2eac9fc8ff50ed2514c5ad933125fe3a247504ff59d062eac5798bb50ed24ab46ea93f91fea514c5ad933124f63cdc93d8b6d1b4237925b6cc7b1d062eac1f9857f28b63de45798bb50ed24ab46ea93f91fea2d6c99894531d4249eca108dc91cd21e545988e7d16da50846e48e691de62f1c5e08bc5195a489ca21846101323e2c93c8e9f1bba36e48e18de4a88732b47348ef3244e00243ca90fd2842))))) (q (q (q (ReplayFast.packedGroup 6 0x441c9a986870aee46746578c2b158e40a490990391afe471c00c908b23ca43128cecebf228640a454488a51fb93ab66318ead1d6646fc6f68d7718563f843668bcd16913ab69f79511258e441a9a2d0871b7d483e9f78ebf220e29bc6e09352a7eb4afc6cb8c371aee3f9459a8207237e54546b58ded1b2a4fd463695811b422f345a453f5a57e365c8df8ded26a62f345a451819ef2305c8c08e82a5871dbc8a481e1220e4d4e6b98caf18f133c6a2d8cf4a0333a0c9f48f3d2a2d3a966bb8fe51d6a081c7398db11b5a46fc9f89259021e0bdc752843d26d20b2c84a90991f863c546314ea59aee4b1457951179aee2bcc5b18dcb24b2445c7528bb7203233c49a9843d021e4b0a752cd7715e62d8c6e59259236a3a947bc843d27ea043c17b92c31bce2fa48ee51179aee2bcc5b18dcb1b5a496488b9259203210f45f28bb71aee2bcc6e58b43241e42c4a13934528b5483e9078ead069a14948ce938b24b2406421e8d7715e6043c17b8fdb2586349c94d8ee1268a2fc29c5ccf50d064e2c8048bd3200d483e5f28b63241e30fc34192c32aaa33d288bd1b51d4a3de473a843d27ea373c08782f71fb64b0c6f38d271fa2445c29b807328b14fd67528e75236a33d49fa959701323f6a9a2cf951e7a545a80ccbb71b963de4818942719ce516c17b8689086e537c741535393124d4c7f883a12716495a7afcac7214d42068408c8d1ba204aa602cf792062339c7e19427236934364c493529d17500c7454db3a90e34429fad1b51d4a33d473a93f51bcd4a2e78d91bf221634449859486a8df195ca378fa6a307353c6354ceb99d62f847358e891dc6194473f918315e6492c7bc8bc91bca51fc6c58d0f251633ac8c18af317923794a3f8d8b17c23a2477186511b2636ca945d0312516352e2088d4a9b17329c63d8d8b267e1e546868c052212326c78e4d4b9a96126401a8f5f20322fdc699934528b5460e8c18bcb1bc9460e5f08e89230634e49df8ceb1bca329c8c48d431dc6194473f8dbd1f7231547dc8ceb1bca36cc9938b6c98ab40c46a58d0f267e00243ca8e3927a2334c62a94af194146266a18ee30ca239fc6758dc91bca4a2c95c9030a3072f847448ee30ca239fc8c18d9320624a2c5f08e891dc619448c48fb92306362c6878d932062364473f8e7b1cd633ac2088499006a40647898f5f1a6634fc6ab8e9f268a376ca2d81c91ef23a1c8718b81250e3a0c326902519a60ea414c9014a3132f8474491831b2640c477186511cfe4a2c8c45183a3062f2c6f2518397c23a2477186511cfe33ac8c18d0f1b6640c4208928b093240646998b9317c23a2477186511cfe460c6d99031251646225c9cfb9006a376c6da81c923de438c004864d1c722e4a6d9cceb1bca329c6b9947f1b7a31eca018da11b663c749b48ff721ee56048e392351fc6273c6ce4db39bca3684a018ca71ae631ec7dc8f1d16da4da430a8e391b6630ccac08fab187a3eda7fbc9090b5640ac81688831dd53f8e7f191c6a307460c6758de5194e2f847448ee30ca239fc9458ff717c23a2477186511cfe4a2c8c44ff79f724cfc00487951c724f446698c5509f632828c1d0311bca33aca01933f1de6460a993c33f1de64cfa650cf1f1d06358c9b451898b4610449df8d3f23114a2e73d8dbd2515460e653833f1c3933ae5f08e89182e33ac8c18d932062362c7bc8ac31b7a3b8c6878651093239fc73d8f852517007c3758e8525163a0a7c2cf5f2b1a1dd4a2d51839cd2460c7c28be11bca32bc7dc8ca0a3071e546758c1718f6460c9938c1719d63de47c291811d063fdc5618be11b7a3a24771865129c23ee2993cbc91bca51fc6b98c33220230349938c05206250f467354e19bfe27043ca8bb71bca358c572936919ce144c5f1943d20a63fec8188dc90f7246128c1c00923061e546758c171ef23e148c08e8317c236f47448ee30ca23ee461d886f16ae53847b68d9b193e30c27c2cff719d63de460b8ac310322d8c2d18eb51f09413e8279343220131266248c4f189a33727fbcceb182e37947fb8de515e6305c6de8c7b1b42311ca308caf1a1a39a2623cca117c13fde7fb903098934db46248c4719b933ae6758c991b2640c46c88d8b17da2fbca2d8be11cd63a1c7444c9999d6326460b927517c2388c5de8ac307223d3c5798b5b1fda15f47268bb11bca33fc734800916fa2ddc5e28bc31b7a39ec74f909f27a636a49388e85193e541c8e583ef1e6d388e73f86511dc63a2293acf911cd63bfa984ce6b24953d3e734800917da2fbca2d8f4f261249d47118651178a2f0c7348dbd18f63794a7e909f206133ae6758e6b1dfd33ae60b8e8317862f046758d9317da2fbca2d8c991b7a31ec7c8927b18be520471186511cd253f46f24c99982e32645e18bc1175a2f7464c8eff182e2dd47328ee30ca239fc5e28bc31a12427c8184bad9d0633ac5ba8d0899d733ac8184c9997ba305c5618f791bca32649428c16993332645d68f7923023a0c5728bb715862f8463d8d931b4255ac00483c51e763d648c38fd91c9a226c9728c0b181a225460f94d7187230dc612927924924514a008cd2a5cb4b9468693091cce32bc84b4bada06250f4a2d8edd2b265634344833d175a3e7ca484c9995ca2b0c63d8af31fee40c46c98da12ad600245988d0d1ac239f464c8f731bae) (q (ReplayFast.packedGroup 6 0x54a475054379aee2bcc5b1943714024cc475054cda37e442ca66930b1e354a3e23384db1d414a2e73f86511aee2bcc9458c451eb62d84691928f24da3c646e494c11a22521c86493011aee2bcc6228f5b1a4646fc13f92d529f236cc88553019d0633d421e8e7f0ca235dc57994cd25be38cc9808e93211e059438e8fdb0792318a6d9d2df1c65423e84790b0a98346fc6f68f911a22521ca60928b188a3d6c8df948708ce49b46bb8af328a633d46d9910b1e322d8473f91d10e3a51e48c190b09e3335dc579928b188a3d6c5b091bf1bda3c64631907f251e4a2c78c8c631cfe35dc75a939716d63cf4a8b507f9f2230648e88d109e3349b49478d77251639fc78c865720fe345c8df910b1aee2bcc6228f5b1a462d845c38bb325ea53346a692bd23fa3f3c67a84ed1a3249bc77b8f329a2f3cf4a8b507f8cae13d47cb8d1720fd3c668df8ded1aee3e446d9910b032a35dc579928b188a3d6c8df8ded1f2249b49478e7f28a633d494e8e931e323bdc8c18e749e3335dc579928b188a3d6c5b08d11290e119ca3c526da51e35dc945847b24da152c78c8195118650d41c389f5231e464c9f78f031b1a0e2c1ca914720ca51cc28992111dee3eb2781d1bf1bda4a2c9368d77251e3c6446193971f2231147ad8e7f0ca23c0c6884f19a51649b46bb854b1e3211ec9478c451eb639fc32891bf1bda344489d928b188a35dc5798f5b16c23c64947926d1a2246fc6f692df23a23e4289dcf031f2230e43fb9397281a0d141be82450f3a2cd400782071eb244ec87b8e091a2a36048a08c8d15fa366c8a180c11b7e3b3c70680312a724be28a0d141220e484c6578d6326a64be496185770a26430aa9cc067228d49b678c928b1cfe49b48df8ded221636cc7c8928f1aee195ca9c91bf1bda442c6d98f911aee2bcc59a928f1b7a46fc885928b188a3d6c6918b8724b23444a438bb325ea53346a69387204a3de46da94831ce149b66318b6b1e7a545a5b5d1bf221631147ad8b871aee2bcc5b58bb325ea100c9c34db39aee2bcc6298db29e3339fc78c8f3d2a2d3c669458c451eb64a3c6bb8af3237e37b478c8c451eb646fc6f68d7715e649b46228f5b1aee5534579526d98c649b428e8d7715e631147ad8d2316c22e1c27a865720fe546c0078d151f2e4bd48698dcb209949b66078f909e3353047c88f192a9a318a9c0c43d1d0a40c420895069e3330e46bb84f515e631147ad8d2316c22e1c8df92590cae41fc78c879d166a003c89e8df71a2a390ca1a910b25ea434c9e79381041e3f6c21e8f79206249b48da8fc31f3953066bb8af325163114a608f5aa51f35dc579928b188a3d6c93c928f2a9a318a947d279251639fc9478e051aee46fc6f6928b188a3d6c93c8af3251e442ca948f910cae11ec5c3925929ae1e7489d8e0124925354688948725ea5334aa58f79297538166228f5b237e442c9e28cf5299a3cf4a8b54bb887a3ba2a66d1bf221635dc5798c451eb6348c5b08b871a9a4bd45d992bd1f9e516a947cd77251611ec93c8e7f188a4a3c8df8ded15e6152c0ca94cd118650d447e81b113ea34547ac8e39230e3f649f792492976365473c94d51f22381483b93131dd246d421e940325ee43047c38fdea9774a2ca668d77286a23f48c3924908f63f647ac81b124f231147ad8e7929aa38148588d112976521a702d1bf1bda3e4493c92591ef210f483b8ee8a9ab055ca6a54cda4f24a2c73f8651237e37b4a6692791cfe4a2c6228f5b1aee2bcca8b94c11e7953367c894cd1aee06546228f5b15e638147418cf5087a33246bb8af3188a3d6c70281950a9611ec8df8ded24b24c04a7c8b8f297642c438e8f9713ea39bc86e8ee926d64d6a664d4d7199238cc68854cd9e7a545aa5dd4bb1d254a2e73f8f1b251635dc8df8ded1f222bcca8b94cd1e79365e8c191bf1bda3e446cb901d89b640747e7921f8046516a6cbcf3d2a2d4a2e95f928b1ad636c46cb8d77181a46fc6d68c371fca4fc4a8a879d166a003c1038f591b96487c68a91731ce64fd494592bf1aee3f940078e7d1a2a2cd487e879d226e398c6068f592a2a487c6d88dad237e4fc444a87f71ad6365c6f68eb5222e3654670922b185205941a291df1966367c8f58edf220a2d2463686671946329288bceb525164afc6bb8fe5040e39cc6d88dad237e4fc46e58dfb0f3a22543fb8c371b2e3c6c5b88e7f222e3a9480c843d1ebe39fc78d92bf251635dc3fb88951b6236b48df93f11d6a445c75295150ca2460c68894871c662ecc5cc8f95248a008c6784f5fa16233d47af8af316c62f9c1ee8c4323ba12047748ed118c53d7e7958d73194e31e49748ee9019217c417a89b3201636ec1b38f5f1b814fd693c846110de297496193f51d5a44fc8a48bf52586380489d8e631aee22543fb8af324b2301421e8fdb1a4e483c6158c29158e429c9208c2b1ae61b3464d946f0bc25602920d241259238242f089ed220a31b46398667134a331c9a252c9a8de36e49648579140e495a89fd08119564262756cd77257e3f943ce87f7112a2cd40078d1527ea081c7568dbd257e365c61b8d771fca1e7459a82071b6236b48df93f108c24b0c52e886f1ce6003c8b88d151b9637eca8a88950fee35ac579925922922fd489f94a5230210f47ed83c91a4e4b2427385d524ad44fe8a0913f1c02) (ReplayFast.packedGroup 6 0x3d865da9259251639ec21e8f7923063d84a8b54579e324a2c6c18fc124b239ec21e8f79237e37b46bb8af3257e3d6c5b094571aee2bcc7ad8d23257e11ec2a58f192516496473d843d1ef246fc6f693971e324a2c6c18fc124b239ec21e8f791cba412c6e48345048a42c474f91831ab6545c8478deaa0974a2c7ad92bf1aee11ec2a58e7b087a2bcc82592bf1aee3d6c2a58f192516360c7e08d151d7e30949458d7715e63d6c5b08bb5257e055c66988b320d24a3c6354c259aee2bcc5b08d23219236e4612847b230e372c869928f1e7a545a825c0d70b32097482584d526d2019caa0504ba0962dfc0ab8dbe96ff348c5b08b7f21914e5e7c887f7272e54ec6e48345048a2cd400790b11d3e34546ad95111e7e003c8b98db91bca32bc620908123913cfe79f8ef519ce372ca8454579d0649ec7c8939728ae336c79e9516a8af42c40b28e9f28ae09fc79e9516a11f423c79e5187a09618dc299917b230e3f648358ecf10fe4d126c1ce7b087a35dc5798d831b62496473d843d1ef246fc6f68d7715e633b45c28ea1187635ac92c8e7b087a3de48df8ded1aee2bcc437905d245e0cfc59a8fe51f222d6c9c98e2b19a64f448da4ceda30249ec7c893f10fee3a2c6e58a5d21623a7c2738d5b1a4e0f2477a4d83a57e3d6c5b08d8319da33fc9c98e9f19a635b42e5824502ae53ac6f24ced9aee11ec2a592591ef246fc6f68f910fee4e5ca9d8345001e081c6768d151ce646d4a888f47188255a465c4d839aee11ec2a59259087a46fc6f6918124f632ac7c887f71872360c71b8b35001e081c68a8e731b02440c3b790989e334a2c73d843d1e3237927b0d01d1e792f468df8ded1f2235dc579910b287654046228bd11a0d565e74195971d3d3d9e7b3945a9e333c6492c928b1cf610f47bc8d771ec236ec8588da11a5e3fa478c8d77251639ec21e8f6124b23de46b78dbb216236846978657166a003caba8d151f7240e4a668c6aa07335ac6ca871d207134be62291bf1bda35dc7c8943b24f63be40ca8d6b118640e4697902a9b772e147508c4524b239ec21e8f79237e37b46bb8dbb170a3a8492c8e7b087a3de46bb8ae5287a516c6738edd14f20cf4344958d1b4a43c47c7942b22b53e3e6e48dcd0a1a1fbc7428e8319a622ac17b8f8f0532412c31b91871fb249248444dbba36a329c6dd8bf326d20b2c7ef833f134e39bc6fd8eb31fd23e44a1d927b032a534c46191cc9b773de4a2d8ce714f2189419e8dbb1b4a329c6d786151f1936ee74186d9141a43c27f4cc3729b13d866b78f19170a3a8492c928b1cf610f47bc8779122e32747b090b1236a2b94a1e945b19ce3b7453c833d0d12563423090f11b9238d46e6850d0f9a412c7414d6f9e3249649458e7b087a3de46b78d77287e2bca6b7ce9f1ade37443bc8917216246d4a1e8fe89adf29346b78d771cf610f45c28ea11b7631148df8ded298e29346bb8657186e3f842548dfb29b1531e7c8943b24f606540878fe11d2e531a7f4cbe52b26516a6ddce7b1b7605244558cd31d0a03244d980951fd2189c8054f19a4b24a2c73d843d1ef23d6c8df8ded1aee4afc78c8f5917963e4474b927b258e230c0ca8af31a462d84907903d1b724322907d259251639ec21e8f79237e37b46bb92bf1e323d645e58f911d2e49ec96388c3032a483c1c394d50d9a46e4ab654d5a4b24a2c73d843d1ef246fc6f68d77257e3c647ac8bcb1f223a5c93d92c71186152c0ca920f13ea3f648c38e5d1e1e492423d94d51ec2334c81d88b31b7622ac9eb8e851b9a29648a380671bc540f67b5903d122e05248da80b519a555b67b5903d2162374448b8149236a334cab68edc9797195c27a907a9e334afc92c928b1cf610f47bc91bf1bda35dc47e8f1911fa4afc7ad8bcb24b24a2c73d843d1ef246fc6f68d7715e649b4a1a910b173e42c4a7f9259251639ec21e8f79257e49b45cf90b113260b9c47e8d770cae39e40078eb32662374448b8f61236a390c9588e9ea6634afc9368e79001e3acc6bb86571c1243e44c982e715e63d6c691928b1cf610f492c9331195e1b3461c950f1c863dac7f08ce71d3e37240a482c11b8a36fc00589a4a6634afc9368e79040e39cc92c928b1cf610f47bc8b9f21623444a8b933117e650f49b491b505964252a7fcf9129fe5594a804f19966a0d2c907927b1f22195c27a907aa41f4afc6bb9435258e195c27a907aa58f46fc8858d7715e63d6c5e58ded1f2253fca808db92aca42c43bc851d1ed52e7e3d3876b0c6e32346d087790a3a3d448158d8f20a6144c3068eeaa4db35dc5798f5b1a462d8495f9259251639ec21e91bf1bda3a0c93d8f911cf237ec93691bf1bda35dc9458e7b087a3d6c93d8f9111fa3a0c32b92bf1cf2081c3ce84f524b23de4579854b1d7e3604a8889ad0e3a42c466d8d112a2e2e7c61c920f258d49b6885809f2766434c6738dcb195a3694913530ba4f63e42998d259251639ec21e8f791aee2bcca2d8ce71f2a32b4a178b9e9ec337443bc8917216246d4a1e951728b63e54ac98f3d17ca3ee2958d2591ef246fc6bb92b128b61a24ac68ccb12ea442ca1a8e82a98f36a452694c6a80f35dc57990471a3e36c469591bf1bda3e44a1d940716b64fac93b8cff2b2a31143cc8ea121a646646838f6104154e165db8ae5270954a66bb8af327d6))) (q (ReplayFast.packedGroup 6 0x13543d74c93966a41f28fbd3690ace37c299cd339182236b46f8940d0ace06dc7ac9369257e47dc6bf8c92a6733e445ad950124f6442c7398f5b1ad630ec43793dea86f0454a1b4df1982247b46f8940ca83330e46bb889518221fdca0c957f2672159c59a92bf259a4da2618cc1124b235dc8df927724f6442c6c88e690f2a30c46088d911cd22cc468a8d7718ce14cc8fb8af3068a4d0c829944f257e31840ca8e2d20a235b47604c319bca32bc6b18c30a7d346fc6f693e91f2235dc5798b631fde4c4c5df8ea0a7d346fc9f4910b18224c746bb53e9a37e37b493b8f91299b30446bb8af317c249647bc943f1bca22547b38e83232e3d6483e94d718ee30dc32b8c21257e318c0db941f1d3e1e541e294ef228e4a2e28993689e33535c6bb4c1198223c6492c928b1cf610f47bc94cd27d23f0479e9516a7d34a2c73d843d27d23a0c92c8f79182253346bb8af3237e442c68f8ded208e4adc8df8c11221635dc5799047251639ec21e93e91d0649647bc94cd1bda501c9538f9124fe3a7c3dc8f0b1872508c9de92be9e173c2ca8b52b7a16211b46a892b71bca3d3495391b51e363e4427a95171e7a3ee4620953aa4ff35dc5798d1f11020f247a690c916c23a82953cd7715e6347c93b8bb5254d501e9458e7b087a4fa47419259237e30448858d7715e6411c7bc94cd1bda350ca0391bf1822442c6a48d43251639ec21e93e91d0649646bb8af3208e3de4a668dad24fe32346d09045237e30448858d491a864a2c73d843d27d23a0c92c8f79299a3bc495c8d11288638ca822d1b515863c1482295171e7a3ee4a11940d257e2cd44378ce4a08b36b481587a7000a3d647799045281a3ee293fd28b1cf6379421e54079f22501c67f92771e7a379474f95951f7246d4a01927ea7d349649458e7b087a3de460894cd237e442c78c8dcf27d2545c79e8fc11f72299c8c08e8b1a8635448588de5280632ac6d08b6d257218546cc89a69d1735dc5798d1f204a3d34a1bc09f1d414fa692c928b1cf610f47bc8c11299a46fc8858f191aee2bcc8238fc11e7a545aabfc89520f130469458e7b087a49649798f79182242c46d08d95179a55fc74193e91e3246fc6f68d77286e3e443fb8f67236a329ca018e8b1ad233a46178d6d1ad62fd48a68e6f29d24afc99b8ff69ad335dc3fb928b1cf610f492c92f31ef230448588da11b2a2f3478c91bf1bda375465394031d1635a46748c2f02ca2fd473794e929723fda7b3c683176e2b947b38be50d064ff2608d28b27d239ec21e957f1d0649646088f7928b63c646c18fc11f2a31aaabfd28b1cf610f492c8f7927d246fc6f6957f1f223c646c18fc11aee2bcc5dc8c0f251e46fc6f6957f1f224fa40de904e981f46d4a8b8f3d181e3a846cb8ea921612ee65dc8f3d2a2d4a3e9458e7b087a49647bc91bf1bda55fc7c88f19251e42c4aab8bb91e32360c7e08d7715e64fa492c928b1cf610f47bc91832aae303c80e8ea09ce7348c864528fa4b24a2c73d843d1ef24a3c8da8ea9a4b24bcc9399464a51f4fa48df8ded2afe3e4478c8d831f8235dc5798b63177a06f48009517251e3cf2abfd28b1cf610f49f492591ef255fc8da8de517ca35dc3fb8c0b1d5239cc4c48cd3063241ec59a800f1eb2345431b8bb715ca3fec7cb8f7917e650f492993689f2f516c67386891b4a36bc85892bf068a3e5a929c99f24a642c2739d28b1cf610f49f492591ef255fc9c291b4a09f4fa45f28f191b063f049458e7b087a49647bc90071802516c10d8f3d2a2d3aa66e8873d216236546d0834520561e9c00285ab1d5239bc827557f979235dcabf8f590c6e081c739879d2272003c9458e7b087a1fdc78c8de528fe329c84c8c1d1aee1fdc6538f9b193655fc1038e7321322cd46d782cb26d1307695f854b09ea3074974920d12e645e26c1d3e924b24a2c73d843d1ef246fc6f68d7715e6168c6c18f911ffe4a2c73d843d27d246fc6f68d831f2237946bb925915e63de4995928527d14cae8da8d6902ca3a7c693932a9fff42c47ff8e831fca39ec21e92591ef235dc57985a321623ffc7418de51e2a37241228dc71d3e4e0469394cb1fa2339c6e594790fee55fc7cd8dfb1936489aa3cc81923693f96abf800f1a2a3e5c7f292be9fff12047ff4d699aee4d843d380051eb239bc6b44d83a7d235dc5798b6318320a7c7508bb51c514fa68df8ded27d23e446bb928b1cf610f493d8f191b063f1c5798b5b1f7249647bc8de52a2e3cf4947959528f246d48c18e1f21614fa678c8d831f8e4a2c6bb87f7112a4fa47f292bf2aaa09147cb88fd1eb241eaaaacd7715e64a2c78c8d831f8e4fa47f28f5b1a462d8474f83c921913f966d68d77112a1fdc6d892591cf610f47bc8af3237e3f949f89555001e372c17b8e9f1a2a339c69383c91b8a3724273922b1b2a42c29f4d28b1b063ee473d843d1d064fa492c928b1cf610f478c8d831f8e46047418d770fee3ee47bc8c450a963d6c66d8d7715e6348c5b083c92191336e74f8cdb1ada365471d8ff499b742c466d8f3d2a2d4fa678d91c31e7a545aa2bcccd2729360e78c928b1b063f0492c8e7b087a3de48df8ded1aee515c5c28d6b18763a849f4886f243648bc90c8d15166a3f947c88f6121620d1477c9342a7d3515c5c28f192516360c7e08e7b087a3a0c9f48f3d2a2d) (q (ReplayFast.packedGroup 6 0x46fc8858c27182235dc5798c2118f246d48588d931cd200247ac8e39245e2efc63b93eb0cae4d6470e8e7b280610f293bcf9124ee54045da952921a6514c80090691a0e2f444598bfd239e1cc4105863d19fe466263cd2591ef210f473d8c37257e46fc8858d7715e64fac63c865726b130866bb8c37257e13d460891bf22162bcc61091bf221635440518e8a98434fac32b8c21287648bc9ac81b71cf610f45f08e831f8e517ca1f8795078a307c74f914718ee53bc9454c799aee50ec917cc39183d50ee60882071bfe06dc68053eb9aee30dc95f8c1129ae081c6ff81b71a0130de8df8ded186e2e147508d7715e646fc9f5910a986f3e4461b8c11287630dc6bb8d7d183e30dc59a8c79245d50ee73480091eb22efe60f8d76984f35dc6138bbf188a50ec60892c7087a39ec6bb8af3237e37b46138f91177e2e147508e2b18c606549898e2929162fac5de8bf91d5e2cc468a93632072230ca134bbd97c62bcc5ad8d2b177a35548708e7b201235ac61d9377245e3f6c6e58d5f21cd402693c832b2011522e7149313258e10f473d91bf1bda309c7c88bbf291638a4963843d1cf635dc57991bf1bda309c7c88bbf170a3a847158c63032a30447578b311a2a4d8c81c88c319ea42c4344945aa917522c963843d1cf635dc57991bf1bda309c7c88bbf170a3a847158c63032a30446c894cf118649e4a278ff1253e23f47748dd11d2e052481d548b99ea516c5fa948b259a4422a45cbbd24f210dc5f29009837a4022714cbbf170a3a848df8ded184e3e445de8d7715e62d6c3b48e28a62730446c887951cd12efe7ad8bbf237e37b46138f91258e10f473d8d7715e64c4c95f8d7715e646fc6f68c271f222d6c963843d1cf63044a458d7715e63d6c69192bf237e37b46138f91177a2d6c963843d1cf630446d892772a024ab45e88d072b2a434c834956517622f8c6318dcb11663ba40db91ed0f2a3b84a0791091bce2a4ca6d8c690a3a48cc82985f30c6e27048dc918ca46731a428e9053246627040f091b9192d3b868588ee119ea358c795548ba21636442a58de11e4a2cc468a948b18c633fc9c983911fb63ba46b6833920a2429c6e48ac32a0d4c4e9899278a9174afc6088de1166234548df8ded184e3e446bb8af31eb6514c9638195286a522c67a8dc90e3a2b7485890a70e7a03647c24c279aee309c32b8c1124324afc0db94d7040e37fc6804c279aee2bcc90c8f5b16c24afc8df8c272216347c60892c7087a39ec73f865118c64d6461c90c91a2236e41e48fdb2afe35dc5799047087a39ec73f865118463f2c6bb8c39112a00247ac907caaff55fc68282071c6637fc6a48fcb9f9630440db843d1cf639fc3288d771c0e4e7c6c98e3320c60fbc23690a72162520c67a506395e6347c8318b2f214e520c67a8d4b21613f2e5338e8a984735dc6108c23187230440db88951a8635247038e3316620f147e58fc9228e3efc6608d7525f21b7c6d38cb127e6369c6588f6d27414fce7b682e713264fca90ccd7715e646fc613910b112a4b1c21e8e7b2432195c631935924fe30446a18c371aee225473480091eb241f293fcc3724fe3f6c88c8f5920f9486661b8c111aee55fc1038f591bfe48646bb8c3718f255fa90cd2191afa39a263cc2071bfe2cd461b8c1118f639a48f68ddf1af615dc8848cbd18f1509e67a90b1284e516a613cd77182236446138d770fee304495f8de100123d6478c52c7982246fc6bb92c722164c748df8ded1f222ef46bb8af316b630448df92c722164fa45f090010ed202d474193e71e2e3c6c6318f2502ae334a963d3e924b230448df8ded1aee2bcc6d88d1f258e507c60893c51d064b1c6d6940d040e37fc7348d431be235dc5798d1f27d240946e481b71e864afaa0fcf9116b654045e8943b27ce3794622941f1d4232bc683879521a655945f18dcb28f54f1692c8f79182246fc6f68d7715e64ab47c893c51a86364c74580a321614f169638c39182235dc73480091eb2225483e52ad977a1da495652c7a37e37b46bb92c724f63e4474193c5299a30dc6088d77112a2f8463d8fc71b0e195c83c8b35040e37fc8f68e690aee53b29e2cd77258e3a0c5798d1f27d2304492c92bf1eb606dc6808b61278a434c1a093b30f2a49e46c38dcb1d3e3dd467352c79b6230445f092591ef246fc6f68d77258e3b2c6088c311aed3b2e6088d7727d22f8476593ab186e55fc32b94cd1f8d4eae6088d7715e6347c95f8f5b16c2434c6e593aa9d97517c6ff8795182235dc92c8e5d15e6347c9f48f0f237e37b49b48de317e632b4a778ecb186e0bdca4c921c9d974afc7ad8b6121a6372ca3d92350e7a1a246bf8ccb1d3e3b2c634915b236206dc9e094c31eca3a647c8800920ea1e52963cf91287654a46f28c451f8e465c74b92c6a8bf304463d8ddf23da507c73493690aee4afc6bd8d7d195a30dc17b945ea7d330445f091bf1bda35dc9f493391f8e55f493b94371f223a0c44a8657186241eaabed3e918222f8499c8fc7237e37b46bb910b1e2e49ec7c88d77112a304495780091eb255f2618cf59232e379278bcd77032a30444618eaf1e2e513a99ccc11237e37b46bb8af32672304461891f7237e4fa46f68c311f2230e46bb8895192632b48df9419221630e46dc8e0918c236e42308e351bc931867ad809f1d06) (ReplayFast.packedGroup 6 0x2dc462f8ea29e032edc6a7812723f207247fd5245a48a343a8b8cd771bca33ac8b8833f0c2a37ec6fb8e891cd64bfc77186511cfe3ee47808b531aee45c419f8e6b1e023bfc5c08e891dc619447dc8dfb24f648bc7c84b539dfe2e049258b7723822d4c7c88c5319fe4a1c74f824519de4a0a780cd771bca45c47448ee30ca23ee46578ceb25fe185472e8f0119662fcca8e8dd9230235dc72e8ceb22e23a2497f8f011966547477186511f7218549ca84d5193d46068c084d528f53c066bb8e5d1bca45c47448ee30ca23ee467592ff1cd638e431b89a71cfa36f49b48ce71e02305c6ab90c7195e3b8c3288e7f134e39f45fb8bf918363684a329403239236e40428e9f276a37248c294429aaf3c0460b8e83193e34648188d4f1aad510e77a8d2128d1431e97f8f01182e3b8c3288e7f23ce431c8188da12886363c8df50c7971a3724273904d0b963a7a8b8cceb22e24bfc77186511f7239ac8638ceb22e24bfc73591c11dc619447dc8e7f1bca32cc6d28b6d17e632cc69c8ceb22e24bfc7358de51dc619447dc8caf1cfe375456193f91d0613546a38de31d7a4c245c08eff1c5e049c6b190310f9a3c148264e2f9baa4fe47418ae5158637946578e2f07223e4461c8c1f1ac62cd25b6cc1716da40c4a8e8e5d17862f145bb8bc1178e4c245c08eff2b223dbc6f28caf1882337c84c8b5319a6374c7c8864d063e3f9a7b7ce8324f61bac2768f911ede561c61c88951d3e41f436f8cef296d431e9b490c726d23b8c3288fb91cfe33ac97f8bb32496496c7a38c1715862b949bc8cd32a72314c67f928728c63a7c093824520624ffc6f28bb715ca32cc9bc8cd3133e39ec561905304ba39f47ec8db9193a02147a88e9f13163a140c381c520253f664cf893520a618dc7ec8c3504ba39f422289c10f9a3aac6068299210e30ac7ee8cc3228e44044378e349fbb36847ee8fa90aee019c6bc91011876556aa9ccb810532267c49a8eff1f222d4c3ce8e01210e30aca9c8b7d17023bfc7c88b531eb2492c9aa8ea3223221bc9f88e9f192a526a92dceff1702492c5bb91c11dc619447dc8e7f19d64bfc6f28dbd1d0649ec92293f91f22343c5b68c3920621bac2768f6f24b6561c74f94af250e33bc954930324ba5454a8150c799ce3c047a38c169aaf1bac6ab8dea9e032ecc5618ae52059540e7ac935496a730e460f4d4792223a3a69ccceb22e24bfc73591c11bca3b8c3288fb9195e39fc5d98d431a72353c6a38d4d2062343c5b68c1727f22b0c5728e8316a62b946f28da119d64bfc77186511f7232bc73f8bb3068a540c7808d6326d24de409d875f19a63ea449a899f1cfa431a780c3451bca368465785ab1f5240ac09d8321193a4da426a937f24523c047b68e9f16ce0f24864550395ca2b0c6f28da11dc619447dc8caf19d64bfca818d6326fe16ac6b08fa91bae3dca5a9d287221a3de48168ce728b6358c4888b351c5e0e4444d8f9116a6334a816c21b17c63fea8b8ce891aed327e6bb8de5194e33aca018c9f1aee36846de8e830c2a269c8e391711cfa36e474492ff1dc62ecc92286511a1e39fc7dc8d8f1e620214815902d22123a7c6e4888317e6503c8418dcb24be304c8e58f78993f2db47dc86511dc63a228e5d391188b04cca2d53f9982e4fe45618ae50ae238ba8f7cd93036e47bc5988e7d0f2a503c87e8c451b3e40ac8e58081193e1474a878ccc9817302c60690aca37f04ec7d44c27995e3da478e93689caf395c6bbcd7715e6309c8df8ded1a563e44a298ea116b63d72695cd2b1aee1fdca6b8d2b1822081c6ff92ae984f34ac6088c27040e37fc9574c27984e35dc69587f729ad309e6088d2b1b22309c8df8ded1aee2bcc92c8f911eb64afc93c843d1ef22f847418c171d5e319c78b800916620cfc6318d15268637241228e9f1e364c6ca658f471f8d3c6e6088d2b1d5e1e549b48cad05ee48d46d28de4a4f346fc6f68f911eb64afc6088d2b1b22309c6bb8e7b24f239ec8df8ded1f223d6c78d8bb51ce64ddc6088d771a5606545798d911e224b125dacc63176a52fa93cd279299e3d6c95f8e7b24f230ec6088d7715e634ac6c88cff1fb62d5c88c8a5d036245ec6019485048a4a72a67cc63032a533c67a91b519563c7c6b58461221234ac6088d910f2a39a26b5cc111a5630ec6b593dea997002ca6553779a5635dc8df8ded1f223d6c95f8af326ee50fc7ed4e73982234ac6c883871bfe39a27adcd7715e631147ad8e73183250fc68f4e739aee2bcc5ad8c111a5631147ad8e731b72152c6138de11e4a2cc47798d15289634ac6088de1001238e46bb8f2515e62d6c6138be1272610f47748e7b02ae49e467a93d12369512e68f820328962fcca1a928b1aed50d621e8e7b18c60654a1a8f2319ea33448da8ca71829512e6958c111bc22cc468a80091aee2bcc5ad8c451eb639cc6dc854b184e33fc101944b1aee2bcc6088d2b19fe37845988d150f2a496493d8ce71bca50d46568d631f8d512e21e8e7b18c60654a1a8f2319ea33448da8ca7122e472a68fcd2b1aee30447928d1f28962fcc945843c9a3f34ac6088de1166234543ca8d7724b2512c21e927b19ce50d465694ef1a3d4a2e945927a9a3f3a7c631544b9a5630446bb8e7b1fb6318c0ca944a9a57309c6bb8af31a5646fc6f6910b1a3e30dc7ad8b6124ee)))) (q (q (ReplayFast.packedGroup 6 0x39ac9254b998ca23b8c7444c1b9cba3de460d945b17323bbc0a18e6b2761349e5e08bc51a4e002c84d4e579bca395c9348d952806386c6de8c8d1b42329c6178ef328ca3a0c9b08ca728061e9c71c8e1ca6c34d847fa8dc90e3a318c7e08fc729d23a7c328910b1dc64cfc79e91c3279e2d1473292e2a8cb49a49399464a4d335dc6de92691f8219447718e88a4d3500c9348dcf1bb237926e7d4031b9e3a0c28e89a71cfa3d446eb8e390c6e45d430a8daf244a3b8c97f86511cfe37946468da1194e385c8e3942f1a86363c6dc93b51d3e343c7759369006a53e420193951bb633646e590531a6634c43068ef526aa238c7358fa4a44b3a246bb52699c3a329c6f24dcf9aee36bca018dcf24d237946539225212637941659369194e500c7988de5194e36846e78daf2806472452694570c2a3872798c9a71c39424e8498f31248a3a22912cd771b7a3f043288ee31d11515e87e94569e63368430a89a71c7243f4a178e7d199a3cc49129368a4d337946eccd9318f636bca018dd9191a35cc6d08ca724d23c749b491d5191a4cfc6c58dff181547568859581272a273c8ea4c0b981635dc8188cad19d6364c7d58e891dc619447e0915723de37926d7cdaf1bc934668e18d192b0e4a026d7d403194e38746538da11b5e3a0ca018dbd067e18544d3914f1cfa2bcc95591ab1dc6491497f86511b1e39fc7e08fb9205650bc6e48b451d3d46ae7448d76a5570cfc77992aa9b5f500c6f28da1194e49cc6d7851d0f7246aca7493690c2a4f0a6d7cd77194e3684a018dbd2056364c6c78e891dc619447e08f8d0c2a36bc8ab9245276a3a0a6d7cdaf22112d160058b4516864f3c28d91c31766304c6ee94cb27222f1409990cea79f09fc9e75245a48a4bfaab1cda1195e1b3428e9562a9bf2f94341888529be2f4c8034b419b422d0261fcbc1178e30fa5bccb79168a2dcc971551daa3a3c045f18c649b7b36f48868ee30ca239fc8b89047044a334c2408e831802305c67592ff212a500c6f2921f194e4ba419f86151c7237ec6fb94ef1cd642f45a98e00a12b443477186511cfe45c4823822519a6300460b90951802305c71c8fc5195632a470090bc9f8b38e430a8dbd22e2411c2408e8329de42f47008da91bc9425635890949b5336a47e24e01a21a3b8c3288e7f22e2411c1128cd309023a0c4cf8c01182e212c1208e010c2a43e419f829f24922d1c14c80b30cfa453c735936c9b7b45c482384811d06300460b910d1dc6194473f8dbd1d3e3e4c78a921f28064dec5fa93691b3e4bb430a8e3926fe53a46f252eda21a3b8c3288e7f1d3e3e4c6008c17243e500c8b88f15208e08949768cd2a6f7443477186511cfe3a7c7c98e5d1e1e4dec6008c17243e500c8b88f151ef2411c1128cd328b6378c8c2884b21254dee8868ee30ca239fc74f8f93221a3b8c3288e7f1d3e45c49bd904709023a0c6008c171e2a487c673940319be4dfc71c8e1c9f2745c482384c7178a2f047c98ddd16c6349ca484cdfa43e443477186511cfe3a7c8b8937b19ce367c6008c1728063c54823822519a636f466f861529d23792823d10d19d64bfc77186511cfe45c48238f7917d2368ca2d94b31d8a411c90f8da319ce367ca598f7928b62fa46008c17280645c478a910d19d64bfc71087a71c723872710ce211c4d3b1674f8a390baa146c6098ddd1d8a407c8028b6f04fe302408691f923b22ea45d385a920922d645c14e279766389cac3813323f639ac13f92809b47411c90f910d1dc6194473f8be922e24dec74f8da317e64da46008c17280633ac6e289a71cfa3cc48f34be99802305c823921f280645c478a8e5d221a33ac97f8ee30ca239fc73d8d191d0652cc5f98be917f24da49798da11b8a0cfc30a89a7230a471c73e87b91b7202147988f511886343c6eb898b080600d45b18e8519b216dc98a4dc5a43e300460b940322e23c541659092a30b443477186511cfe3a7c90f8bf325e64da472e8ceb25fe34647418c01182e500c73d89a71cfa51948c28dc9038a3d444c58e84a30b45c48868ee30ca239fc74f8a3917f22fcc6de91851b8a34847359468a9673a0c823921f19ce300460b940325e652cc6de8c01182e411c90f940319ce367c9798bcd1cba31948b88f1524e63a3c6cf87b929de258c8158f510f9a24249148d7d1b1e3bac7639057054a4152747d4e90c2a387290fcf79221a33ac97f9031243e45c4818910d19d64bfc6a78d531d1e2ecc7358b991dde050c9d84e8f9ef240c48868ceb25fe353c747945aa43f072c90f5047a2e23e4c82385a31cd64a1c6f28c01182e44347718651278e32ac5be8b771cfe497c9df91711f26411c2d18e6b250e47046f2910d1dc619449e38bc116ee2f1473f959128ee456474f8e831b5233bc82c525fa062368492f8f81010a395474f50598b96091482c8e9b20994efe8b88f93208e168c73592871bca300460b910d1dc619449e38cab16fa2ddc67592ff1cfe39ec9df943f202234a474f8dc91b5202147fe8da91ba2104499090310f4e38827fecffd030e19347428cd31f0240c42768e83250610746fb87cd263d3e06a018f812ac53e4e735924a980335dc8868ceb25fe45c45618be510324c5c60090070436516c7bc8f93261140468088bd7201d442e30a93c31fed44367448d769f4b47047d2910d2216) (q (ReplayFast.packedGroup 5 0x3a2477193710ca218547e095751bc94c5e6f28d771b7a4c5c7448ee30ca23f047358dd11b6e2f947d38f79275e479c6c795631aee4c5c6e88e6b1b7a3a2477186511f823e9c7bc93af1cba2f9474191c317663464a1692510e3a49ec5ed8f909f4f2f94aba8b3517022d047d353179aee2f946de8e891cd63b8c3288fc122ae4c5c7bc8b811bca55d45a08b351f4f3e9c985531795ca35dc6db93171a8e35349d78dbd1d123b8c3288fc11cd647048518be5205a3feca2d8bb1026637948fd86cd1c4e38fc5bc819519f92de65bc8e3f032a0dbc6244e279aee36f47448ee30ca23f048ab8e6b17ca389c7d28b411d0533f626d8cfc9a8f4ebc6a391f928b607248164cfd88ce50b2a8ed0310e7a54725d9cbb319fa09fc69d91fb27c23112985cb811dfe4c2a6d2cda52a113ee66138be59aee36f45f28fc10ca23b8c7444be59aee2f947bc8e891dc619447dc9197226640c46c991571cae305c6f28da11ece508428e8e8297cb35dc72b8c171d123b8c3288fb917ca39fc7359197226640c46c99157249637945b18da1187e5084005861d1d3d44ce6bb91971cae305c39e8e891cd63b8c3288fb917ca44ccac98f591ef24e145c08eff037a3e4432b94d6a32f35dc72b8c17232e2f947dc86511dc63a228cbcd77232e35dc72b8c17176e36f465386511de239fc7e08f012062455c6f28da115ca537c7448e6b1d0614746868bd51e1e2f045e3924b17023bfc7c58b631f2230fc32b8db929ae37cc7b54f0f9cba3de478793af1fe2479c6698d8f205607cc8ca89c11b9a36d40998de3126a04ec4cf914a9b9b414c6e6899f21e2378a686cf012062395c60b8bb729be3a0c28e8ae51b42455c68693851ff6334c0de93af1ef2492c5c08eff16c605247c88c3f1cb2340c6dc8c77238e0d2a8cbcfb90ca23b8c7444f019cae305c39e8f00994f35dc7718e88ab27395c60b873d2b26329ca2d51339cae305c39e8bb717ca564c653945b1ef22e048998de50d06465c7414ca79cae50f460b4e579aee395c7dc86511dc63a2272bcd771cae40c46f28ca71b7a3e547448ee30ca239fc7e08fc318f63e3457986151c7250bc8cb959698f735dc6de8e57206237947ca8e891dc619447e08fc31cfe39ac63d8ca71ae632346c58b811a1e397424c8f0f1aa60cfc30a8ef3229e45aca178c3318ae30f49b490fd006a39ec63d8d731966369491a8de32b02333418b8d9127a633647d28b2f1d094da66ef93689aa735dc6de8de51d123b8c3288fc1194e3e327cacd771f2a4bfc7444f959cae40c47ca8d4f1766354c6f28c1b1aee2e646538dbd1cfe3f047e18e1d0c2a50bc74f8d5b1a4e) (ReplayFast.packedGroup 4 0x4c149438f9126a2314c0a4815725fe335c72887951bfe44244e095249f7b3f0c60b93172062049c6558ee30ca239fc39e8be51f7a3a0c6658e431d3d34060db8d009cbb32ac98b8e5d2a3a4bfc7bc8ee30ca239fc818873d17ca3794657943d19ce516c34490352b1a343c9b387951ac6369474186df12ea3a7a655ce891aed3f0e6f28be51f8632ac70e8d771d123b8c3288e7f1cd62f9436695751f8632ac98b9031067e18544d38da92a1e3acc74f8f6b207e2e046738b8d1f862f943668cab0c2a471c6bf8fb8971b4bfc0118b8d24d60c1c1b78fa4aaeb35dc7e1931720623794aba8d431a9e3a247dc92feaaeb35dcaba8e831bca37247e18be519564c5c8188e891cd63b8c3288e7f1bd62f946f286cd1f8632ac6a291c70c2a38726f5cdeb160e3da45e28bc124963e3480d86151b523a7aabacd772aea35dc21788c31bca2f943668dc91f8632ac98b90311d3e356c67d8ef31bd63a247b4802325fe387430a91c71afe309aabace7f0ca23b8c7444f6997ca3da46734ef39aee2f9465593172062350c6a78e8925fe387419f8ef31cd14c5e6bb93172aea4bfc74455759aee36f4aba8fc10ca23b8c7445575aaea455c5e4947f1bca36846c95575a2ae2f94aba8de49b271e546c9936721523fda98bcd77262e305ca018be51b7a))) (q (ReplayFast.packedGroup 3 0x39746558e6b16fa195ca6c879d166a003c103913d1bee3acc6ff92ff17ca39a48f68ddf1af635f42bb933526ad4bfe97f81271f7a479ca8a928696fb3f0c60b8af319563b8c3288e7f1cba2df45bb8b851cd6494498c931717ca3e4498593511c0605249438c5325fe3d0c7288dc9085e499c74f4b779f86305c98b903117ca32ac72e8b7716fa39ac9828eff29ca195c3ce8b35001e081c89e8df71d6637fc68092ff024e479c7de92df25013bfe7e18c171cba39ac9828eff263232ac77186511cfe335c985854b1f22230ca6993511cde055c299905299af3f0c60b8af31cba4c646558ee30ca239fc5f28eff2616) (q (ReplayFast.packedGroup 1 0x35dc73f86511dc63a2273dce7b087a35dc6de8be51f8219447718e8897cb2f947e18e6b17013f0e7e18e5d182d2f965f28b7718763f0c60b93172062) (ReplayFast.packedGroup 0 0x1cf6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000040181010000000000040480000000040400810400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000040181010000000000040480000000040400810400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ _s 19 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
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
  have b104 : plus l z d 104 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 104 = true ↔ _s 39 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ _s 63 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  exact peel_all [8,34,40,47,58,66,103,106,114,160,168,175,176,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b20,b23,b29,b33,b51,b53,b57,b80,b84,b87,b88,b93,b104,b117,b121,b128]) rfl
