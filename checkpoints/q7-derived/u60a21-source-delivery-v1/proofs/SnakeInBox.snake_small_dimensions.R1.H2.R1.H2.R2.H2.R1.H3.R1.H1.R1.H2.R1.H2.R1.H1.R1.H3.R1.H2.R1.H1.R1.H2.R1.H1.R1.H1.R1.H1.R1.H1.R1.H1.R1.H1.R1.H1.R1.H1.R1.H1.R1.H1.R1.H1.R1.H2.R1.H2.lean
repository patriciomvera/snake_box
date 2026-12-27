import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 70926889607277)) (leaf 66527500755017)) (.fork (.fork (leaf 4506083) (leaf 4366867)) (leaf 4268551))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4374837)) (leaf 45631544647683)) (.fork (leaf 131403384741935) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4358503)) (leaf 57645927)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 11545744547843)) (leaf 4325717))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 4292891)) (leaf 1153833264669796396540917596242)) (.fork (leaf 931005867408065628105368862776) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 846815668756404478836625522758)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 836910939368709853920291733522)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 438945358537)) (leaf 4407799)) (.fork (leaf 4456905) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 39058595863)) (leaf 4309253)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 58384767)) (leaf 55777923))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 64328745918563)) (leaf 139105067180253)) (.fork (leaf 4424105) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 467671458581)) (leaf 86322065793051)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4440525)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 35738356146207)) (leaf 4210999)) (.fork (leaf 96214716899371) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 931005867666333557035696324664)) (leaf 4227413)) (.fork (.fork (leaf 4391295) (leaf 4227381)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4456857) (leaf 44535522664463)) (leaf 96218475782191)) (.fork (leaf 4211023) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4555249)) (leaf 4407759)) (.fork (.fork (leaf 54663675) (leaf 89619258433539)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4358445)) (leaf 99513654485013)) (.fork (leaf 631) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4473337)) (leaf 4587989)) (.fork (leaf 4522451) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 134705544192197)) (leaf 1129071441495734758279361364040)) (.fork (leaf 1223161534459014884902752075886) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 69825498701903)) (leaf 4342093)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4260223)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 131403384938543)) (leaf 1158785629363639204299945443412)) (.fork (leaf 69823216672815) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 1025081454921766890906921844766)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 657)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332287348821)) (leaf 4391261)) (.fork (leaf 70927023611969) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 53689057392)) (leaf 68726792233005)) (.fork (.fork (leaf 69826438291535) (leaf 66528305913909)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4211019)) (leaf 55958169)) (.fork (leaf 1158785629363652716749034520660) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 466060649233)) (leaf 69823350956063)) (.fork (leaf 4243795) (leaf 4473289))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 72018481422339)) (leaf 4260129)) (.fork (leaf 55530505150469) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4292961)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4587973) (leaf 140203907735783)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 54139323) (leaf 4522453)) (leaf 4358509)) (.fork (leaf 69827109511271) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 70927023743041)) (leaf 53332690001951)) (.fork (.fork (leaf 69826975162455) (leaf 55531042086981)) (leaf 681))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 861672762837914890463374573596)) (leaf 871577492225609516479488393296)) (.fork (leaf 4210975) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4292929)) (leaf 54494462076)) (.fork (.fork (leaf 4473317) (leaf 4260113)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4563499) (leaf 767577834835439091427274276902)) (leaf 55056939)) (.fork (leaf 76425118900227) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 688339999733990172990103502854)) (leaf 1138976170883411369896697167948)) (.fork (leaf 53332689936415) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4571561) (leaf 53332287234073)) (leaf 4522465)) (.fork (leaf 48933703852101) (leaf 4407707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 128108474425541)) (leaf 635)) (.fork (.fork (leaf 40132468775) (leaf 58039191)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 911196409186092210183895384112)) (leaf 4391289)) (.fork (leaf 68727060930605) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4440541)) (leaf 4497955)) (.fork (.fork (leaf 4227437) (leaf 136904835899561)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 42145980485) (leaf 673482905652448238364382052364)) (leaf 802244386511814691661852196868)) (.fork (leaf 58399683) (leaf 886434585716887172541300916262))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 945862961526514563876414799934)) (leaf 4309361)) (.fork (.fork (leaf 67626206978075) (leaf 118207768879239)) (leaf 44535120453701))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4374835)) (leaf 96214716899343)) (.fork (leaf 4325697) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 708149458509379421723259224078)) (leaf 70926620958785)) (.fork (leaf 99515801968661) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4325715)) (leaf 1084509830362490931463398277174)) (.fork (leaf 841863304062539150880236142612) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 136905775325399)) (leaf 4424161)) (.fork (.fork (leaf 44535523156041) (leaf 99509896421429)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 460020114175) (leaf 140204444672215)) (leaf 4456879)) (.fork (leaf 53823291506) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 478275953455)) (leaf 57731273482279)) (.fork (.fork (leaf 70925010313297) (leaf 112705378295877)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 54352341) (leaf 85221748859011)) (leaf 85218258313243)) (.fork (leaf 583) (leaf 4587991))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4342045)) (leaf 58186665)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4309321)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 4243787) (leaf 4538773)) (leaf 56892171)) (.fork (leaf 1228113899115946189564484649072) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 841863304062557166928214507588)) (leaf 639)) (.fork (leaf 50601672770) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4424185) (leaf 121510330736797)) (leaf 87421577486363)) (.fork (leaf 105015105871919) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 53328528793617)) (leaf 123709622493385)) (.fork (.fork (leaf 70926889525313) (leaf 643)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 57730333745221)) (leaf 131407277777123)) (.fork (leaf 136905775308983) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4522393)) (leaf 48934106603603)) (.fork (.fork (leaf 4489679) (leaf 473711993635)) (leaf 4473223))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4342041)) (leaf 91819355463811)) (.fork (leaf 136901614297269) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1084492905179650891422031331382)) (leaf 124801482793059)) (.fork (.fork (leaf 56548065) (leaf 4571567)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4506097) (leaf 4538849)) (leaf 53942691)) (.fork (leaf 56630687948871) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 55531042054213)) (leaf 53331750412361)) (.fork (leaf 44) (leaf 4358465))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 48934106112023)) (leaf 67626341195803)) (.fork (leaf 4325725) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 54155709)) (leaf 24740152582149)) (.fork (.fork (leaf 53332690051161) (leaf 4374849)) (leaf 54335955))) (.fork (.fork (.fork (leaf 475054334761) (leaf 118209782145159)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 99509359501333) (leaf 4227421)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 101717107974297)) (leaf 35736342749201)) (.fork (.fork (leaf 68725718556701) (leaf 140204577906811)) (leaf 4522493))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4407755)) (leaf 140204444672231)) (.fork (leaf 55073325) (leaf 4456911))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 95118829920301)) (leaf 53778831)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 54499815)) (leaf 4276563))) (.fork (.fork (.fork (leaf 4489723) (leaf 822053844696854088489839919116)) (leaf 58384743)) (.fork (leaf 4538777) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4588003)) (leaf 4325661)) (.fork (leaf 911196409186092210184164016208) (leaf 4260185))) (.fork (.fork (.fork (leaf 4571585) (leaf 128107668906183)) (leaf 58384669)) (.fork (leaf 665) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 65428391780451)) (leaf 100615985488007)) (.fork (.fork (leaf 134702591025205) (leaf 443777786579)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 109411541508227)) (leaf 4260161)) (.fork (leaf 35737416622125) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 42280214599)) (leaf 68725718556749)) (.fork (.fork (leaf 123709622509781) (leaf 70926889590881)) (leaf 4538835))) (.fork (.fork (.fork (leaf 55450203) (leaf 4292973)) (leaf 4596271)) (.fork (leaf 4473335) (leaf 4227453))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 96210421899279)) (leaf 4571527)) (.fork (.fork (leaf 52232238784587) (leaf 1158785629363652716749034913876)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4489713)) (leaf 105015105904687)) (.fork (leaf 464449839883) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4473305)) (leaf 66526426865737)) (.fork (leaf 4440475) (leaf 53746059))) (.fork (.fork (.fork (leaf 43756789853) (leaf 990414902064898750246649167888)) (leaf 4473301)) (.fork (leaf 130) (leaf 4358527))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 131404458745903)) (leaf 4309265)) (.fork (.fork (leaf 35738356211743) (leaf 57629541)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 1143928535577249675704961974350)) (leaf 53330676293649)) (.fork (leaf 693292364427837485998026178580) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4456951)) (leaf 70926889607285)) (.fork (.fork (leaf 132506789404841) (leaf 109410601984131)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 649)) (leaf 4210991)) (.fork (leaf 99517816021045) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 68725987057749)) (leaf 135805189939383)) (.fork (.fork (leaf 58384665) (leaf 1129071441495734758279226654792)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 4292893) (leaf 4260199)) (leaf 131407143362735)) (.fork (leaf 121509793800269) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 58384753)) (leaf 693292364427837485998026178568)) (.fork (leaf 117111747322053) (leaf 4440517))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4440501)) (leaf 44535523156043)) (.fork (leaf 57039645) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 123709890863261)) (leaf 4538783)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 118211393151111)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 1163730740281207899548793618518)) (leaf 4309351)) (.fork (leaf 443643552467) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 136904298930391)) (leaf 46732801122309)) (.fork (.fork (leaf 70927023349823) (leaf 980510172086854270676569718796)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 4407727) (leaf 96211495673871)) (leaf 4358453)) (.fork (leaf 132506789388457) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 455858856691)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 130307497500845) (leaf 1228113899115955198962762645616)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 14844950634499)) (leaf 653)) (.fork (leaf 4391271) (leaf 64327672045637)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 1109252612881106658073752371264)) (leaf 443509318355)) (.fork (leaf 1049843277800734667185862017064) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4587987)) (leaf 4456945)) (.fork (leaf 4506001) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 34638307647519)) (leaf 4309317)) (.fork (.fork (leaf 118208171532423) (leaf 29139004465157)) (leaf 5218911))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 53286355050)) (leaf 461765157637)) (.fork (leaf 57613155) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 132506789388489)) (leaf 139103322218701)) (.fork (.fork (leaf 57662313) (leaf 4456849)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4563499)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4424129) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54712833)) (leaf 457066963705)) (.fork (.fork (leaf 42334217707533) (leaf 1105924)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4358521) (leaf 92919001325703)) (leaf 4456953)) (.fork (leaf 69826572574823) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 65427989127267)) (leaf 53332555767885)) (.fork (leaf 4456839) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4473303)) (leaf 4301323)) (.fork (leaf 101716973658265) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 452637237995)) (leaf 123710025162959)) (.fork (.fork (leaf 112706183635021) (leaf 4211031)) (leaf 4522389))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 57072417)) (leaf 58384685)) (.fork (leaf 4325729) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 121509793800333)) (leaf 4587977)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 106115288703129)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 127005338443943)) (leaf 4571537)) (.fork (leaf 53332287348809) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 118210990497927)) (leaf 66526426767385)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 110512261243017)) (leaf 55827081))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4243741)) (leaf 85214231765019)) (.fork (leaf 58384693) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 51132727140421)) (leaf 56171187)) (.fork (leaf 990414902064898750246514917392) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 1049843277800703140339202981928)) (leaf 123710025162911)) (.fork (leaf 4243835) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 62129722662957)) (leaf 72019286728707)) (.fork (.fork (leaf 4440533) (leaf 18144022454287)) (leaf 4243739))) (.fork (.fork (.fork (leaf 673) (leaf 4489645)) (leaf 123709622509769)) (.fork (leaf 122609976598687) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 140204578824415)) (leaf 134705812644067)) (.fork (.fork (leaf 55528894341157) (leaf 47832447000599)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 139104664461493)) (leaf 56138415)) (.fork (leaf 4522457) (leaf 901291679798411096616602468428))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 56695539)) (leaf 4227353)) (.fork (.fork (leaf 51407077454) (leaf 87421711769627)) (leaf 56859399))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 42334217674757)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4506031) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 119311441764563)) (leaf 140202833862815)) (.fork (leaf 99516339658901) (leaf 42414448713))) (.fork (.fork (.fork (leaf 58384741) (leaf 4260209)) (leaf 125909315919971)) (.fork (leaf 4432411) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 112706183602245)) (leaf 69826572574767)) (.fork (.fork (leaf 136905372803241) (leaf 140202699514015)) (leaf 4391281))) (.fork (.fork (.fork (leaf 467537224469) (leaf 56154801)) (leaf 454248047345)) (.fork (leaf 4235779) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 140200686117023)) (leaf 58384717)) (.fork (.fork (leaf 100617059377319) (leaf 4243805)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4325659) (leaf 136904835915945)) (leaf 911196409186092209084383756336)) (.fork (leaf 112711552868493) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 140202699579599)) (leaf 96217938911367)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 99517815234611)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 70926084087889)) (leaf 473443525411)) (.fork (leaf 95117218521101) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 451026428647)) (leaf 4555181)) (.fork (leaf 140204578660475) (leaf 58384695))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 65427854876743)) (leaf 136903762026697)) (.fork (leaf 138003407855771) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 62127843434569)) (leaf 69825364418591)) (.fork (.fork (leaf 140202833862871) (leaf 54843921)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 66524279136309)) (leaf 931005867666333555936184696888)) (.fork (leaf 4432411) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 95118293082253)) (leaf 4522397)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4555257)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4374809) (leaf 56875785)) (leaf 74225826193411)) (.fork (leaf 64327403610181) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 1158785629216065251710269030484)) (leaf 66528440279095)) (.fork (.fork (leaf 53330676293661) (leaf 127005338427527)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4325757) (leaf 62126769446957)) (leaf 841863303177095435342177665044)) (.fork (leaf 105015642808479) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 53332690001999)) (leaf 4292939)) (.fork (leaf 57105189) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 49796268086) (leaf 1010224360840251973481320742936)) (leaf 4309293)) (.fork (leaf 473846227747) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 124808731320451)) (leaf 52883652708)) (.fork (.fork (leaf 4538769) (leaf 69823216607263)) (leaf 4325655))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 139103322218709)) (leaf 46843117578)) (.fork (leaf 66526426865689) (leaf 62129856897103)))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 135805324288227)) (leaf 4407731)) (.fork (.fork (leaf 105014032031895) (leaf 1262776220732490710621275799678)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4588005) (leaf 128107668906181)) (leaf 4325755)) (.fork (leaf 62127843385361) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4465183)) (leaf 139103053652125)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 58384705)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4538837) (leaf 1138976170440675999679115264076)) (leaf 58383297)) (.fork (leaf 120406926319643) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 762606125262424593148619816980)) (leaf 105015105675311)) (.fork (leaf 140203907735727) (leaf 43085619283))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 46734412161093)) (leaf 34637770743823)) (.fork (leaf 58384761) (leaf 96210421866511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4342021)) (leaf 56531679)) (.fork (.fork (leaf 44964896879) (leaf 69827109511223)) (leaf 57269049))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 443375084243)) (leaf 110512261111943)) (.fork (leaf 4211071) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 53331750363153)) (leaf 4440531)) (.fork (.fork (leaf 4276505) (leaf 138003542139035)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 56367819) (leaf 4571575)) (leaf 53332287332425)) (.fork (leaf 473577759523) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 57596769)) (leaf 53331750395977)) (.fork (.fork (leaf 4276601) (leaf 51129505521691)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4292989)) (leaf 4596271)) (.fork (leaf 437334549187) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 1049828770395719859609753681960)) (leaf 69827243532351)) (.fork (leaf 70926889607261) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 117110136348821)) (leaf 69826438291503)) (.fork (leaf 121506572230797) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 30239992635415)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 57056031) (leaf 693292363247137775041065943048)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 66526963769429)) (leaf 4358525)) (.fork (leaf 113809185431687) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 70926620958809)) (leaf 464718308107)) (.fork (.fork (leaf 106115691372719) (leaf 33538661785629)) (leaf 5021748))) (.fork (.fork (.fork (leaf 57285435) (leaf 140204578889967)) (leaf 599)) (.fork (leaf 85214097530891) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 1005271996146404661023355322390)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4292941)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 87421577420827)) (leaf 101717107974313)) (.fork (leaf 70927023825015) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 47830836387863)) (leaf 87420906365063)) (.fork (leaf 1247920940039705221736103870584) (leaf 56711925))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 4342101)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4473315) (leaf 4260153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 679)) (leaf 4210967)) (.fork (.fork (leaf 135805190037703) (leaf 464584073995)) (leaf 56351433))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 66528037642341)) (leaf 4473241)) (.fork (leaf 4588017) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 85214097530899)) (leaf 40669405231)) (.fork (.fork (leaf 136905641205941) (leaf 4407779)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 476933612333) (leaf 577)) (leaf 671)) (.fork (leaf 56908557) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 127008962797667)) (leaf 4407703)) (.fork (.fork (leaf 453979579121) (leaf 140200551833759)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 54696447) (leaf 1178586625400023222798062420060)) (leaf 4391251)) (.fork (leaf 18143888236565) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 124807791796355)) (leaf 4530727)) (.fork (leaf 139103322218653) (leaf 4243789))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 62125695688749)) (leaf 54680061)) (.fork (leaf 458812007165) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 116008879808643)) (leaf 35737953558581)) (.fork (.fork (leaf 138003407790235) (leaf 4268551)) (leaf 4506085))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4440477)) (leaf 4260177)) (.fork (leaf 56187573) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 92919001391241)) (leaf 52229017165851)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 458677773053)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 53331750395921)) (leaf 4555235)) (.fork (leaf 96218744217647) (leaf 51272843340))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 693292364427837482149534138376)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 123709622493337) (leaf 633)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 455724622579) (leaf 119311307448473)) (leaf 70927023743073)) (.fork (leaf 4309329) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4506059)) (leaf 128106595147973)) (.fork (leaf 48051224604) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 53926305) (leaf 1247920940039705221737177874552)) (leaf 31339772813337)) (.fork (leaf 140204713140347) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926084087873)) (leaf 54532587)) (.fork (.fork (leaf 96210421899303) (leaf 4465183)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4227425) (leaf 57990033)) (leaf 851768033450251791294591041608)) (.fork (leaf 53332690018337) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 48934106603545)) (leaf 44535388905541)) (.fork (.fork (leaf 647) (leaf 56924943)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4587983) (leaf 827006209981051255601953849414)) (leaf 132506789159081)) (.fork (leaf 101716972740661) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4309323)) (leaf 4325759)) (.fork (.fork (leaf 4243837) (leaf 132507057823917)) (leaf 4489627))) (.fork (.fork (.fork (leaf 56679153) (leaf 454113813233)) (leaf 30238650343447)) (.fork (leaf 4407711) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 139105067032699)) (leaf 35737953542169)) (.fork (leaf 51132995575877) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 35736342732825)) (leaf 463241732871)) (.fork (leaf 48934106505241) (leaf 17044242358287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 911196409186092210184164016176)) (leaf 51129237069845)) (.fork (.fork (leaf 57729796874309) (leaf 66524279119897)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 4489629) (leaf 136904835670185)) (leaf 87421443301511)) (.fork (leaf 58022805) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 673482904471784551806394269704)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 44535388905489) (leaf 103916265447477)) (leaf 53002939))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 48933166964805)) (leaf 18144022437905)) (.fork (leaf 655) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 66524816023605)) (leaf 5014110)) (.fork (.fork (leaf 4374801) (leaf 4276569)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4325753)) (leaf 134705544077493)) (.fork (leaf 128108608643271) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 990405230067978467210733617168)) (leaf 58006419)) (.fork (leaf 4276565) (leaf 4342097))) (.fork (.fork (.fork (leaf 4538779) (leaf 125908377215173)) (leaf 4358451)) (.fork (leaf 4276533) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 1143923699357457876775989264462)) (leaf 4522421)) (.fork (.fork (leaf 42682916941) (leaf 125909316690019)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4506029) (leaf 55630449)) (leaf 1188499817268446144018875940960)) (.fork (leaf 136904298930329) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 43891023967)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 575) (leaf 841863304062557166928214392852)) (leaf 4235779))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4522395)) (leaf 473980461859)) (.fork (leaf 935920755438411884356153589818) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4555259)) (leaf 4506061)) (.fork (.fork (leaf 92918464454791) (leaf 931005867666333557036501762104)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 851768033450251791294591041560)) (leaf 250)) (.fork (leaf 53331750035473) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 85222151577731)) (leaf 136904835801289)) (.fork (leaf 4571549) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4391269) (leaf 812149115899509319876720754696)) (leaf 4407803)) (.fork (leaf 35738356211759) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 50467438656)) (leaf 455456154355)) (.fork (.fork (leaf 4342109) (leaf 53331750412305)) (leaf 4211047))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 35736342749209)) (leaf 4588001)) (.fork (leaf 4407767) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4260151)) (leaf 99509627953173)) (.fork (.fork (leaf 4210971) (leaf 85218258296859)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 461630923525)) (leaf 61029942616163)) (.fork (leaf 100617059360903) (leaf 4260119))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 122610110881991)) (leaf 35736342732817)) (.fork (.fork (leaf 4424177) (leaf 62129454243913)) (leaf 4325657))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 67626072694811)) (leaf 66526426882133)) (.fork (leaf 29138736029701) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 78624276406403)) (leaf 123710025179351)) (.fork (leaf 464852542219) (leaf 4424141))) (.fork (.fork (.fork (leaf 4407775) (leaf 55040553)) (leaf 455590388467)) (.fork (leaf 4555177) (leaf 4260121))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48933972287513)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4489613) (leaf 53332555702301)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 62127843434573)) (leaf 822024830477183337389646970892)) (.fork (leaf 127007083520135) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 127004935774343)) (leaf 124808194449539)) (.fork (.fork (leaf 457201197817) (leaf 62129722695761)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4374841)) (leaf 70926889394241)) (.fork (leaf 861672762837928402911926845516) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 123709622395033)) (leaf 99517413531813)) (.fork (.fork (leaf 130303739125805) (leaf 62129856897071)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4555237)) (leaf 4571547)) (.fork (leaf 68727597867061) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 26)) (leaf 53332690018385)) (.fork (leaf 61029808365639) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4342099) (leaf 5021876)) (leaf 139104127393965)) (.fork (leaf 37934560485379) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4407687)) (leaf 4243763)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 66528037642313)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 70926621089889)) (leaf 51944013910)) (.fork (leaf 44535523123217) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4374811)) (leaf 54876693)) (.fork (.fork (leaf 113811198697607) (leaf 53975463)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 70927023808609)) (leaf 123709890928845)) (.fork (leaf 458543538941) (leaf 69825364353055))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 43433863553039)) (leaf 139100905971885)) (.fork (.fork (leaf 120407060602907) (leaf 4489631)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4276597) (leaf 127008827564131)) (leaf 111610833232003)) (.fork (leaf 52212482138) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 881482221023039860632889884708)) (leaf 1143928535060736335292688089166)) (.fork (leaf 58384725) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4440523) (leaf 68727732084829)) (leaf 470758843163)) (.fork (leaf 101716973494325) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 96216999387271)) (leaf 55401045)) (.fork (.fork (leaf 55614063) (leaf 47380054034)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 807196750615330164414538596358)) (leaf 140200686117039)) (.fork (leaf 53332555767837) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 55974555)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 4473267) (leaf 95115071037483)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 34636696870927)) (leaf 53331750412365)) (.fork (leaf 46734143692805) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 137997233135739)) (leaf 645)) (.fork (.fork (leaf 623) (leaf 1188490447982663666200514658400)) (leaf 55024167))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 53328528744465)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4260169) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 50064736314)) (leaf 136904298930377)) (.fork (leaf 53330676293663) (leaf 470356140827))) (.fork (.fork (.fork (leaf 4292987) (leaf 86322064891931)) (leaf 831958574674898568059919368264)) (.fork (leaf 871577492225609516479488393248) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 134702322327605)) (leaf 68727329169461)) (.fork (.fork (leaf 4407791) (leaf 4555261)) (leaf 55433817))) (.fork (.fork (.fork (leaf 601) (leaf 4243717)) (leaf 4522491)) (.fork (leaf 45636067449) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 53332555735117)) (leaf 132507192058031)) (.fork (.fork (leaf 461496689413) (leaf 871577492225609516479219892256)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 58219437)) (leaf 452368769771)) (.fork (leaf 140204578824383) (leaf 4440469))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 66527500738633)) (leaf 4538839)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 437468783299)) (leaf 4555191))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 61029808201775)) (leaf 136905372803301)) (.fork (leaf 4588027) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 140203773255855)) (leaf 45501833335)) (.fork (leaf 137997233119323) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 58384737)) (leaf 53582199)) (.fork (leaf 4555201) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 460154348287)) (leaf 4227373)) (.fork (.fork (leaf 69827243728991) (leaf 4506057)) (leaf 4243821))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 1257824460501553204927940493436)) (leaf 4342043)) (.fork (leaf 128106594902153) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 135804653068487)) (leaf 98416693764227)) (.fork (.fork (leaf 4587981) (leaf 4489665)) (leaf 4342113))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4571571)) (leaf 136901614280857)) (.fork (leaf 83022322917507) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 29139004497941)) (leaf 127008023044231)) (.fork (.fork (leaf 47834058006599) (leaf 56515293)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4227393) (leaf 625)) (leaf 42336097181701)) (.fork (leaf 123709622509721) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4358523)) (leaf 439079592649)) (.fork (leaf 1079557465668652625655670014100) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 122) (leaf 57219891)) (leaf 792339655980340863884071403552)) (.fork (leaf 70926889525345) (leaf 140203907735759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 4538781)) (leaf 132507057627309)) (.fork (.fork (leaf 136901614280873) (leaf 53762445)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 4276485) (leaf 45099130993)) (leaf 629)) (.fork (leaf 4489725) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1188499817268455151218130681952)) (leaf 98)) (.fork (.fork (leaf 58203051) (leaf 585)) (leaf 4227441))) (.fork (.fork (.fork (leaf 4309357) (leaf 457335431929)) (leaf 4227333)) (.fork (leaf 53959077) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 1138976170883411369896697168012)) (leaf 54303183)) (.fork (.fork (leaf 4489697) (leaf 119311441666201)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4440571)) (leaf 861672762837928402911926845468)) (.fork (leaf 135801968418967) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 51133264076869)) (leaf 4440573)) (.fork (leaf 95115071037453) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4243781)) (leaf 4227357)) (.fork (leaf 4342047) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 475188568873)) (leaf 615)) (.fork (.fork (leaf 53565813) (leaf 137997098901595)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4424189) (leaf 140202833862863)) (leaf 62128917192777)) (.fork (leaf 4374813) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 441898509007)) (leaf 57088803)) (.fork (.fork (leaf 4530727) (leaf 4473257)) (leaf 4211015))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 1109271653573455062323789299776)) (leaf 4440493)) (.fork (leaf 4497955) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4391293)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4358513) (leaf 7129)) (leaf 172))) (.fork (.fork (.fork (leaf 51809779796) (leaf 136903762043093)) (leaf 95115071070253)) (.fork (leaf 1188499817268455153417153937504) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 40266702889)) (leaf 120407194820635)) (.fork (leaf 4374789) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 106115557138605)) (leaf 119311307415701)) (.fork (leaf 1059748007188411278803332268172) (leaf 95115071168557))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164c1044ceb953e1cea674c3a91181339e4d9866299cb0aec3f34ce38ab630a2670c1cf1851337e4d68c2899bb19746144cdb856630a266cc7df1851335e387860499ab30a422b867e99a730a4059867e97a32f446144cd18b5e30a2667c21f185133361fa8c28999700cc6144cc9951a30a2663c72b185133161cc8c28998722e46144cc18aa630a265fc1c3185132f61778c28997730a44078c2a997330a41028c2a996f30a41eb8c2a996b30a400a8c2a996730a454d8c2a996330a439b8c2a995f30a41d28c2a995b30a43df867e995730a4233867e99531c3c04a4ca793c630a2652c68d1851328e1768c2899431c3c54a4c9f8ec230aa64ec40f1855326e02a8c2a993329446154c978de230aa64ac3671855324e615803905b12cb65968c2a992330ac39882d8991f286c6154c8d90b630aa645c4eb1855322649e8c2a990f172c6154c85881630aa641cc290e7a30aa640cc29075630aa63fc8c3185531f66158561185131ee61581d3185131e661587e9185131de6148487185531d661580e1185131ce6158a29185131c661586cb185131be6158339185131b66158a5d185131ae61582ad05b131a661587d705b1319e61582c91851319624a8c2a98c703ac6154c61946a30aa62fc6d5185531761a38c2a98b721bc6154c598e1e085262bca190d8603d262ac6c10aa216b43d9828f123a05fc45b894b08ea023a629c85505d131460098c4f877e14ca611cc230b760ca2625c82b18562cb45948c2c976730e461b8559117e287c06a85cf149e2eca626c9350da615a462485d7090231346118be518820d5c2498329076616ec15a815b0326312a626c31b07fa0ca2625c6a1188531265f286231889311e3118be7188b2084621cb370805310660f8a7f16c22d7c14f81b30e3a309261fca1f187b173c5274c3b9366198c1664c398d8a30de11f8c35986630d45628a74986b2dec5be8503146e1a6c1b1879e98672b1c53a4c3186360ff42404c2f8ce62b941654c2d84fa01ca614c9e7185130ae3498c298f6a116a5d9cbb315ca2bb41658bad146d2ece3398bab17660b2c5738a36984f11c45ae87c8984b11c460687c898472824610c98f183f29fc1c44c1d871e15ea60dc8ad0af530660db857a982f264c2bd4c158b8215ea609c2690af530462bd82dd03dd303e2bd88eb03dd30362bd83cb03dd302e2f3867e9813095433f4c078eea19fa602c41f0cfd300e034867e980329ac33f4bff84661fea5fec04d0ff52fee37487fa97f30d6c3fd4bf791061fea5fac5190ff52fce4f087fa97e31a2c3fd4bef90121fea5f6c4ad0ff52fae08387fa97d31d2c3fd4be78ff603bc24f4be58ff628ec24f4be38ff621cc24f4be18af6082c07d4bdf8af60f7407d4bdd8af6006407d4bdb8af62a8c07d4bd98ff6200c1e24bd78ff6129c1e24bd58ff604041e24bd38ff623cc1e24bd193fe19fa5e7c3ff0cfd2f3633f804305b12f2e33f887905b12f2633f826705b12f1e33f878105b12f161e280bd0ff52f0e31080fa97830a0c07d4bbf87c603ea5dec02101f52eee24880fa977303ec1a188e6976f03ec27f88e6976b03ec4a988e6976703ec2f488e6976303ec12b88e6975f03ec21088e6975b03ec03588e6975703ec53688e6975303ec40583c4974f03ec25783c4974b03ec08483c4974703ec47d83c497431ccc33f4b9f873a19fa5cec8bd0cfd2e6e1e2855701f52e661e281c901f52e5e1e289a901f52e561e2865501f52e4e08983c4972324141e24b8f8b320f125c6c01b07892e2e55283c497131cfc1e24b87875e0f125c2c8c707892e0e1e2816300012e061e2806300012dfe1e28a6100012df61e286ff00012dee1e2837100012de627181ee96ef08bc0f74b758dc207ba5b9c35303dd2dc604481ee96df275c0f74b6d85c607ba5b5c80103dd2da625281ee96cf07bc55c857a96cb07bc3a9857a96c70eec0f74b6183de0b3c2bd4b5f83de28fc2bd4b5d83de21dc2bd4b5b88a20b625acc0ab05b12d5e35482d896ab0c2416c4b53905a0b625a8c08d093d2d3e4ee849e969b0b9c24f4b4b900a127a5a4c4a9093d2d1e081849e968b23d424f4b438b0e127a5a0c1dd093d2cfe4e0849e967b19c424f4b3b893e255c3fd4b39893e17b43fd4b37893e11643fd4b3583de05744734b3383de251c4734b3183de17644734b2f83de09244734b2d95260b62595c19905b12ca64be82d8964f18a416c4b2593e60b62591c6a505b12c8618282d8963f0b64042867e963b1a0c16c4b1b85b20b7c33f4b1985b21ffc33f4b1785b215fc33f4b1585b22adc33f4b1385b21d4433f4b1185b203cc33f4b0f83aa239a586c9b711cd2c2e33388e696131fac4734b078916239a582c0e511cd2c0e51688e696031b3c4734aff8836239a57eca6311cd2bee38088e695f30dcc4734af791ce1eac07d4af591ce02a407d4af391ce27dc07d4af18d4e239a577c8e70b5203ea576c8e7005a03ea575c8e7150e03ea574c8e7072603ea573c8e7116603ea572c8e70a9a03ea571c8e70a020002570c8e702da000256fc8e712aa000256ec2d906ba19fa56dc18705b12b664b682d895af184416c4ad584ea0b62569c79305b12b4621c82d8959f0f9c0004acd804a0002565ca8100012b2600085bd07892b1e000842d07892b16000808107892b0e00089d10789) (ReplayFast.packedGroup 6 0x30141618a549d07241c64585ee9d0332ac4718d2f187537166e2822c9cff25ac4034e7d853e1ada73dc1c1114e273273ccbd10cdd3136153899f0e52052c26682e90c6631342114e7799aa12d4605892e9ceb0cf45598be89ce733a44294e7183522812737ccf517a223526d6c3bf11c1314e1ab8db304b2068c18580310c9a24ec62987cd189a36b2736cc0d186311c461883289cd72b146ea4e69884a399e3d183489aef35dc4704e6587da0daa731c1a71c6d388667a8bd11c4214ea730ccf517a214dc161856d14aa397e6ba800a9cbb135468c86729cb70a3472ccc4f155d395e017868914c9388e67a8bd1096a388a72ac1a71c6e2abc2448abf0c7e3522729c5f505b538560e08e149b2b24d42eb8d950901394640687290c1e393e3e6814a9c9b0fb40664d9598223652725cca512961aaa6cacd9516ba1f241948d1b1c930ff414f831a9c8f327455d4e4589b611a432088a9184d390e67e82529c83219c4fe4e3f8f6604a271ec2c30c4938ee18e800916c538e648685689c6f2f4467a88d49c6b382c24085d7126938ce68183c89c631a2470d4c4397ce36246214e2f9a062aea716ca9901b538ae2b181f89c5314744034e179a26385a703ccab0cd216ac70380589c2f1b9c70b4e279a2a1ef2712c633105e09b26decdbd1269388e29d8e219a9a19ba70fc8f7101a15c270ec0c708e2307c35b4e1b99b61c9c6bd4e198f2a32f270bc6451acd368631984cd0e520a9c04780c915161e2c45b891d130e36840bf85c505ca122406b8e089a9f353c2304e15864e0192709c5c5077e035a708cc470ad1383e26d87c91c1b22a42344e0b8a860a7c18d83fd065137ce25f8df30c4537be68f8623097e0ecc36984930ad20d5c4868def0f4d38262788bcd02a9360e2c78d829a4f07946934db19b62008a611cc230cbd36ce6d982c69b1336243504e079aa20b52702c6d1077e097a612c5431849379e6f3892a9bdb37b4701ca2515320ca26f6c90d1bda1e9a6f8cdf114c9380600184f30ead37fe17485c70f2137f61df85c49bf7333435588e31bf322646fbc4f30005369e39484f71b4d37d623083ed085137ce194893507fa36f26f8c48d1afa27326f7cc0f08e20ca449a86410ed2136c54c8a249bdb1da449a4deb916e11d26f4c535105d379e3e48de591521f026f1c171078d37866528ce3015e0d445248ddf9a022f626eec4b30c6a08ea6edc3bf0da1376651983569baf136c612c4690c8222a46124d7b995a35ea6eaccfd0ee5371e4ed8dc69ba70efc4fa4ca1972a328268fcd1f0651374668f83289b9f1f844284dcd862a1cd26e5c17f011e14d415384cd0e5136566ca83289b9314d42664dc7995a338c45a8d7a9b8b210c3bd4dc38e52369a6afcd5f186a35243f94dc1857e28ba6dfc7690f4d36f624085d69aaf355c4e34dbb99aa24ba6a4ccab1a912dde1288cff16ee2d3c4d54db9922a10a46dbc3ed060d30ae6788c2a9b6b341409e4c29946629ba615c4410f3630ac0af8c289b672aac6d8c2fd1b13064c6c48c230569368606488b71b4224726d7c7290f99366e6cd86389b5b1ca42118dab8c6613326d4cc4511a2012a6d3c2a7011d36961fe8c21018d368e4da88609b4318cc4c384cd02fe1ca46ce82a705ca023a6cfc5630e0d36765228cbb0dbd366e03b88f702e620342b884969b33125c0b980769b2f0fb40ca4d95981e11c4618c935183e30c42eb4bd997522f645ef81f49b2704744de4d91989e097a6c7c9c71b1b1edc07885f314f1362e41085689b13056c49a4d87832a0fb41da4d7b812629946bd878c9b0b344c25d4d838cee349e51e82610e2a117c6934d8182fe023c4c384751aff247445b4d7d8ac607c26bdc843068135e667d856f0c121eba6bbc3bf128935d627981589ae701645e681e29ae32e7c0f14d6f995607aa6b6c2931ad723dc0fe880d11b935a65b284309acf242458b82f89acb15dc5c482d49ac72b4467383831ac3069458182909abf287c2ac84d51abb1edc47b8a79021617cc4e380f097672b1447b810b138e03c42f98a790f6e13545d986190d36356e5bd85029ab3173c3ea82ca9aaf042c47b4d55906e09ec31f8b9f195a0e546a281ea9a5f34bc55f4d539a060b944a58ca502f535161e38d4503c535466a189449a9f0fb41e04d4d879e05c44ac4d4b9a2619a452a4d49999a238a6a3c63f11c535164da82029a870efc55f4d419086288269fc211121628ac3bd853a9a7b0fb42304d3b936a0f3a69cca2110862ad269bc5630b1934d61a08d33908608b2698c77b12b228ac4da890b079e084465b866e9a5f0efc0094d2d87aa13cc0054d2b957e0efc5574c3f95ca2b9c3398a370e6a30fa694ca1f0b9d30e661b855909aa2dfc0ef4d279a4e248c0e58c389a4f2dfc0ef4c458c463112692c4710652307c691c31b07f9348668d87c89a3f0a7c18d83fd0902175c49a4d1d89b619042384d1b94fe1c7260fcc1f0365308661080be9a3322fc61c4c3781aa30da61ac9411869345e358830e9a2b20cc2674d13825a247a688c5b30445343e1fc80369a1b2a443974d0b873622ea684c5550389341e4d286509a0b0aac3e84d0388ee0342680ca190d8533fe274815099fb10240284cfb94961bb267cc361110933de28f818899eb25bc3094cf384ee1e62678c43f013133be08788fe99db)) (q (ReplayFast.packedGroup 6 0x3cee67583249e7334341104f379a1a16c279acd0d07ed3cce68181f29e63345c1c04f2f9a2e1c5a796ccfb01593cae67d84529e5333ec4fd4f2799f60a2a792ccff08fd3c8e68981169e43344c2ce4f1f9a1a1cb278ecd0d00693c6e67382909e3333ec3184f1799f61eba78acd1310353c4e59c88d69e23339c4c44f0f95ea2322786cce7034939465b38848987f33fc32d4dd999fe26aa623ccff0fb9310e65680929cef33ec3b74c1f9a260162711cce703c537ce5b38a82961332445844c2197b634244b94e6595ea146c664845d034e398c4488e6507693b465e88ed0985f33d46174ebd965a3af2620cd03188138de6648e369cf333d473c4e1786ea385a6a4ccef1a91312e67a8c4a9b3b340c6ce4e8b9a2e3a2a6f6cceb1d7532a65d18ca898b331a462c4d69992635a274dcd171d353aa66758ea8989b340c4748c7d0af9359e6898d669ac72cac6b14db99992398a612cd03165e2ccc1db8c650af9309e5e88cc91da12ee668983689db305fc4c3891c9e1313cc31d4bb39a06270c2628aba961333d403982950bdd3b9667888589aff2e7c61d4efb99ce0c0433a4edd9b1e1e442e38edc9a8f32ac677827b1a8d3be6577826500fe317477c8efb1d0e22ac18188271afe3b9413d8b0917661e447848db10926108c31984cd0e520a9c291808e9e13171c76e4ee59dca0d5c3a18d8f0da61e442118f091db218cc0ef84cd0e520a9c0478bb91ab618645c08c2705d12ee630b8b089aff356c6d98c5d04ca3a1c6838ac7009609ec584861916fe077c6bf8bb917b62f745ef88f7146e293c2e78c25062a18e403b8173092e15c45c0880d05d2183c5c58b8702961f3439484cd0c6617ac53b8db90a2d35fe7798c5d04ca3a1c6838a431e0209ec584804b17662dfc3c88aef06ae2e0417485c71afe3134291808e9aff183c4b588071afe2ecc3c882e90b8e032445b891d0f6629bc51985691bda30840ef8ac717661e4417485c715ca37cc6ad861911ee388c66585070ef6161442181f909be39bc29b8c1f16ca336473b4e23901a15c424b817300ee18e418a839f16fa28dc52785cf0faa0b2c40a853a9be70c6c6f983b30926108c31984cd0e520a9c291808e9843031c61086b71be60ecc2498777198e388c28b4d7f8f160fcc1538523011d3b6676c8d7f10da23446218c470e8636546ec4c27984e23dc61f831b062a37cc31c87431ca1388e5e88e229e17310c1d986d3092615a41ab8d95188d2ece5d98b7f03bd3c262e38b8105d1313677a8c4d046d388e7118ed1183e0f3c11e817112b2227a783caaf1e0b0efc3e74f0387e60a9a780c92116423a0a77fc8151c113bf628b891d0eee1eca77dcc6915b2003c62c4ef9822a04840a24b0984ca317436b859b14262c243bf86d715a22c8c44d4ef799fe04ca6adc69b1ab62b1453a4e718fea21d42158e709deb00c4779c30b1de3068c777c2591b6736cc07483b31dcb37cc18d8c27097e3b943114d839b0623da776c3b30925363e47b8d8f18713b8677086f712693b864f78ee09dd71c24774c0b11dcf16b4629c5511d2f1b0476fcedf086e3a5a624c1851dc73b8c6248c4518a53b9662283569dc736546244ee187ca19b40b58709016216b42a886c11dba23dc6c18407086d3b7e2038b8105d13b765c082e89db72b1453a4ed997060ba276bccf1062225c276acd1705a53b4e64c83030a793b4667a866e9d9f33fc2da4ecd906e18fc749ccef1956339c74988da9d97344c6738669016e016475f86749d93339c00989450cea0c0402c4ec78d1e0ee2622cb6116be3112762cac7158a1c2c18e828715e1346e6788970986f30dc1654dd199d60a32617cc91025e2c8412e4d199a2e14f45a287169abf2e0417485c70f2233ac5bf81df12ea357a61ccb7f03be2edc5d884d5187234646174eaf883a12ea753cb21192222c420e881b04ba399e733844897cf2e0c1748be702962d7c5b087cd1d4e311c75787c91a363742753cea70e51349e0858d269d87345c63e8c7714f52f6668088ed17b13b065cf8c0503c60da475fcda304053af6579824c9d13291c7444ebb8f6232dc4fe4e518da601dc21181730c66125c2668e510ae13ae659a8b2f16ae15bc2934eb7949e186274fce9f0f1a210c3448eb586823a82759ca0b0f062c72758ccf10c293abe7368c469d5b21b45374eab8f6624726d2cda5065135fe2e38a6f01921ecc6bf4ea989ca31dc35e4e9199de3a42624c623097e0ecc074825903460c2c018864d127621543e682e90e523124753c4cd0ad218cc3698422988b347c7368d2097cf2e0c5f38c4305d20ecc0a587cd0e52133431984230da6124c2b483571b2a3112752c7a308493a8e2e38272984b0e7c5db8bb1143e1f5439a8c2e9883136c5978b3316be2d846208c250d6e0b5c0638c9903e536666cc86389d4333ec5328b8b0bc13a7e656868901253a765aa83ef022d30f65e88cf511a9348e6208d23065130ce5e88cf5137d30fe5dc8bb717620e7c61f82cb18661f5461e8a369d3701e463c88a0984f30446078c1f853e307c68d8c269d33339c0a688191135363e0858d8e9d2f360c47b4e9589e60f52749cd2f11c53a464458d489d1f01c4746c8cf0c4930b65968cf5164232342648c2c9d17126c65c89ca9d0733d46488e829d131eec25d4e8790961a1c0a24e859a26) (q (ReplayFast.packedGroup 6 0x434e633896919512f4e633860d1951328656e82271941315e5718c5699af33dc5e98cd69cd72cd473550d1963e1e8c0cf87aca19f2c7c50085310f59433658f86010c5e1eb2865cb1f130a1eb2864cb1f05121eb2863cc830bea055c1214c43967205c44b38c42a18b2ce4279860b1885430e59c83bf04e2310a860cb3910861e3462150bf9672060c6214c4991ee07f4624868f0e9d349e47b8d2703f93b1e47b8c491d8d37360ef8dcd0ce5397672e81de9ce339c40ef50bd83be0c541cf50bb83be13542ac4ee185961fcc32b84ee986b0b2c3f987d5186937961948471018e1f246f28ee102721572770c8631dc138b61948e2d10a1392672483289b070ca41d183349b13100c025882111a13bb620183571b123bb2727c403009636243a14d8b9b16100a6c9cd9308053ba61ab85171dd228cc0364db186ae012c6d8849298a70d5c25f8eec985330a41ab4eeb9dd60d141ab4de982fe09b47778de89dcf3b9c147817e9b9305fc7778dc89de33bc4356826c9c7f09b471f8c529de70ba43c58ef307e6393a77ac2e9011e3bd44cf814a9d470ba44038ea31b0536be1748daf029542e633981310e6942de01e8672a16b11c40638641107d379e6f384709c1b031c3e48e0d107d39f673e80c69b6736cc2f58516a1671ddc28b4f038f16023c7798f02a1631e2c0478edf151611d2857c78b1516032274bce97072e1e2a6f5c08f1bd63b7a611c93510a2308c2eb4dbf9b7e24d2856c93500ba028a855c04b097e1d0a771c04b121a2342714cee31c512c763d185fd163931663d184c118b142a63d1834aa14f1e8c43550a58f4610d2851c7a3089142863d18056a13f1e8c5344c7f8bea0f6c63f509d8bea047c62c509b8bea098a84cc5f514b5425e2fa8678a12b17d438250938bea0242848c5f50545304e0b8887b18252fa60b8858b17d138660b88e18979f05c426e8bcea11f05c455e508d82e2193a845c4f304022fa2844c4f302762f3a843c4f3119542162798046a10713cc1b6508189e611ea83fc3bf07a62fa265ec3bf012e32f27a6c3bf0d323d3283ec3bf070941ee1df88c4a0f303b44d38f80a0ef03b44808c7e95e303b444b8af09d7b03b419f8ebca0eb03b417f8c58a0e703b451c507181da06f2837c0ed04b5394650087c51ca12d8e50088ef16c541b650088811e9141ae500859518fd41a65008961163935a650085131ad1419e500827ea0cb28040ba506394021b627bbc5850ece3dda5ddc5850ace2eea830c585088a3d3282fc585134541762c28a589be70fb40148df2a0b70fb42fd8c12a0b30fb41b58f76a0af0fb43f88bbaa0ab0fb440b8f4ca0a70fb42a0505187da083a827c3ed038d41361f680fca0970fb44dc504987da1c92823c3ed08e5411635d83231ca1410e35d86071e913c3e35d83b11e1d410635d828715e140fe35d8a0ca07b1aec1d0503b8d76254281cc6bb0d7d40de35d8432a06b1aec3fb50338d761482818c6bb0b4940be30083cd16c540b6300801718fd40ae300862d15e140a6300826b1ad1409e300894d1d794096300890f18b1408e3008a9ca04318043fe501f8c020b4280ec6010de5406e3008168a03318044ef50178fe611e42774d5b8fe6287c61a4eb7946e1b5c75b8d5aa02b210c4af8c12a027210c0088be8a023210c4f28cbca01f210c2df8bcea01b210c1628bbaa017210c44450099086128a803c84303ad401642186e4a0070a847285001942239427ffc46b1ca13ff65608e509ff721fc6b44ff992c635a27fbc17d1ad13fd63c28d689fe71d6c6b44ff181fe2d8a7f7c1f716c53fb62c18b629fd70d547a44fe992ca3d227f3c5791e913f965508c7e9fc70d3463f4fe1885e2c727efc50d16393f761ef8f0e9fb7059475e4fd989f23af27ebc8691d793f562ef8ebc9fa717e475e4fd193022bc27e7c19d15e13f362978af09f97208c62c4fc98b3e31627e3c07f18b13f160bc8c129f870d3c6094fc18a1e304a7dfc8f917d13ef621d8cbc9f7724b45e74fb9882a3dda7dbca571eed3ed602d8f769f67076c5dd4fb18cd62eea7d7c9bb17753eb604e8f4c9f570bd47a64fa9842626f27d3c8b701913e96098839e9cc7348468f4ec99a263b22703ccef1c0d35ce6738d130cd202dc6b94e5799f6395a720cceb1c8135e61148d78976732645d94e5b99d632ec65c8e5b1cc538c667d8b39181238c2743cceb1d0d3b4e68b8ed29ac3339c6b04e9d9a263a727d1cd0d14ed392e6758e4a9c8f340c7234fa19a0a21027cfcd0300093e7668380e29f37344c52a4f999a261d927cbcd130de93e5668984129f27343403a4f919a1a0dfa67fccff09ad3e3e67f883a9f1b33fc4924f8b99d6284a7c4cd0705793e1e67389c49f0b339c33a4f8399ce236a7c0cc8101a53dfe683852a9efb341c3134f7b9a0e25ea7bccd07032d3dde57a88909eeb339c44d4cf199e217227b9cceb10953dc668b853c9edf340c2884f6d99a608427b5cd0310f93da6681817a9ecf340c1a84f659a1a1c4a7b1cd0d113d3d8667584549ebf33ac0574f5d9a1a14ea7adcd0d14ed3d6668289149eaf34140914f5599f6093a7a9ccfb00c93d4667586aa9e9f33ec2f04f4d959212da7a5cd1714f53d2659d8788978b2f1406e4f4799e2062a7a2cd170cf53d0e68b80f69e83341c3324f3f9a1a2a3a79ecceb0289) (ReplayFast.packedGroup 6 0x43b2900d1fd14862c8409790ef1a4231e463b8d1d01be3f4c58d8ff2a3ff2c8449090eca3fb169c1c891fb9a42347269acd351ea947e66f187d8a3ef150c2d383911bad47d60079176a3e731748f551f1a17a387c6cc51ef964647b60a68f10a3d715bc7e3511f98da447a5f2d113156a3e0a8b4cbe522d147a659b8d8aa3cf3e2c8f2d09110e1478e14e90d8a3c3302404590c4a3bf39b431151dd988a188a8edcccf21b147663bf8b231fbe211478651d78d663e0a8eac53721cd474e3118dbd1c1623946008c2322bb2c948ae51d195d62bbc6e68c36a39f0fec87551cd9c52387a8e5cccd11162f3476651c9976e416a5e2cc6d077e0adc5e251c79e8635dc5dc51c596fe42ec72e8d5b175627ac61b51c38da62cdc7768d8b1b2a188a8e0c3311a4146fe3348c1ea37b19a47cd51bb84f625d480b8eb6a37337ac75586d31852108c76e8dab1b852d8e6e68c36a36f34bc86d4d818b2e0b947aa8d9d109a377a6e5d0bb1cba2eac61b4eef9dde07fc3a48dca9dbf3b7c007856f1b01315662a8edea3671bac0d88975199a46bc1be91b2a36b37fc751918514ea2dfc8da8d571b1946d685d8ad11bfe46d485d914f15a231a46488ae5088e318472e91b70ef229c4831902721da04bc0a0906916e22d8a8dbc45d18c2111c31f8cef15a231a46488f751e3626542a487c3108a43b40b783490a0a21c48398c59163a408c813909116822dc48688719154e43c446f87552336356c66689751abe146c8cc83c119f239348db91271c7619647f551b7a05a3214693837d19e234547f551b5986e2eac72e84b91242053487683491d4a3dd28d9cd49195e0f048d8ce4d1dc946be31f8ccd12ea437c6fc8dd0a2a342f48a851ada1223cf463f83bd234946ae8cb8d48a353380c6df51a79d5638fc0a38deaa34b0fc487d5171993a45c28d1c8670496468676c8deaa33f1a4479a519d97ae38228cdcc8b1e7946666af851b232f41541e051959742444a8c9d0bd1ab146466d58fa7215e463c8bb8ed8a31f36ac7d390af001e3b628c6d0b71ab1460e85e9182a317333c6b251899cba42ec5728c36a30730d48c18d5aa30f333c6a35185958e29d28c1cae51b993bae7568eeb1d563e9c76e51819266443a8bfca670dce3c528beca4316b61b242928ff318f243ba8bdc6611ad145e664f910ea2ef2b646328fc69e171b4c7858c451c2145d66f984291ec539162a18e44a2e72cdc72751719f3e391c24c90d4a2df355c6c651699b7e45a28b6ca430a8641cc68e8e7d005632547fd516b966e362a8b4cb371b25459e4268f58a2cb419c20851639b7e45866f08e02a2bf42bc8aeca671d11456e5bf90bd15de2bac8a85159a02e3b845d590b6a2af338c04585971ed1455659a8b2f226642ba8a9cb2f16623ce43ae8f36a2a3356c61a8bab1b99453e577914f15d62eac61b8b7f2175453e5bf8e5ca29b2e046ff514b99463d428a4cb8116fe404a5f3cbe71a49451e5758c3715de2e045bf8daf1b9a45163078d9aa2872bbc6ad8dcd170236646d7912aa28344e45778aeb15ee1d646a18df7002622647c28c3b172e2e7435990b7201a30d45d18ba51ba144fe5b08b5f227b39f470e8be7981a34827d2ce291c3e36645778aeb1a523e946c68d571cfe2f9c896d12d1b993ade5be8eb6a27742dc61a51399d8e20e47388d99226f2f9c895c60f1c3d42e6269851b1f0631446e84fa59a522bbc5758fa5225642e289accc721bd44ce0c88b1b12f144c6663829d052644be86f8d2b187944b685e912b975635626f0cb6116be150c6eb4d039a0633ac6f04df199f632ac6f84d3f95e6334c69f4dfb99de32ac6fd4d7b967233ec6bd4d3199ea2f446984e838c36339c5938e831cd2226a740ccef1d013a7e6048b391d3d381e6898e069c4334347104e1b99f62ce470d4e5599de331c72a4dc7967230046e34d5599ce33bc6aa5129992233d41fd85ee9d13344c5ab8e889cc3344c7304e158a4633ec70a4d4b9806352a789cc6b0f460034789512798da17d43b586fa9b772d940b88a0f1b75449663680ed12921bea891cc6d1402176c37d51218b0a26bc5e24f6d95e6161417d8f6ca23f0fb42418bc4a23b31b435d805f0df5446e63586010e8e3c4a88ccc6d0c02105c37d511796ca210c26f8dbaa22b210c3f18bc4a2272bcc421890b1ed9444663581fb1e25443e63581ed1e2544365b2813f1b75442e5b2831f1b7544265b280c11b75441e5b286b91b754416579881f1ed9440e579811b1ed9440657984bd1ed93aee675879d0a363aea769cc8f1da53ae63dd8ad91d7135166778ccf173e32ac67386ef1236351416a4e7b995633bc2918e7a9ce72e9473950ff9a2a06ba5eaccf917aa06fa87eccf9126d43ee67b8104a1f333dc2c44dd5966a3752721cb351c8543de5978d090abd43d65978d0903a143ce5978d09136143c65978d09074d2b7e6748adf11e143be6488cf500e543b66488cf5084d43ae6488cf504b943a66488cf50bdd34066808bdf0b01439e67a8bd10ad9439667a8bd1137d438e68883e0a1c3342c5ee8652a1bf32ac67788e29adf33bc6b750dd995633bc4e64d6599de32ac6b250db99de32ac16a50d999de32ac2bb4d7199ce35c267ecd0917b609e25ebcbd719fa2f843f650d797ae33f45f082c0a1ab34045718a409953319c421878f1951)))) (q (q (ReplayFast.packedGroup 6 0x3cf47c589d915bd4cfe0e0802f17d14cf609290eaa32f331c74952e18a46416497091b8a34f46e48d38523232e44d299dc01f21994ce67b488ed1edd4cde643856b1f154cd656893331cba355c6c65333829a24847415331876e3caa997cba1194e27a4889532ba6563ba2996c9070ad6479a995c84d1c463d3400951e599163c048f28e86a3cf322c8f390e8a60347948cd52dfa5be4ca498e930116fe37fc963916f25fa2e8496792caa64b4c947c1532996fe4c42993cb9f18754c9674a8cc9001630f2991cd1d005639f2990cc090d12310a98fcb911ea54c766ff8b7f25f74bec6ad5301a5be4c045bf9310a6034b7c9819300a1272d045b883370e3243ec84990caa6372e1c7b0531995a62c8c7ba8f1b108a228c98bcc6118d22cb4811902725da3acc98acb7121e14c4e6cb8624a6232b946ff9198a61f2e842218c0b261b2f3c882530b8dd63b92984cc6525d94c1e66482930dd630f4982ce591ba14c0e664863f25ea350c5578e78a6034c046ff8ea322de328c96491b9031a2c8c9818b7f097239746ab8d8ca6074c0c3bc8ccd0c7e418c97a92e71bee349c44c86eb1ba14c0e53a8ad116fe48fc72e8d571b1944566369114a53b301494e52f3828e0a5c82a516fa2de4b52980cdff1dba4b1c9648c2926024bcc97c530192ea18fc6a48df70c7e33346ff8edd16fa2dec44c8faf1742328c53a8ad112ea35246f193011c1644144f492dd1dcd4c065d089751a9235f41998de319464b247758a7515a24b8c882914b13d2341c7738c65076e4bb41bb8f29168e3c9a97fcd5d25a94bf669492fba2de42ea97cc97525ef18fc6a452f592ea3522979cedd16fa2dec3ac8df7201a328c5d08815220146666ae8e5ca5bb3194978c3b71f8d4b7e6ff92df25e2355c6c692dd1caa4662978cbab25aa45646c652ef994a092c7a852ed876e4092975cc0517714b8e451831707063b8c71f92311b9e36fa962c857258946666ff8ad31dba4b2461492c71d46111c8cc8b23236a3a8c6ff8447164629d497292e72366349a8ccd1b91bfe33bc5bf8a4d1646146c22e863f23320c9c8d392e310ae349c7ba8e6925cd4ba60dd8e0ea5cf321489452e598c22b4c59183490a0a3a9462c9023204e3c6c1db8b6d114643c2772c3871dc939564ba8e54a5c729346a48df711320f047268759199a0df47728cb1195e3d7c80989f9024e3024860527992ea146c31f92791bd94b866148d0b02a6173471f8ee910ae0c5c1378c3ea5bf37fc9668d571b1a4b749638b9f259d4b766ad8b7f21754b6e70582d71c5e32646d252d9864e415296bcb7f22a14b5661b8b7f21754b4e87492d18eba43aa967c79d199a3b32966cdff259634a46ab8d8d16fe42ea965d1851d6d4b266ae914ea58f1b4c2118dab1d2e42bc7558edd1852453c6c68dff1aad45666ff8d56a27344e454b8aef15d64562962c3171e1945de0079176a587215c78652c18a923c3295fc84f16b2443a95ec3371fa54aee2838f90a57332bc77252b78a863a746b38d1d0a96303470752b5999236e472c8e4aa567426c7b852b19116436a957cd9f1c954ab62368999253e419c79152ab8d9232545429028a553280c7875273997e49ca953c0a51e794a964f88f3ca54731647ec52a1a2261d6294fc54b07de38ea94bccc70b564a5c768529d8b562ee294dc54b083a3c8a94ccce1222d4a5e72f8bb8a52b499c6135293965e2cd4140529198ea04bc0a08eb316e238ea947cbdb17ba3e42946c8570ee2311a945cd51177148866c68c81191a321473e92211ad54a2656d8b2121de43b463c8c77025e3af47ea8e3b1ff72d6c7fd4efb8ef229c48318efb204d4a1e6838d9c9aff35fc75fcebf17714a068318fd69df731dc87751cb9116472c77d928121bd45ee3308adb18f231dc8bd8fd6a50b322c87452838fca318c8135281922216847cd8ebf1f093bee6be8d430666004c77d8f9aa4ff0bc43b880cb188d375e2a182191162375a93ec219116238ea93dc87121223cea93ccdf91a9149de5ad916c97cf39241c885a717cd34fe40a8ba11a7d49d665b9112a4e70a4c61e5271a1ca20947cd526f989e452a936cc0324d7336488b5269a0b20ed284bd09709f93db67b684e0a4cf34ec882526590ae3c42930c6c916b62a14930526385e23c92930cc951fe5497e5ab866124a73254929525d9a6e141a92dc04524b33384884522f95b648ba92bca03087a3ff292acc9916ae1214929c7231fe5494660c8f629a6334c47ae524f834e4392926ce2b1eda32dc768524b991e3cf2924d0e9248f26547ba524595aa0a6c78d5243998e3b42920ccc71da148fe591923d829a3dd291dc867229548e606f8b551fe534e669c8e22a46f152c1f791faa46b05bc83186af1e7e3c7c34886c91c7548ce5908c8b21dd48c660291bca45f318c3f28fd2a45b13d4717522b98b6480a914c2c31f29489e8738d2b23c53c1e7838cf0a44b3174911cad923d5488610e91e2a43f3e5c6a891e29c27384c6ce521d9162486e10c91faa4333d7c65d8f42a42f152c1f78917227948563b88f22a4272d5c6c2520f8cc2483a908c485193a3fca907cc5b15b63f4a900ca431822303c8fe9200a41b30446078e49240e3492905cdcd15ca464a904ce1d1cfa481e5ae8d20a40b2a5c770901715ca42da901cadb144e3f4a900d2011642) (ReplayFast.packedGroup 6 0x2eb49ad935d1e7a3b647718647194e316467b8baea4cf2b4462e926726b63b64737932f0e8940e68e881a70c7e37946e190390efe465c7e38f1b1eea31cc6438749043619241c185490f8621147ef8d6b219a10147f48d1519e239341da8e6ea07318fc22e81a715a22d845af8b2f1662331c62e8eab1d5a3ea4211916325c24d6c9ae8ed91dc639bc2cb800b076a38ac6fb9135170e42b482c8d8309da379c6059258a06f39fc6488c8b164240dc5d88bb7186e387c6cc91931b9a4b2c5689332a06f30a45778b5f1c3e366489692cb0c362b449b08f3d1f1627649b28f1b1eea26542a487c3108a4a1442b816f0692141443890372072429462c8b1d20da2b7c87e8b41219a46b4553869520854d96590870b0ef240dc831912915bd4d8e59092498efe290c92453619642266432390631d4a49228cec5231cae38548a44bb5976a054c2cb919ca6bf317461e92670e8a4d6c9978ed89c33331c0d38c3d178b002c31f8df726954b8675683eb13e242cc771823525c1379631f81a7198e4d2c6a18aaf18792eb65d08bad17a211344138ed9194e27a49879103220a37945e28cdd1c314d764518f1b1e7241bc05a535b876e30949acd0750105315e6058fba9dff331c62e8eab0da6108c6148bb1176e2f6c5ef8c39186e363470f8d9923263734965934915a2166c538806f204a18fc8488cf7266e35ac6b6933b1a863c146fe913526962e1c8dc8ee525da32c46578f6f1db12ebe5d088152226440488191050a524204843881517422ebc77f875f179230246058bd720fe304c14b8a7d0aca14dc312512da25a34a281fc0b925193e7611a85cd20b141b65688f1b07e24092970c5cd24d1499e5d08eab1d5a27c44138ee31db220547378ca724cd49a69348e6e967b4b246148d5d18714cae13d8b9f1d994cee5578c3ca6932c8c568814d0b363dd291ecb2315a248f296fd2df26922dfc99d4f499a663da262dcac313d6322c62d8ae523363e2c4ec882713e22b7c8d38786a32f1dfc1328fc726533c6c1f88f3ca697331c9a5533ba58e37fc6ab8d8d217634a499d92cb173e4ca422e8a7515ae31a462d8b2d15d63b7431f827b232e3a8c64589eb16423d24590827b0c7e2e7c71180131a86351c6608d2707f6479c6748aad26553d268dc8f4913e2466c4cc86470f8e418c62c9027189643a43a480df219a2ba27a4d31704f62e7c22e8d271982351c6a180131c452ba60a08eb2a62f316c59089eb19162b5c6348b2d07f64b9c8f383490a0a21c462c9023204e4bb498b909121e20c841158f3d16de266c48c8ae90f4614547a44ae98d2a40b28d3cad718d22b9c5969023204e43c45b7911920594b8e56b89430ba633dc68492a2a5b329f496c533b9bfe4ca422e8a7515ae31a476e8aeb1852316c59692c70d3a2c8c31f933b1902322c6438c8f1d46349c20292e30efe3f4c7e38f751e36215c42291a71fbe228c1c183b70e924d5a971c405034e18fc591869d08ba2b5c5758c291dd6382c9718405034e11745758c2915d21c2c81d903d1c862cf4737913125c20ed259ecc5b15ae29c48128cf70d3a409c6848ae90e1640ec721806f212240dc31f8ac315ca2bac6758b3d066e037c773906d10ae469c67d89f11d522b7c68290e700161d145578df7201234cc782907b1aca377c6788d9d02ee3e72836c06f21221c2c81b8ac320da27c47548adf207e40d462b8e3b030204341588fa0a0db40f431f91a7140e41b259ed02519ee382c2a18eeb1dc62cf431f8523226a1d641e08e4d1dca36f46588da9181200bc8604b3da3724bb43a48ee71c6a188c6c48c0919c636fc70193531cf94b8e7ba8f1b10ae38fc8d3927300160ed46ba905902a64b8a99dca7516461a7456b8c6915864ca476e8aeb1852316c596933b0c7e11740d38cc7167a2e1c897533b9d4646d49a88f751e36265442292850692141458e8c59204e2d045b8933aa6af2dc49aad0d107b243c2836ce3b102241b29a9ca891aca4a966be90bea6a31de49a7906325cd2cf631f8b230d3a2b5c6348c5b165a2bac59e8857108a469c9a88ad718b629c403792a5262d4d4678d931911461f1c79e83f1104e3f2c62c906907b24c547ec4b3d967a18fc591869d15ae316c5748b2d15d63dd4385877914e201bc81d903d204e40948488e431f163cf44ec8f7f01be033c4f882391c7641b48d34b3d8c7e2c8c34e8ad71586316c5728aeb269e3dd442b91a726321f1c3c39340a54b4244952506d82ce311a7bfcc6911be4264811901920ca43c45b78b6d16e231fc759869510260c847bf8919133641b27bfd0fb1efe2cf47a5534f98b62b94385806f206e42449a053499bfe2dfc9a45275902a49d29a5d34b22694d3686f934b865e436299acd5121b149d661d8e8124ea2ad29a4d349175630dc85d91591b194d2696f916f25fa29d49a49335106e29d462e92c722de18fc13d8b2117423a4c6608d2707f64cb472e8d571b194cd6751827b22de20dc9638ba11f06004c6a1863f22694d269659349266a3a8c5688c5d258e3b742cd923f14e201bc812909118ba4cdc69392c9185249cc3a2932f1dce0edc8dc8523266e44c469353499cba355c6c653479ee63cac6748cf920a9360620c8d80a68b09ec6638ecca4bb165c2e68e2324ba3d6a9a1c63f173e185c71180130406350c99f8d6ea683)) (q (ReplayFast.packedGroup 6 0x20549374e079c4a38b46048e06a5db18fc86f52e38a3636e472c8deca4df328c93791029b4336bc9b193031cfd459e6d7860ea06f1b4c2118dab1b5e4b7c7d38eab167a4b1c81b8b9f22ce36844f593451cfd368636992c725be3e9c7558b3d206e459c5758c291b42108c6d58daf0c1e30e46c68be117b64b8c8dc92ed1902322c6438e7f1ada351c6a18aaf21cd4bb65f08bdf17b62b5c5cf8c5d1d563ab479e82650c8e1f1c62c92ed19ee1d2476c91491b2630246718241055e035c6be8dfd1ede32dc6a34bad9bb638246b7898323394c5e694935f15d62b9470f8c291b322edc6e64bff9c9a33c418c8bfea293303c6088e451c0636fa5ffd0491c9a41546788bff17a94b8e41b8ad7173e317430b8e230e9a2ad46a092e31c12302467b9149204a4b643e38ce91d5136862118dab1b5e2f845ef8bdd17b63e9c7558d071b420fac41389f121663b6498b89eb175a39fa98bc60f18ba4c5c56b908d190e20dc5ef8bdb18ba331c31f827b1a8e1d646f18d331b6e36742378cf71f5a409467487c71f154c5e73f8c8b262e316c8d387c6a2cf4b1c81b8b9f0da6108c6d58daf0c1e317496f8fa71d562cf4756916722222e7c2118dab1b5e183c5d88bb7186e387c6cc8dcd120e4d1473f5111985231148a78d8d16f620dc8888b9f2689444673f8c8b031e444441b84231b5636bc3078e1f1b322e7c7d38eab1d5a341c9a183eb089a209c8598ed90c7e09ec7668f83196e333c3a68ab5227e34cc99791d1046a41542378e03202636fc8ab8ee2a687108c6d593431b8544469a18dc30c7e09ec7668f831982333c3a68ab5002635ac8258d411a860fec6b78d0f222231741db8c250d02020c84f9071268d444676c911104ca03e47b98ce9155a41548598cf9142a3cac5eb8cf71c12250c2cb8c091b5144466878fa9215a35045908de122c63b8c6c185971c1a42d48a48d93054a1d2464b8e2d024a2d4c8885167a58e40dc5cf86d3084636ac6d7860f18ba4b7c7d38eab167a459c73f8c8b16424c3c5da8b2118ba2ec45db8c39186e363470f8d991b9a2484996932b1ad52ed6614914f1b1a20dc5da8e1f1b3220dc8a78d8d16422e7c7558ead0846341c1f5882713e242cc76c827b24ba09ec41b8b9f194e27a45f2525da3a2497413d8cc11d9949766b592e71486458c92e8ee2976b466c4cc906304f644a46b58cc11a8e350c0098e22a61f1b4c2118dab25be40dc96393431b8544468759073222142d6604808b0ebd38362a18b6116be383460690b4975b2e7c9a2535fa6be30a45778e1f1b3244b29afcbb11b36464a6e9d13f1c054cae660932aa68720dc9a15167a58e40dc5cf8cc704f63b3256fcb9f1f3a1d347c353618d123d527abc63f2695423661c8d8d17be2f746b58d6d070e32fc8468db70e8a39ba6dbcbdf17b634cc809808b1b39423649c846f08ca3d64678908d089d36866838837173e3e9c75584231b56370c30b8e231b421d3455a8013115636dc6a08ddb2166174c4268c091eae3d4c5fb9148a06f1b4c2118dab1b5e183c62e8ac325be3e9c7558b3d258e40dc5758ae515ae387c6148d99176e2f6c5ee8bdf17c2373469492cb0d3a2c8c9b086d3084636ac6d7860f206e387c96f8fa71d562bac6148c3915ca36645db8dcd1a524b2c31f869d1b1a30446078be117be2f745ed8ad718ba2b0c9638cc715be331c31f8c5d26961d641e08d431a8236dc99d8d6d190e40e43238f3d1f16341c67489d922ce42ca56fd1b915be331c31f8b230d3a2b5c62e8fa71d56341c1f589f12166374c99d8d6d190e465c7d38eab1d5a097c7228e031b7e3e8c7714adfa5c23cf47548c8719d235ac6b6933b1a863c146fe907d1aca3b946788cb1195e2fdc83f8bef15123dbc87f8ed91a0a4bb456f53619cfe322c9a893611eea3cf47c5899510ae341c67489d9250a38948598349142a3d6481c9081014d2b7e3c38adea5c3191c3e38ea52631374e6a18dd3226a2e2c5c38f58a073316467b8e08a06f1b4c2118dab1b5e183c62e8c6915864b7c7d38eab167a40dc36984231b5636bc3078c5d25be3e9c7558ead1f524b1c6558cc71dfe2bbc70f8d99225a4b2c568903912ee4b84663863f2696350c5578e78a5c3370c9708c5d26be3f1c1db8ed9265e1d1473c535f97422d845af8af717a231747558ead22c63b8c40a935f0a6e0a4c2a28bad26b63b646539105261e304a970d1d1034e30f400583b51c56117431f90811bee421c89a8d65170e42b482c92e101f21fe47e38cf70e920edc76c8bb51dc636fc6878c450c462cd45988eab1d5a108c6c483951512348c7018dcf227e0e0c226928d1e5a38940c0832d21654b865b08b5f18ba3aac756842322c63b8c9708d8309da4d6c6f38ed9181612d492c503995a22c8c2118dab1b5e183c70f8d99229e36345af8cc718ba31a47d3903915a22c8c8a78d8d16be331c6558dab1b5e183c62e8c691f4e2e8431f92670c7e4d2c6be8d43155e2e8457b8cab17a2410c29b854518ae3f0a821ccc71879499e6e192670efe09948cb8fc71e363dd46398c8719ee1d241db821b0c920fc41c185490f8621147ef8d6b1ada3b647548b1f219227a467490430ebe3454157905f19e1499e5688b23229e36345b08b5f165e2cc457b8dab1b5e183c62e8fa71d563ab48b192670a6e0a4c2a28d6d190e) (q (ReplayFast.packedGroup 6 0x4de47518b210a3638d416b8a430dba2eac6ab8d8d25aa31846228d95185246cc93c91af1a4e341c65283fb25ce321477390eb15fa003c7178c711a3e34845b9803f1dad398e71a8a43188a36546148eab1f4e37fc6ab8d8d14ea40dc57a8d5b244a46e470c8ea319162c848e28b091cc54db66228d9518523aac7d3936d1c6a4c449b48dff22de2e74967537f8a3601c422e8ccd259e18fc6a38bc70782365c82c8c1b0c494df66308d0718aa1b343f2800f25b54dee53a903726e64ddc6ad53798f3a146c81b8cc91b722abc6278dd1194a45dc773537798c240dc56d8eab1f4e2c8c8bb8fc723d63b9c8dc818d26e2111c95a8ea2a6e31dfc56d9370a6eb43fc67853738efe318456d869d16463f1c9b8cfd3119a3c6a9b4ca4326da31146ca8c291d563e9c988931d1bfe355c8b78d8d173a397478093451d454db671a8a4326da31146ca8c291d563e9c9888dff25fa355c8b792cb1b1a328c5918e5d19de18fc6af8d43155e46bc3758d27184e4da4751536f95aa0a6c6b0536d9c6a1dfc6228d9518523aac7d3931d1bfe4bf46ab92cb1b1a29d49a48e5ca6d72d6c7ef536989724b9a907ccc3241d4d9e6648e78a35b368c60f4b0d9eea2c3487450fd971a37428fcc02b23f5483e3758dd097b312e48f7504d956a34cc3a6904d1ede2f647b44e6d9d4647149078e6ca58f331c6b2503796fe40dc66692c6a4bb391447292370a7e4972960cb231e42359c58d92c0a0db35b483650439c8a239438c923724bb299c6b3506d90ce39bc6a68fa2a5bf17545dc4e8f8c6e3a3a69fcca31a7d2ed631f8d490eb235045f08bdb1c121a2459d9012a58f40dc9638bb5173e4b3a5dacbb525be3e9c7558bb1176e1b4c2118dab1b5e183c98b8e1f1b3229d45f08bdb206e2cf496392cb20da4b7c7d38eab0da6108c6d58bb514ea36bc307931725962b445f08bdd17b640dc96389750c7e35243ac83c11a8637dc6a08d3d155e226492e877f187a130c4128e091dee33dc7128fc7258a31948218dc2a4bb3e9c75589750c7e35246fb88991a862abc6be848d078234f43ac8d4115a22c8c5f08bdd0da6108c6d5925d187a130c41291f915a22b1c5628af717c22f6c7d38eab0da6108c92c932b25de3b64632902519ee38228fcca711dee389442b92c51e1a370c1bd919d10ce4caa92eceab1d5a3ea48568c0f182239144ba863f1a9235f424683c11a7a1d645688b2315ee2f845ee86d3084649748dc91f91d563ab46078c111c8a380c6df89750c7e35246fb88990eb234cc5688bdf17b61b4c2118a7100de4c2484a8ed9194a37ec995934321fa33dc3a48f6f19c6364a87ec8a31e522d1c79351f99eea3c6c9628ce5070638949468e2ca0db39fc62b906d24ce25d431f91f91a9141b67558ead1f5242b46078c111c8a4b2c5688b231872363457b86d3084625d431f8d490eb235f46fb848d0666226492e91b920da1de4538906326124b9c76c8d6b194a1bac6e8506d9e364b141c18e25246238b2866c27d05ee2d8a5d7d067148e359a62bc4b9088e2d8a821ce4b1db1499e3bf8ad1247a373461b8e0918c233dc7e3525990321e84815528d8cd23bda6c4cc05091e307a787cce914923c3c25890b29bf73294675824b1bf549767558ead181e30447228e031b7e35045688ac7158a2bdc5f08bdb0da6108c704919d19ee1a241728d0710ce364c76c932b193e31948128c591f9229c4340923d1c5e0cdc8204e07852e30e46c68be117ba35ac70392731716002c7848f8ea58b2c8c9624e07987236346b58d6d24e64c1c5578caf1e0a4c2a706cbe117ba339442b8e25028e41840d58f8ea19720646e9c7a116c52ed65da8a74a06f2dfc53a86d3084636ac81b8bb51b5e2ec45db8dd29ca7045404f918c978b42dc4f58d58a11b323c9aecf3d13b23e2a6e9c60f1b36460a6d0caaf189e3c147b08caf26154cae6088c0f1c8a3ab47718e031b7d2ed696f8fa71d561b4c2118dab1b5e183c98b9037167a4b1c61484231b5636bc3078e1f1b32456c5da84231b5636bc3078e1f1b32456c5978b311f4e3aac5918ad1265636842118dab1b5e183c70f8d9922b6341c6128e1f1b3225d48ad4da19b424d6c76c819b2166374c9ae8525260639fa6e9cdab1b5e183c70f8d9922b62b449ad8ed902c2092c5998b311d563ab477191630cfa06047d08dbf01b2374a6d0c975084636ac612532b884636ac6d7860f1c3e36648ad8fa71d563ab46e1932b1b42108c6d58daf0c1e387c6668d07211936866d08e1f1b32456c6648bc51da1368673f85251b42219c4a586cd1dc63b646328c41235136866d58daf0c1e387c666908ca6573aac756932b1a0e219c4a586cd1db236846328ad116462d7c5978b3318d231e46398f3305ae274c3408e5322c63a9462c8ee31e363dd40ff8719108a432c8344da1999a06345688dab1d563ab47d48da122c63b8c8568eab1d5a458c6328c4115a22c8c5978b331b06383464c8f330d023a9462c8f1b03fe281c38c8e071b254cae0c68ccd0c7e437c3ac8d7d091a46725dad2cb173e4b3a968c3fb25a244a2987ce0d1b054d6e632935aa68f37dc44c8f5e984b333431f90df24f237dc8a388992295455e1f88fc6a687341c7558423071a168c8598ed9149244466528f5ea11b3664846818d229622646fb92eca11b49e48e851499742) (ReplayFast.packedGroup 6 0x2d5c93e8a671e29446667488d32166213482a52af8c7e09ec41b8b9f1aaa35c4957874d1ade0a9473a51a9a3523b8a710d37b1c4244625a3cd432687004c9a84dfb8722169c6f352fb96ae18f47914e219bfe45bc5ce92ce97ef2fdc87f4f47a0c63f32609cb9d259d4e0e6639382a55f350c009938b906e388a943cb9d2689446698e91191bfe4dec943916f173a4d12943cea3120e47146ab8d8ca6a320dc7c24ddf836233049a6511998ba37fc964903715b24dec8b78b9d223246e42b790250a0a38349a28ea2a23337fc8b78c5d1dba4b24614903715b22b1c5629119173a4d1288ccea31922322c706816f069214144388c5926d2424467b8ee71e7a341c88c9337208144666538c69158e349c88c8cc1036240b49a68c830eb2377c699809b1ed138367808d5d1cb94dee53a937b1c1a3e9c75586d3084636ac6d7860f262e4b2c9ca8b2315d63e9c7558c290da6108c6d58daf0c1e387c6cc8b3d18c240dc56d8af326a20a6c2b7902514e23c6c62b87a11cfe4a1c995535196462bac7d38eab18521b4c2118dab1b5e183c70f8d9917c22f7c5ee8bdb167a318481b8adb15e6370c0c6935118ae1e8473f932b19924e2c43392af14e24b0c7868e2519ca051c7c78df51eb54d4636984231b56370c0c68b2315d63e9c7558c2917c22f7c5ee8bdb18c240dc56d863f199a352473d83c1126234f49a88a7125863dd47128ce51d9d3836988937aa50f4a3c6a68c26a55f4da49a88ed9255e1382767c1471f1d4d469b490251db233dc4a58d9c9aa7318456d8aeb14e2354c3309026a72b3aac36984231b5636bc307931725962c8c70f8d9918c240dc56d8af315d6460c34e9395206e2b9475586d3084636ac6d7860f262e4b2c70f8d9915e6460c591869d15d630a472e863f17c22f7c5ee8bdb167a36346308ac315b6148c9a8863f0da6108c6d58daf0c1e387c6cc9183206e331c9a58f571cf635b42618825078224c46438d3d1d9e29c40379369204a424476c8cf7250e3cf2767d2c31d9e38929a8ce7f19164d447ba89951c1a33a48f35395a37249162b79245188742740374ecf828e3b3a77fc18d10ce37b29a5ccc72696350c99d52a398c22b6c9518f1b14e2409440e9026a547318456d820d15524a8a9bdca7526f63e9c75586d3084636ac6d7860f262e4b2c77f86d3084636ac8a38aef1b5e183c70f8d991b9a310c6ad8ca3229e363481b8ad916464e5414d856f1826221c5388f0d1bba45544ca87c3235e294c67486eb213a35ac6378c771e8d4e565778fa70da6108c6d58daf0c1e387c6cc8dcd228e310c6ad9037272a370a77fd37b1f4e3aac36984231b5636bc307903718522ec461b8e1f1b32373477f8fa71d5630a45ed86d3084636ac6d7860f262e4b2c81b8ad9167a2c8c7108fa70da6108c81b8a7100de4da476c8eab18521b4c2118dab1b5e183c98b9095259640dc97d91b90ade0a6c4ba8ccd1d561b4c31f92f51bf637dc995889926863ca45a38f269c434df474c936f1cfe4cac6e18cc91c413bfe7d38eab18522ec461b860f1c3e36646e691831f4e3aac307931725962b6459e93331dfe39fa9add35b1db1304e2b78b35165e2b6480e8ddd12f14e560c68b2f16662b646d593951db2003c6328c590d0231346838c24a72b06344a58c24988731747d386d3084636ac8b18de116c22d7c5778af7206e2b6462193950da6108c7558dab1b5e2cf4609861b271e39fa609c6d3084640dc56c92c31c4a2c8c62e8eab1b5636bc5618b3d1d5a3c6c4c581ad1dc6304c81285050f8e1e1c9c78e7f19164e429cacdc3053615bc84e8a531bba45529c9c02f25494e469739340a71f331c73d800b1da1304e7558ead1f5233dc00783d11db2364c65384190222338c7b490ad1262050c7168d751a96304a621cc5d15b23e9c7558ead1f5236ac5389369204a3b6467b856f07a2329c6e18d9319c642b46c1802f1bce026c6038c430d0a050c7b7538d8722169c71d4f398962264479c4ec590ce3d6a9c5ccc917b6262c9958e2190ce388297dc975199a39ec44c8e4aa6f74dec53a92fb1bfe3b7496590371a3e3a8c9648c29199a25d431f90df1bee22649c091b9271615bc56c877914e2418c8128c771cda3b129c5d37d1cba355c6c653899afa4e1e2468f531c2a4e160178fbe9cf737dc73d8d65005e422a9c1cc3d20ff002c5578df71cf63594017907e9aa71c2c3bc9063161238ea7b6cba1194627a47b68d52a7034e049be8e5d1aae36329c0ca7126d2392c773536995b2003c6329024a5872c8c09a92c29a3f33244ba863f21be350c5578c26a6f3324456c8c6916ae20ac759850521d94dde4339148a6fb12e491e4e6d9646248425c90e8a6f737fc97e52fb9bfe4bec9b692cb26f636346ff8d56a6f737fc9648c5d206e2b6472e93490b364ccc538806f1d464094848856f266e46e469385232261398e2b78c589bbf350c7e24f6f9ed23dbc3158ddea6db37fc97e4c45988a36546148eab1f4e4db45d58dff1aae363485d92d51a5229d47318e3526f64b2c736903715b638d46de879d08ba31846228d95185247ac8dc937d1d76226474a8f849cdb31146ca8c291d563e9c71a8a75206e356c91291b91c6a37fc6ab8d8d15ea38647364e63988a36546148eab1f4e34a453a8bab1bfe355c6c692d5206e38d473193772596))))) (q (q (q (ReplayFast.packedGroup 6 0x4b0c61f903d0e154d96645806f21224d749b28f8aa753262c29291551e3641bc3b1539f9b860a6c2b7939ea6b3341c76c918f18ca4d6462653919586356c8e28c8b27214a0694090e8a68f411c9a393a9164244bc7514c519dfe31449a853a9a68e40dc8238dff2752355c6c690bb167a3114677863f04f644bc75193ad18c23aac9648ad915862bd464589eb1faa4ebc13d863f09a64b2477593510e9a004c69b8d430a0e351c6b78ddf196e32e40178d271b5244a42829283204e3b9c684904d0832132c7ad8bc320a94ebe9c88deaa75b356c6af8d4300264d429c8ce630c06191c1a49390a25f069c8974fd598c22b6413e8a271fae3f54831938d21dd4eae6df8ee2a753411c6ff8bab25aa355c6c653a59aba42ea9d1cc5d1f8d4d1e82392cd164637fc59e92c9206e2b649a38b1d0a36395475184471aa64b0c9958e3f18aa46e29a3d0471bfe2eac96a8d571b19315631f8f0e9aa7318456c8a711aa64da48128c811dce15bc65291b918aa25d431f934726992c766ff8d571b1a42ec6308b2d16464b2481b8ad918d22eac8a98d5b248a46e470c8ea31916354c7ba8995108a4a141a48505163a316408c9026a48b2b649225153a1764b5434e8d5aa08f411c53a53a196b62db4225532b95b24caa9bccb2125cd4e3e2d18e2e9a3f051c14b8f8e9edb4cbc0d0818d1eda32e47255047a08e347c3ce8ccd1a8e350c0099350a3f3482464690ef161247e27d5ca89133a404a9bdcc371b363732951cb23247a4a8c5b1534389c2367c7af4d1f8da6108c6d58daf0c1e347c98b92cb16462cf46ff903715b24d0c24e877f1bba4dec81b8ddd0da6108c68f9047167a37fc9a1818d199a18fc6a48df71132392c8c8537b9b860a6c2b7936f22aa3f1c6148c61176230dc70f8d991b9939ce6b58d8ca08f347c59e86d3084636ac9a19395208e1b4c2118dab1a3e2cf46ff903726862ec46d7860f1c3e36648c192251b86290c73993a726f539ce36984231b5636bc3078e1f18724d0c81b8d1f167a37fc9ca8bb11b1a36648c192251b86185c5218e731a3e1b4c2118dab1b5e183c70f8c39268640dc56c8b3d1bfe4e545d88bdb17be36346cc9183244a370c6ee863f106e185c7ab8cc70eb20f046998faa9ce739fc6458b21225235ac6ef8d4300264d42823cc29228e450c9cec6d3084636ac6ff9037244a370c5ce939ca74f3d5c6638d43155e3b4290acb57164a48529bac5dd19ba3d9a7d5d0531c9a317413284231f8e464467b8d9d1f56341c31585dd190e3aa46b58d6d19d24b649ba537b9cfe27ac7808b629f573e2c79e935d19d2341c8598d9d109a34cc7d55395967a37fc7d386d3084636ac6d7860f262e1dfc965939526f62cf46ff8fa70da6108c6d58daf206e2b643bf8bb11852450c91291f51b863b649618e251646290c3bf93a7028e31747e38cf70a4618fc7ab83c11afa411c979848d226239cc3158f54a74f39fc30d924725094dee61b8e1f1b32460c9a48dcc9a3f347c7558fa726f64c749888dff182645ba8ccc9212331347e7558fa726224db49658dff22de4dec98e93431a3e3a8c5218b23194646bc3758d2725ce12e46ae8e5ca6570a6c78d528798ee43a2787c18d25e60f0497a5265964604d4932537b9d563e9c9b68dff26864dec9658a431e1e4c446ff928722dd3c3e7518f011cba355c6c6539d8c2e20dc7c180130406350c31f933f1add4dee7558fa71bfe1dfc9a48e5d1aae36329a1d34314e949f657590271faa141493e90eea6874d0c9bd879d26a2004c6a1939ca6874d0c36984231b5636bc3078af326f63c3c9888e1f1b32460c36984231b5640dc5758eeb185236bc13d8fa9215a360c6078e45167a318456c8c69158e4cac13d863f198e44d46a193a6a65739fc4f5932b02de0d2431f90a31cc6370c9c793789e1f4d0c7558fa726214de69a88d2f1add37ee65a900ea25f09ec31f8cc7225d4cae5908c8b165a2c2491992e71bce19845b48fdb224e31fa710c6cd1c6237b47df8b910c963d4a9a1d37b0da6108c6d593431c42451c5ce92ce9c434d0c7108fa726f64cac7558c290f3a4d4469b8507251d4cae7108fa71d5630a45d88c370da6108c6d58daf0c1e387c6cc8dcd1d5a3ea48568d83181e39149bd9343167a40dc9958dfb26f64d0c3ce9351040634ec6134dfb9cfe43346fd91ff0692428c4908eab18523ab47d490ad0da64de4716883702de1e74755842326a21d340098d3d189e4a3471285b7019648d47878d071bd94a365f08bdd251946a666b90c0a68738847d38eab0da6108c6d58daf0c1e2cf481b937b268638847d38eab0da6108c6d58ead1f524dec5af8b611bc2451c8a190ad1b06379c8d48fa71d562cf436984231b5636bc81b93a11cfe454c30b8b9d106e4e8a8a9cdc31cc627c4231830d22a546a68d482f304f64e929a1cc29176230dc70f8d991b9a460c13d9343198e4e9c6a18d46a68739fc78083491cc6370c81b8eab1d5a3ea46148c0f1c8a3c041a490a302de4e3c31f8d6f1a864d0a9d3caaf1da14e9641b8b9d17ca32dc76653a38c7e4e5a9d0cb9d26894e7e8aa90750ec54e766668d46a7372d6c834537996422d5c31e937906423c8a9cccff10d923fea830ca49109a41829cbce23270b004c69b8d431ade07049c24e6398ba2b64731538f964242b468785ab1c5a) (ReplayFast.packedGroup 6 0x2c2490d90eea43f330490f5275973a49d28e7cc85239d4aa634892a8a62f2c9c56c8c61088e4c5a614cd4d1f212c3659384b916194c5e9b88fc69b0f361c31250478da6108c6d5904718224c5c6148a751b5e183c70f8d9926f62bac9af8ac925964dfc8ad8c5d04f64c3c5908b3d1bfe3e9c81b8ad91d5a3ea48568b35165e31148f9904718224c5c61486d3084636ac6d7860f15d64d7c31f937b15924b2c13d84d3270a3e128f9cdc30ade47cc84e8de122c6294c75c91550f4a38b41148b1f16b238948b28d92988b377481b530fa62e411c36984231b5630446148aeb1b5e183c9af8ac925962cf473f937b113a134c13d8f85040634ec6194ac996464dec8238c11262e30a436984231b5629d46d7860f1c3e366459e8dff1f4e40dc56c8b3515de2cc4564845d00e24c3c73f8c4522b63174922861b26ca370c7ba92c3187e265471291e7143a233c7c68ce91e123ed2987d37b208e304498b8c290da6108c6d58a751b5e183c70f8d99167a37fc7d3903715b23ab47d490ad113a4e0c6638dc31cf20a6c0058745155e37dc6278d651a1e3eac987915b0a3625d46e88ded194a341c9ad530f8ade2b6462e91f3204a4c3c1bb844d1e514e761618c1f116a1f2c80952d1990a4b429cac8370c7e4e147c1537ba62e1b4c2118dab208e30446148daf0c1e2bbc575937b272a4e749c09142a73b1b4c2118dab206e411c98b8b3d182230a453a8dff04f631747d38ad91d5a3ea48568b35165e37749ce8de122c63b2c41b827b173a3e0c31f93849d97370c2b7909d14a63ae48aa87a51c5a08a458f8b591c4a364c1ca8ecaa72b40dc82393170da6108c6d58c11185229d46d78b3d1bfe183c575935f25964e548a18d8316463e9c56c8ead1bba25d4666863f25ea37dc44c93a9208e304498b8c290da6108c6d58a75206e2cf46ff9395228618fc97a8df7113233344ba8ddd1f4e2b645978b33184a392c9ac53a99b860a6c2b79155275212745299161213a4eac63292ef1db1360e59e8e7f199214dc61e800b1bee4be29cac6d3084636ac8238c11262e30a453a8c5d19d62bac6d7860f26be4b2c5778b3d1bfe3e9c81b8ad91d5a3ea48568b3516622b249ca8b231bc2458c6c186d3084636ac8238c11262e30a453a8c5d167a37fc81b8ad91bba14dc9c1939e9b0739fc922861b1b864d9431f8523187e4b0c6c18f1b1eea389477181ad19ca24fc4678e2d1f1a16ac0d58d7d1add4c5e53a8eab1f4e411c9b69317163a4b2c9bf8eab1f4e4db498b8b1d2596134c6ff92c9206e2bd49d28c5d1aba3a8c5908d571b1a42ec9c891b90c2e18fc9c28f849abb3aac7d3936d163a4b2c8979316963b2c8c7558fa71bfe4b2481b8ad9262e2c7428d8d5d1d463ba42238d5324ca4cac71f8c5523713ba67558fa7262e2eac96a91591b19357698b8e55163b3aac7d3931717562c7496a91591b19304e2d58d651afa0ccc94e4e0d989e3eda9d2d3a51ab54c5e7558fa714ea4c446ff916f26da4c5c965907f1d464e0498e8c8b259240dc7068a751bfe4c448b7907f1d464664590863f04f620dc9648ac7158a304c98e8c5d1aba05bc438909116763ba448390409dd3411c60891e726ba33a4774884d20aa3eb41e08be9005e35ba706d1b91d563e9c9888dff22de41fc7518e63069238329c0cb9d259d35766ff931122de41fc7518f011aba3972783d273197e3c1a695cc4f241d4d9e2429170a50f2e743ce8be4a0ff2e749a253179d563e9c53a8dff206e4c5c6f58b2320fe3a8c8cc9287097239746ab8d8ca50f15bc56c932b0ef229c483192872049491662e861b248941fe75593171bd63e9c53a93111bfe4b2481b863f20fe4c749b38d2b25e941fe5918ac7158a317473192450b363f3a98bceab1f4e29d46ff9037262e4c740c68ccd20fe39ec751889927014c5e6ff9317208e29d481b8ad926663a8c29b9382a62f39746ab8d8ca0ff333483f9366a08f411c53a4d919bda36447ad53479976374261fccf9028e30fc7125047a08e1b4c2118dab1b5e183c9a38fa71d564c5c9d692cb167a4504590912f1cfd450682386d3084636ac6d7860f268e3e9c7559317275a4b2c5db8c291c3e36645758af5228240dc6ee90470da6108c6d58daf0c1e4d1c7d38eab262e4eb49658bb718522cd45978ead1f522b6462e827b260a1b4c2118dab268e36bc3078fa71d564c5c9d692cb04f618fc9a880130406350c99f8d6ea60b370c2b791f320ea37848b18763215a3ae48aa87a51c5a08a458f8b591c4a45946c95141a2824b5a71bc1a71c6e332498251418f3a18fc66691411d214596765914f1b1a355c8a690af1f4e3aac7568fa9215a00bc1ca8dc31c5a3ae48b2915ea75b2c8c82393ad268d379e66f90c09b07262c6f2c5251e354eb636984231b5636bc3078bb71f4e3aac6148e1f1b322bac59e8af5206e4eb481b8ddd0da6108c6d58daf0c1e2edc7d38eab1852387c6cc8aeb15b22bd472a92d718ba37949cf53ad9cfe4eb431f8b6116be3e9c7558ead1f522b645618dab18ba322c30d92451b86148c9248de1215a360c6f3936525863c6c7ba8e25035a265471691e70b56300c5dc8ce925e6091a9d6d2d7188b117428d863f12ea4bd41e0905519f2377459a8b311f4e2b646d58c3f1c4a051c6e1829b0ade4554529909d18ce46ba61fc13510ae)) (q (ReplayFast.packedGroup 6 0x30446078d1726ca3bd477984010d46498468e8d210662265c74d53659b2a2e0c6c78bb71762183c73f93651c3e36648664c3fa37e02dc1238d3d2519450e76e91430c7a14fc78153598f3a3e12709cbdf17b6022c6048e13248947068e08d1ca7533ab46ca9047241a380c8aa86231d9642ac8a18dcf1b16338c8b2849d1706363c6088c0f17be2f6c5db8bb1275247f49cf8e7f239a3bd47798d9914ea48942b78ad923064e846528d1d1ece34840a18997211e480490453a99d5a3654823920d1c0645543118ecb2156450c6e78d8b2752331c9ac53a99d5a3654823920d1c0645543118ecb2156450c6e78d8b19c62f7c5ed93a9208e36543118d8b19c6319c65b8c0122ca29d441b839504f6351c3ac8d432182004c67b8f8315ba3f1a9d4cf67126237dc53a93a9187e33341ca92b0a73f411c6ca86231b16331c9accc01072a4d629d5d0e707d243629accd471bee35f40058333184b439c4128f94a403153c6688f42987f44dc8b28a431b2a2e0c5db8bb1230636648e68c3f240247fc89d4c3fa26e2edc5d8827d187d4ea68b28a431b1e360c73f8ef5244a3bca6c1c18f246530fe17b913aa2873044607923722853b2e5ee8bdb1d96411c6ca86231b1630fc67b8ce31d2a29d441b916517be2f745ed8f5b1f0e1dec56e8d331f8e319c7b34ecb8be23d6a8a1cb2514ce45944728edd1ace3c8c5238b571e054d6e5aa8d1ca6cb45945218c11181e4d927dac27b0c7e35ba8f3c79d26a130fe5ef8bdd17b63674699877b1eb54d9659091f8a48b2f845ed8b9f10bd45568238d950c462f7c5ee8bdb22aa2cdc6c589db1b3a34cc3bd8fa2a2ab459430b90471b2a188c855915513b62cdc6c54f4f9a5236545c18bb71762482a8b2cead1822303c7228e02a3032d4c64b9180a2ab3ab41e188e519f636545c18edd1f4e30446078bdf17b6367469a8931028e0c9c4268dc121163a846e38d0f0e4e483470192091b9e245c7bf8e251b661c8406c8e9a9eff1ad43818d66a42b249c90a4d3597be2f6c69a8d9c9fb3332c768533b964a1c8c8bf518599b61db48f0914d8eae3d0a775cd29188a363485d4eab98a636f43114d87998e361c8734eb79cba42ec6948d6d225e3ada576cae515da42ec96a8d2920fe3ada763d33718ba29d26dfcb9f173a42bc71cd3111bfe45ba8b4ccc722261d1473c4ead9d5a45a48238dbf1c7139c654b91379072366489b8ec71ce13ab67568eab1f4e3bac964d14d259135b65638a749c2336f45c1cb831c22411a8f9cc09174235043af4d9394ea364c8f98dab1cba36346228dab259635b472e8edb230a2bcc6d58d8d15a231747e88d57213a37fc7d38dc3198e0edc76c932f0e8a3b426b6d3291b5636bc3078e5d1b1a2b4462e8c691646411c6ab8e1f1ad635b46ff8d99197e0a7499d8dc31b9a350c7828c37226a478c596869d170e343c6788d151fb21a745688ac3164633dc3a4934f26323dd478d87c30a9219247f44fd9a04a3f2c62c8a711fb23dd478d8b37108a0e0c71a9068a653321c6d7860f1cba36345688c5d18d22c8c6ab8e1f1bfe36646e18dcd186e2cb434e92e11e7a27c4413935d204a3f2c62c8a7107b23f647ba90f1108a2dc4834535d98ba321c34e92e11e7a27c49ae8f8b165a2b4459193290ef229c40378f7f204d38d65b890cea69f1dfc9a785431c6a323c8aa532995a231749944e2da0821c2a6c9ca7523e64b2c6d5904718ba2b449a4877f14e201bc2a18e35204a424467b8d93259631742cd934900de424499b8ad114e2409467b8dab1b5e183c3bf8e350a862b948238e2d18ba4cdc8128cf70c4640646d590471762314c8b28cf7191e2cdc8aa51659d0e4594149863f18ba411c7c58e8726ba33a47a78deb1d5642cc59b82931c7243ec1818dbf1c0639f418c8f06a2cb349c6ff8dc30e9211348aa4e2da2de4b546ff8d8d1b8635b43a48f4f1c5a45526c9cea31b861d248aa8c8f089a3a1a716cc8f1d0d45563118e391b1630246df8e031cfa4a9666d8a89254a462a7a7ccc7208e38e42268e6f1b7e380c00587451cfa37dc7d5918aa3e744646d58e5d1b1a31146638f571a862abc73c534ba1f642941ec5131a18215d288cca752596166c5728dab208e38e462e8ad1269236bc3bf8a7100de150c71a90252122188c67b933722324b2c62e859b269201bc84893371b5636bc3078ae5208e44c47d3934b1d562b4462e934914e2409467b877f1c6a188c03790912032150c2cd8ae519f638e45d88c53166e43ec6c58dbf1c0647cc7438ea9191e234c73e90b30e4e336c42686fd2642039c7a7534ba5aa4d2c6c651199cfe3a8c8b78d271f4e32ac5d88cd317420a747558c530a46377c3ac83c11afa4cbc76c81ff1b1630240178dbf201e42fc701838b19b6446473e8c8f1f154d2e6b58d6d053a4d2a8b1d0c301ad44c66ff8d270a4644c26f0ccad18124222622cd571b5e39fa8b3d167188947ce5d08d07024242ac40a8d30988b373470f8d98a15b4bf472e859b2595411e5bf90469f533294808533d9642453c6c68cc1199e35ac89f83fb26794aee69b92baa06f0cec6f64e3d80e238f259ecadb18c247aa762cbdd17b63b128c6c2f704fa4632908cb5b24214ba62a193231cfa3034974530f9cfa326468e9323090a3fea564cc9d1ff54d7e5cf8f86a6f72e7c61d521b9652) (q (ReplayFast.packedGroup 6 0x3e126facd851a221dc477880b71f2237d477b5143a28642aa6aecead241a1b9c6e752459d5a48346e78ef316ae2c948b288e514ce3c52635cc6b1d9313dc90452719d5a411c9068ee31b9e45944728b9f24e23b247568d951c3e183c9228ef5208e188c59b8d8b18122e7c9068ee31b9e36bc5f08bdd17b61eec41e85d31de20abc36380b71a6e34f47118b8b1f1d3b267648ead1b2a380c3118c11181e48dc95d90aa9d93299c6b34b1da2ca0f0c6088c0f20da34746908f7f8c8a4ea61988e9aa0db23945aa933aa48b3ab493890471b2a188c59b8d8b181248347718dcf1c3e183c6d78dab268a341c7019165078630446078689248a035c8369209275242ac2968f7f1b6541b627d8cdb218549c675690471b2a188c59b8d8b181248347718dcf1c3e183c7018c11181e343c3738a4724123bd466d868924e14dae64f8b5311b2443e0a4910e9eff036474d90cd8e46433269cc74923014ea67568b9f241a3b8c6e78e1f0c1e45945f08bdb14ea4ea48c0874907a234e477a53a99d5a303c6088d95208e380c91b8daf22ca23943118be117ba2f6c6c593a90dce30242e98f7f24ba1b1c7788ef51a7a347a771ce1f0c1e2f845ed8ee31d5a411c6ca862326d642ac70f860f1b5e36ac2118e0315ee3044607906d1c3e183c6d78dab08462bdc58e8c0123852c766d78dab08462c745dc83331afa461a836d20923863ab46088e03181e45949308d1d1a4236bc16b8a75245a372483693451a0e0f0c6008ce306623a6c68784011dea276c30b90c31d913b8e7798b9f180a174c1578d371c254c8e1e88c6509ea327c7175271a2c6491258ecaf716394dae7568a751c3e183c6d793451c0645949b58b9f1c263a542f8928ea6d73bcc9b5876d22ee37229b5ca7515b231a45ee8bdb26d6473495d8f91179a17c42838d751c5649c29b5cc11181e4824646936b03763484991536b964232448b28a431822303c61790eb1a4205049b58d1c963b153c8e152bb97ba2f6c95d8e12a68b4d146ca90470c462cdc6c5839518023ed413d8d431d9146a680291a89a9b34bc7114e079b92370a70dcccd21b548b6632800f245941b68b28c11181e265c93091faa2ab48946e1522d9932244c9165345a68a45548368dc922ca45dc53a53459b2a411c9a28b370c46362c6048b9f17c22f6c2e982af1a6e384a836cd95208e41b49a28b370c46362c6048b9f17c22f6c70d8ead1c0e3ab48368d95208e48346e78e030c4630e46c68c11181e48dc90e90ab1a9a3112703cedd20da4d148238d950c462cdc6c5920d1b9e38c46e187bb1d5a411c6ca920d1b9e41b49a28b370c46362c8aa8e0714ea45dc8b24e0796ae336c8b288e51872363476e8e071dba20dc58e8a471dc52c7641b916511ca3b747d38c391b1a2f845ee8f7f1ace3c846f48d1116523bdc62281ab199635f46a34e07a156381c7908b291a9a311270dc5d3055e35f48c34e318c2e38c2703cd0f148e3a7c6e14ee39a8a370a9a2cb372689450e7568c0f1822380c91b8b2522ca23946d78ef31b9218f4908929b23f54d167568d95208e48346e78e030c464d1468791431b2a411c9a28d0f20da188c6c58cdb22aa333c41b8d6504f61d646be8d43200a004c7718cd71c0e42fa8a1d0ab228641b466786ef21b6350c00993509c0f2f347114ee397ba2f6c7ad85f11d2a185c9a8521d9822303c90e53459d5a3654823920d1b9e299c592906d1c06459447286231b1e304460793451d5a41b48238d950c4648346e78a67164a45944728bdd17b63b8c756906d208e36543118d8b19b648346e791551dba2c6c58f8b57215e381c8aa8dc914ea31948238d950c46362c83691650c2e386c67b8fc69c0f333c8c38e0726a53b8e78a895d21563e4c2f88df7230d4d166b39237215635346c28b5716aa3bcc68e8e7f116234826a6cbdd17b63f646a68f649c0f1d648028cd6a0db3ab46ca9047241a373c8aa8e0322ca0f0c5c18623187236346c78edd1822303c5ee8bdb176e2ec4904906d1d5a2e7c6088c0f1b2a411c7019209241a373c8aa9165078623945c186231dba3e9c61c8d8d17c22f6c5d88a751c0e29d45cf91651dba2f845ed918119ee0f4469c8eee9c0f362c3738c091c0e0abc69b8e129c0f217c2e9868916ae381c5ab86e722ca23946c78e170c8a0dd43dd8f151dea2ca49a28e7e9c0f348468e872324be325492a8ff31b9208346d78dc31ace3c84307922516961c0c59491f11e9637a46228c3519023224703506d8dce4e7c5ab8b551de642bc68e860f1b92348470f8c99066219146cc8e9b1e963b4c8c18ccd122613146468c8921563c0c8368e7e98d73ab49068dcf164a380c8b288e51822303c6358b53230224cc7718b2522ca239464987231e2a0c847ef8acd14e93b8e68e8d21187f191420e8f14a75345944728c11181e18f49308e1723f54e7e373916511ca30446078a67164a4cec78a90cd9a3a19146904d398c2e20dc69c8e089c273e1c5c28c3a9d9748948c15155966e3ab48aa8d95208e380c906916514862e0c3118d8f1822303c5db8bb11b16338c76590ab1c26450c6e78c01219a3ab48238d950c46362c9068e0322aa3b2c8558e1322864e7c6e750cda19a48242a793a9187e3b8c3078e7f1c3e47f46c18d99230633448e34ee39b5e3bd426c8ef0a19b3ab470191650786) (ReplayFast.packedGroup 6 0x4732947c25f251d43366088c0f219944ee75690cb24e236646ca90471c0645945218c11181e45ac89d8d95208e45ac6639241155e251473788251f2d44ee8e691f9199e490412f894522762f745ed84f71f2544ee77a913b1de647d66028bb8a2770a6c8b2877f15aa3c6a920cd95208e45ac6a18d64a19749c46cc90cb0be2141c6fb8e2b0c7e4bd49209137176e2ec489d5241a4864732865cbdd17b63e4289dc61b0972111c89d4b1d9d5a380c6088c0f1cae341c27b92090dce2c7272bcd95170617c46e0877b1cae3854809532b9b2a2e0c5ee8bdb199e13dc7ad8e7b0be148767568d951c062e0c90e928f239a17c46638e7aa4e33ab46ca9047241a2e0c3118bdd17b62edc5d88a7524e2373c8b5932b16c6460c4ba8e1b1bee17c486590ab24823d6a995cead265648349388dcf1b5e47d453a8d4516462b448b2877f1b2a2e0c5f08bdb176e2ec49338f750d8e33944d08d3d251a3bc2865cd9517062edc5d890caa3eb36548fa90470c4629d49a290ab13162b448b2877f16463c6a8facead1b2a411c90692711b9e45ac53a916517062edc5d891f51d5a35f419987591b2a411c90692711b9e4cac602916b14ea36bc8b28b83183e45dc6e4848f1b6d47d66b291f5199a148c76551f59d5a3654823920d24e2373c8b58a7515a236bc8b28b83176e2ec470d8d6f23062e4c91293a323ea3bd467b8d351b914cae7568d95208e48349388dcf22d629d45688daf22ca1dfc5c186231de618fc591932b0c7e3654779904714ea2e0c3118bb717622d8c8c189751a9237dc44c9389268a47029c4cbb11b2a2e0c5db8b63230633344ba8a751b5e45947a88ca522ee3722995cd45265649944c58ef51de242ac2918147268a4e246b752719d5a29d46ca90471c062e0c3118bdd17b62edc5d892711b5e2f845ee8bdb26ca411c6ca8b830c462edc5d891c114ea2ec46ca8b83176e2d8c8c19241199a25d45ee8bdb1eb636442f88b8f1bee437a9b2d365070606b405c8ef51de2148c31f8d1f03561ee414c8d7d1a822eb29b2cb2b14ea2b448b2877f1e3549c6779863f035a2d5c6a2927116c642ac8c1934512ea35246fb85f11ec9470686590aa96c736545c18bb71762166c34e8b62a57745dc6e4525396aa494a703ce0725754a9e6478977254d37d62008df50d464702922c29321cd381e57b88b523854d0e6688bdf17b632949a19374a57730048624d3997be2f6c6338c651ece37229b5d1651b2a188c66e8cdb1b92362c63281ff1f8d44c68988f4298d7336c60091c6a0873ab47018c11181e410a765cecb1de937d66088c0f132e2a148fd524195a236bc8b2886704963bd496e8dc89a8b2c8c56891650efe3c6a6e9cb2315a245943bf8d9517062edc5d888a31d32374c78d53459b5e45949a291651b2a2e0c5db8bb1244a45dc8c1824b1b914d1677a841923ea37228e0d165078630446078d191d3632548e04d5d9d5a3654823920d1aba373c8b593449f53338c7d4516b8c460e548b553459d5a3654823920d1aba373c311934518022cdc6c553459d5a48346ae8dcf1f6a35f41998bb89abb3ab46ae93451a0e36548238e0322ca0f0c3118c11181e351485592411d5a37d48238d950c4635148558d13268a380c76e8c11181e31ac7568df5208e36543118d45215629d49a28e0322ca3b746088c0f26d634e4904876d257637248574c6b98d6411c6ca86231a8a4aec8554c6b98d63c0a920cd8b24822c7c5aa8d1d1a423dfc90484f70eda336c54492bb22f2461a920cead1bea2c948238d950c4635148558d5d1c0645944728d8f1822303c533939f1e2a482490e92bb230e3bcc6fb8e7f001649028bcd1a90eb137d675690471b2a188c6a290ab1aba29d49a28e0322ca23946c78c11181e2d5c5928a671e2a361490e87bb1bea2d5c8b28edd1822303c1e8918122f2482427b876d1c0d37d66c5939f241213dc6678a891dea359473f8df700163f626a2cead14ea380c6a28b5724e135167568c0f1822380c91b827b1aba20dc31f925d27221ad46a28df51d5a35746078c111b2a380c91b925d27221ad46a2863f106e09ec6898b8317c22f745db93851c462e7c6df92451de24d940a38f571a9e3e3a6facef51bea4d940098d432269351641b827b1dba2f845ee91870782350c69e80131bea35148578ecf1de14e468b288e514ce359a6facedd1e062e7c7114d5d9d5a380c6088c0f1aba2e7c373920904f6333c76652bb973e4aea6aecead1b2a411c5238d1314ea4d1470191650c463b746088c0f1aba48246fa8ead148e29d47018edd27223ab46078c111b2a380c91b9345148e344c6ae92091dc6411c6ca86231dea3bcc27b85dd16ae450a771cee31b3245945218b831b1e2edc5d886cd2306360c9d38e7ea7233c0c5ab92709beb42ac27b876d1e06370c8bb8dc8a4e3303c6089237164a31a48b288e515b218f497d929b064234847ef8c931a393b8e75693451b2a411c701920d0c4630446078e1f0c1e3b8c6e792711de62d5c6fa8a471dea357490484f70bba450a6facead1b2a411c9068ee31b9e387c30792711de62d5c5928daf1c06459447286231822303c5f08bdd17b6491491b90ab1bea3ab48238d950c4648347718dcf181e30447019237215649c470f860f1de636bc5ee8bdb0f76249c7c88ef51de217c405b8e950c2e)))) (q (q (ReplayFast.packedGroup 6 0x44dc85b4fb197623ec27e0cbb11f813f165d88fc49f872ec47e1505b9762416a5c1cbb120293ece5d88fb2a01b2ec48064ee19762314a738ce711dc1380e7018eac9b2b14e45d8cb81176236545c190cb0c1e387c6cc8bb722ca35747a792cb14ea363c9048e7f18ae47ac9739183164e2b443bf8c391b1a2f845ed8f1b26c631dc6428fc71ad633dc55481b11c120abc6be92f4a6c73574865860f1c3e36647a792cb1b1e482473f8bb7176236545c18c5714ea2b449b19164a5cf2b446459362a3d73574865860f1c3e36647a792cb1b1e482473f8b27176e2ec46ca8b8318ae29d4568916523d63ab461c8d8d2196183c8b28a431b1e482473f8d5d1c3e36647a792cb164e2edc5d88d951706315c9738d6b14ea351431f920d0efe3b743758f0f1d5a36547018c0f176e432c3078e1f1b322ec46ae8f4f25962e0c6c792091cfe315c608916514862c9c8fc863f25ea37dc44c83c11a7a30e46c692e71ad61bac4ba8a751a8a3b7494692410d9a37b2787cdcf268a06b405c8f03215e3c3c77851eba306322c92452099d5a48245d88d951706432c3078e1f1b322edc8f591831ba635747a792cb14ea2b448b293a319ee2d8c663920d0efe3b745f08bdd17b62c8c9518d451eea38248b58ce5134218fc15786c71b9e35f469e934521be370c5c58f8f1de1374e6ae90cb0c1e387c6cc8f4f25962d8c53a8ad122ca4e8c62e8c690efe36545c18edd176e2ec459193491eea37344228c37165a4dc47e98fdf1e062d045b88dd3268a0edc9aa51eb8c7e4bd46fb800b248549069208135062e3c0a920cef11b860a6c857516b998e411c6ca916b248230144a28bb8a41336545c18cc71cf6002c921528d852e4a329b5cc0922771a2486050cb9d5a44dc6ae90cb14ea44ec56c92cb1b2a36bc8238e0322ca188c6088c0f176e2ec48bb8dc926d648248f58ead226e30446078d95208e380c9b592091b5e459489d8d5d219629d48bb8dc9259636ac1328623176e2ec46378419129618ac85592051b66394c62e908c98df3ab489b8d5d219629d42918c11181e380c9b592091b5e459489d8ad925963d3c6cc8dab0dba2edc5d88c6f1d5a30446078d95208e380c9b592091b5e459489d8a7522ee37246d58423241a188c5ef8bdb19ee0f446ce8d8b126200bc67190c51c0e2c7c9cf8dce98df3f1c6338c6f18ee317463092051ab2333485b8eb11b2a2e0c73d4eb191323d7c67486eb149231246d987db1d6147ae77a856f244a47ac9028c7d18ce31dc66689751bea4afc6c58ce3178a34e26facead1b2a380c311824b1bea42aa758c8351d61478667191e0a6d744dc6ca8daf22ca44ec6ae90cb14ea45dc6e48ad92596411c5c18bdf17b62edc5d88ccf26d6433489b8ccf15b245945ef8bdb176e2ec491291eb240a319c4ba8161178a3d9a866cef50bba433448d85dd0a46333c5ef8bdb194a4d0c9ba8b8f24ba24c2866d20518ba3f1c67b8d9d1cf624c292ecdf721b92f1649884e11bee367c7af8b8f25e944ee7568a751b2a36bc6d590471c0648348b280f90c4630446078ef322763bd45e28dcf148e497485590cd241248748c68af7112a36cc0c08f2aa31b33dc3a48d8b18124d4a90ecd0715ef3ab46088c0f1c0629d489d8ef5241a2f146e790cd2412333c6d78dab08462bdc8e18a8919b6462c9c8cdf7229943367568a471c0645941e18c11181e43349c8939f16362d5468e8d211efe0cc41f88ec31f8d2f1675691371b2a44ec77a8d5d219629d431f92cb1e9e36648238e0322ca290c1328c11181e2edc5d8916b178a36547798c05208e45ac6be833317712f166b292f52316320466392052412473462e844d1e022f1479e4d1f8c12100479652638196498a9a9cccf19b64d4a89dcead0c7e36547798daf1b56108c823920d0a4644ec7568d5d219618fc6ca8ef325963d3c6cc8daf208e380c8b288e50c4630446078be117ba2c9468f8ead1aba432c2918d951de64b2c7a78d991b5e411c70186231822303c90e91371aba4b2c7a78d991b2a2e0c5db8bb1231a47346638e7b0016490a90ed0ab243a4cac90486e7163a44dc8b283c317ba2f6c5db8bb11d8a3d6c90284191da6372268fcd1f1d5a380c8b28a431822303c6408cc72436473268fd34d0eb20f046be8d3d091a347c7788771246e3ab46a08d95208e380c8b28b830c4630446078be117b6382467b86891b16404c8c08ec91c2948de85592370d6a4e4479186e7163e2d4c9048d8b19b61a249a9513b9b9e45ac6b787591a8244ea865cead226e36548238e031706188c6088c0f176e2ec486590ab164649c491b87192086291c77a91fd1d5a365482386232156303c6088e03246e410c8b288e516864bea8fecef323fa45944728b1b16863c8a8fed1fd12ee1e8440c90b7186a25d45da51fda2ca1dfc78d52719d5a48349388dcea2772bdc5f08bdb1c121a248e152719d5a459452190471b2a188c86590ab24e2366489d91cd0a4a2c8c6078e03182247f48778c8124822514876916b025e348468e917d25d63bca89dccc724822abc92150cb96463ab4865920d22ca1dfc89d8dcf14ea2b4494781ad1e354a3e756928f22ca1dfc865920d2276373c53a93451dea148c6a192711b322f745ed8ef324ce395c7c9534595a20e0c78d52679d5a380c8b28a431822303c7ab84f723f2) (ReplayFast.packedGroup 6 0x4b2c97492bf246535465c08b1d1a1e354485c8b811bfe2c7457a8e0b1c22372c85d8b2114ea46d422392e515a64de46458d272366356a85cd2cd1f6a09ec6a1801326a135465c08e0b1c2242ec6948b21240a108c6d58e032162354422e8fb504f62e7c6a180131f05354696591b525d22ba46a8918aa60327c49808d82a3af0e1c1be851b173e1e7485c91d695a729d456b8b21088e4afc56990e914e2491a8d8c37d241e32bc98550b9a1721d3465791b0a437146c77f4af7a08e2bd4223827d238a4b2c855851b18a135de9068e0b1c0638446ad8ccf0d9a35dc8e3d1c71c894ca627b8e9e963b2e0490284231b5646246c68c4517022c745bd8b7d1c163ebc6fb91891b1a29d490284231b5636bc3078e1f1b32384431f8fb523c635bc97a8bdd1ad6148c8c18ad126664ca258ecb8116f62df47058faf1bee48142118dab1c2238e46d7860f1c3e366453a8ac71c063b6c8b08543163a21c4848863f243a4a4497a8e7d1b86460c646844d18ba466c74389eb1b292c765c08e0b240a108c6d58daf0c1e46246c68e111c7242bc5bd8b7d1f5e35d457491cf1ad60e1c6fb8e1f1b32330497a8d4723062f7430d9232a65730240458ce322c642d2762ce0b1c06150c762932b1cfa4834756841d16a62c72762d0471c1636f470185431b16178c7629205084636ac7058e03241a1c9c57b8eac9d8b39f44cb93a8963b152c78a532b814a265c64b8f70a75302949d44af79b8614fc95b5335904a0fa499a8f94a277302466d913aa43b382c54491e8a4bb30146ba8bb89cbf0b0c8ea8e5f1f294dd65d18ba7202140ce8198c8922c200fc23e8f4b18e2325476b8e3aa6872d4c64b8f151e96426c05050cda1021d7a5e2cc0919c642fa77dcb810406368c55a8e0b1c063844602939d23d23bec7224d39a522382c86d8cb9264247a277dccdf26414a46705802f23d14c661ca91e895a731842238ad31c06408c9849319204e4a445b691f721e14a46538870b164232448b090ef21da4a4477d52bf86923a94282931914e92ba67058e0325d2375c7568c05241a2ee26a2cb2119222bf457d902918f62ba46a24be199be12d46058cd5199e2a2493591070eb22f846f04df58692428c7018dd716422d545338f149d630bdc8ff539fa23a40b2703ca671acd367660289451c16307c38f91e9195a3eea6ddcba1088636ec3ec875e97bf382c70887a11032372a71bc51b1c6d394e42290931fbd480e630827d2405481670591611d5531be44e90e4a6ab3a54951516b97023112951c61726a145ce8b990469ddb348c59b8eec97bb4b2c5bf920a96c73ab46118d231dc1366e6cd920a9ba71d040d58b9b19fd47a68f49046a4832d9c7228e02a51b2b1c5628b6105ee09f47e651f99806366485e8c3505e649ac96f528ba5163592608cb471ac94e46579920b23064b2c19d93912561303e7a287571bee359298dcca32636452a787cd8d1ad64ac409b8df70eae3a2a76ecd99217a405c61a92cb173a3b32906d0471c1636f42a78b371b1539ce73990ba9a8b31e45b490eaa3d336f48f44f99981a383c7014b8d9d324b2a5d8cd511add42ce5af92611c163aaa8fdcb5f16c247ea9c5c61727153dbe49882e11edd435e5988b2f1e6d449e6d2913f1d55318e3f28c631c5d44868238be31b163bb46918dbca46b2bbc91a519795a2465a8d3cc61234d34c65798d3095bf134c56f51cb999a472a85cc79d21713a9e67a8d131d4d4d9e5af93669e0f0a4c7834c518f3a314269fcd0d1a7d424e45188cd21253be66758ef8a2e32d7c8b84ecd84f63b32760cce71a263b02757cb251a263aba968cb2125a14ac666692b098db31b48904ae195c2449a88ecae1223944565d3911497372e6c86b4bd797362f5a86acb3321a9308e61186229b7b36f43114ee7a1663b9a5ffccc517fd40e65689038a4fb2ca493e5249964249226f8ccef1be1496e283925a98d7153c6354be5973a2f926c7ca471b1d3ea66568fa8a403336c900528799464a1a80acbb120294c2e661930aa65b0894996527f8d6a49fa94dcb25253545fe592917e9d332c8c74c4dc799f6371a7bfc6e71efd4d165959344a5cf186c97352bd98c64af2961cad52585499656a9264a2f72d6c8bd523987de48e28e7cb21239d2b262428ac8a7472b449d1528395b64a0a8c4cb7f231135de5c086cd1aee30041618f970baa25148098dad171935de5c08cd10d9a35dc7cc8c6b1ce92e362dc8e8a9f33091c0f48f99182e3a2a6bbca310b723e646bb8e8a9a931e847e952b9a5723d7a905d20b1a5146566518443232930c67708c310c452e5e5cb8ccd0b4235241e08df711322e346e88ba31946415a99dcb5526754d8e7138ed4a08f2e048234bdb955e36b47a14be18c86436261ccc8d037630ba85bd0171ce22eac85b51e39982478a92dc90324b63d728f5c5cd06de3d8a62bc2c3170548261868f36a49b49348844d8f907a182479651d7973e475a7a7c1a7173e1acc9924d5d991a43aa8b2c33b1ec52ede5268e1aa19713d479b5137835a3c828e9cc1920b135fe6028d7ea4a325146ba8dad0be2494474551c799b2300c8e34eab97623aaa629cbb118a6474c8e14db197622bbc17b8db09b9f2ec43698db123ba42aa776cbb11dd93ab66e78eaca2c345847564bbb97622eea7d7cbb11f5d415e5d89056a16f)) (q (ReplayFast.packedGroup 6 0x39347058e031c22150c6408c8b191a32149d28e7d1a4e146c366837d257137d66fa8b811c163e640978a7515ea384490284231b5642bc6ff8d571b1a372c6308ad71b7a4db457b92910c7e148c6b787591642380c9408d0919424ba46eb926d1d5932865c09205084636ac8578b21252218fc2918d6f1a86004c8da9351259937d67228d1d178243bc6fa8ead05863e5a70acb81240a108c6d58daf0c1e382c7088c8b190a39ce7398d5a9bcf302c3448de6a30330141618c1e9783382c7018dd71d5a0b0c7cb4d45a08e382c7cc9205084636f47a08c831932325c76c8d8b13b6301c8604d5197022c7457a8a75240a108c6d58e0b1c0638442a18d511a8a39f49748bc1230238546fb8d431132328458e8af51aa235145e08e0315a62c7457a8d510a86380c6a28e7d25d22f048c08df7113230e4438909b06623a6c6838ec912ea146c6f64ec99aa2150c7018d451cfa30e40b792e910e2426c53a8edb163a2bd45639161208240cc8488bc11d920df48e94ec9970229d490284231b5636bc3078e0b1c223b22569ce0f00e2474a650d0af216232846ff8d571b1a372c5698f99187205bc4389091213640cc1988c5b1d364e946838eba95a7150c7018e7d191a4ba45908af51c8a469c9bf91c521dd385658e8af51aa235145e08e0325d238542a18e031a8a39f49748d51163a474c8238c8d19562c846488af514ea2b1c7058dbd1c063b6c8b08cf300e2151456990eb1c8a383c0b783490a0a21c466a90412146429484d8fbb15ae31846a18d65204a2cdc9cf83311b16326474d839521f60fc47038eac97832e042a18e0b1c0639f49748a75158e48142118dab1b5e183c7088edb22c2330466691a502de21c48209091213640cc764cd6b1a4e36346ff90bb1b86316c6ad51a59702150c7018e7d191a4ba45909205084636ac6d7860f239e43bc6b58d8d2389469e2a18e031cfa347464a8c8d25d232449cf4f41a05a3d2c511911ca3a72bd42a18e031cfa4ba48c08df7075a22646be83c10c7e11748e989750a3637b48d7905520b232ec65288471e8213b401d8e45181644228e9c5431c0639f49748b811c9a323431f8b211922117457a9205084636ac6d7860f1c06150c8e98b81191a117457a8a75158e48142118dab1b5e183c7058e111db645840978c390662178c0b7850510e24104822909b18c2342c7a5903320b232642028d6b1a4e36346ff90bb238a370c6ad9301234d474e7cc8e0f1a3a32549cf91cf21de47146c68d6b080a474c67851819aca411c6468b21192229d47058dbd1c06150c59b8d8b072a3ab48c08b37191a324453a812f18723a9c1a4850510e24e7c58d90a3214a426c63e8c99204a381c8d28f7ea3033e6468e8c9526762d549cf9237028243aa81bcb21192229d40a081b9246e3c529cfca7518d22b1c76d916102de1414438904121363184819939e9a8b411c6a88b1d0c7e32ac5908c9108ba29d45be8e0b1b7a380c667921d1aca0f046fb8de31c9a365c85c8ead1bae351481b918119aa3e6466c812f083a3b246c58b3b26a62f045e385451c2a022c5f090ab1f7a33646068ccf1aca37dc3ab88990782414c4ba851b1bda46cc0308e271e893ef68698fbd223e101467890591a2a342c8228e5102de4a348764bc19702382c58e90b91d5a3244590863f1aa248746678d650782350c7018dd7206e46047cc841d025e33546cb8d451bee22647268cab08ba48142118dab0c4a3eec5e0837d231a42bc6508dff04f6349c9239055007e19648398cf91fd538565c08b21240a108c6d590af236a3b349664ec99c162c7485c8ead19222c8431f8d51243a333c6b283c11a86380c6eb903723023e6420e812f19aa365c6a28cab15ea29d490284231b562d4c7538f1518f227b491b911b16221d247dd918d216146066cb845d15ea29d470185431c8a34740388b550c4a2c4491b8a671e2948de6348ac71db6458434f89ed20822b5c7595037a43a333c6b28df70eae382c70190370e3e344458e8d51199e48746b283c11b2e382c85c8ead1a8a350c0098cab08ba33547cc8fbb025e4634650827b1f0940de7228c1723d2336c7a252479aae36345908af5239e43b469391b1238946365c08add1c16380c58e90b91d5a375c5909205084636ac5cf918d1b864b928c6d0471c16380c6eb8af514ea2b1c6de8edb22c246349238383175e3f346308fcaa48f2e047058e11240a108c6d58daf0c1e387c6cc92cb232629d46308e031bae48746678d651bee226459092471702411c53a8ac71c16384490284231b5636bc3078e1f1b3242f46de827d13d642ac8dd9037202d491e8768c59069140de28d90369a8b2e047018dd70c7e2c84648845d15ea29d46348ac7240a108c6d58edb22c2150c58f8bc9179a2b4c3128d111e2a1a7c4f6861d208241cc56b8eb3028243b42238d451d9a4b3468e8c0b215d2b4e5c08bcd240a108c6d58e0300e239147668c0b215e4b968da92cca17348746678d650782365c31f845d1c064afc5e48c031c7a391295fd21d199e35946be8333177135465c09205084636ac7058e030a86343c6a88d8d1aae37fc8578dc3148e3ab460284011cfa462c6be8333177135466878b1d0c7e2bd490284231b56382c7018e112176372c6948d51215e370c5238ead180a2ee41998d7d25ea3ed48c58d5b238a) (q (ReplayFast.packedGroup 6 0x44647d39205084636ac857883715a637d46e18e0b1c222eac6ab8d8d1cba2e8453a8e030a86342422189e91a3a3b641db85a31c8e020c83893811d9a4e9464081151e79446694393a5223229d408a89f1076e38cc53a83b71c06150c8518c591636447c5c08e0b1c223e649578ead148e14fc757511f9a3a32745c08b1b1c1638448b088651c8e12844e992af1ad24a7c7564e338c8e27243408f3d1d5231e446990d51c65446676c9119011647a288ccca7106e09ec31f8ba1223220dc5d08d430026388a88cd0df197241347114d39a15620547098ab5222632dc7664df5a40a108c6d590af174237d441b86171c46004c1018d431a7137d68239205084636ac8578df50d1230245d08bab1c1636f47089119274a328c88f8e0b1c222eac6ab8d8d1cba4bf49658a7515a22e347058e1125fa4b2c6ab8d8d17be2eac90284231b5642bc88c93a5031a37d43448e5d17423e9c6698ea5061a18fc9488ccd25ea37c43ac8d4314be252c8f98d511dfa3b646848f38a23f42ac40a90cd220137d670591e89aa3382c38c8d9d1d5944665c08a751c16384497e92cb15a2355c6c68e5d240a108c8b0933322314e5e5c085231c16384441b939695a729d490284231c16384462e8c65274a3b644f49286963b2e047058e11240a108c6d58daf163a2b4c8238b81163a11747059205084636ac6de8e030a862c8431f8d512522148c6b78759078237dc6be88991bea447c948863f0a4635bc6a180131afa0ccc1e090511b2e39343ac845d1c160df42028cc119e24bcc96c91e924fa2e0470591e906fa2c8422e9205084636ac70185431a26375c3738e7d026e44ec87190af0c4a46d45e3938b259949f67568c011771447e88f851b199a415472091e9215647dc93e8b81240a108c6d58689024e4b9293ed27d17020ccc7058e031c22300485f8cdf273a391293ecead0dce39f489d86cd25c9447e6fa8b1d1aa24a4431f85231ade37dc3ab85f107821d646558b7d1c16380c2a1911f1c2a49f45c08b1d1aa24a4431f85231ade350c0098d7d06660f046cb8b2108ba48142118dab1c062f4c5c08e1516fa4a4431f85231ade0f0488f8de30eb232ac57a9205084636ac7058e031c22150c9208cd5180647a466f90c11bce276c8578e9721a63b646ff9011274a333c73e92e9234a32641818871213634625e9ce0f00e22f048c082c3215e18948da8bc727164b3293ecead0dce39f4667927d2482335466c901117a617747a1527da40a108c6d58e0b24fa42bc89d91e8a4fb2e0482385431c16380c7cc8d1d1c1e2bd453a8e111b7a37fc9b68d57274a363462e8dcb15ee2b5c93e8d0901be42ac27b84ed1eb52b4e7518c451cfe3bac5698d272366411c5698e0b1a4e475c965840506fa29d457a8e111b1a372c6308ad7240a108c6d590af1f4e2b0c6de8e030a864e948a9936b1b864b849a0904714ea2b0c7058b392172330453a8c6115ae48142118e0b1c06150c3ac83c11afa39341998ee519624d3c67b808b204a427476c8a711fb60ae49a292c51a3a3ab46a58e24a69f411c6048b3914ea2b0c9a790c1268a321a85cd1e317de0e549a793451d594d066c58749204a29c43c3934526823ab464790b8a35725d48d54c87872a3ab29b5ccc1070e382c948934d0eb20f047268ee523d232c49b551d7a40a108c6d590af173e33047664cc39986475a569ca7515ea382c7088d8d1b962b5c90284231b5642bc7d38ad31b86321c28d9205084636ac6e190af1f4e1174705863f12ea4bd41e08d7d20aa0ccc67c92812596474c60490a5007e29d4591863f25ea37dc44c8975199a33ac90284230706299c7f493091db232946e84fe9948e380c1bb89ed0df23fa478b8f2d256e11f40e683b71ef5429675683951771321e7058e11274a47a46438af51c1638446c68dcb214a411c9ae8bef181232b46438a7515ea382c7088d8d1b9631846de8e030a862a247648e7d1d5a1134533904b2156027c29f92171e7a2ebc4cc535d9b1a321c57a8e0b1c22372c22e8ec91d5a4d749658b9f1f6a09ec6a180131c454296965935d1d923ab28e9ce0b23d14a065cf92cea57309ec1528d711a5e3ed2659cc8714ea2bd47058e111b963184701854322a64d7479e8ead089a42e685c8e7ca0972e7c22e935f0e9a2ad41018ecd209634f46a08cb312862f3c5eb85450e3e054c82c8b911f194d765928a7518c22b5c7058e110706454c9ae8c431e353b266048a7518c2382c7018e110a864afc6aa8e7d259611348a992e11e792b4e7058e0315a64a447648b8125722b4c3448c0914ea2bd47058e111b1a372c6308ad7240a108c70185430c7e148c9c293531ade4a0473e87591afa4b2c6f38bc522a6347476c933b0572409c4f64ec99d5a18fc2918d6f0eb235f46f3833323023912569ce0b23d132862918d6ea503185c9bd52b9a522382c8f4818d25721a24604851b218232ec8d752b98eb24bda972d0af1d764b928d3c9db218137d658e8d51252218fc2918d6f1afa0ccc3ac8e0b1bea469c6f391e8a34f2ba457a8e0b1c06150c7228d1d23023ab45aa9037234e44ec8f451a79642380c2a18e7d234e35726facb81163a3544948863f0a4635bc6be833316422bd47058e11240a108c6d58dbd1c06150c8578dff26da355c6c68dcb15ee37d4948863f0a4635bc6fb88990782) (ReplayFast.packedGroup 6 0x4afe98e92af15a646d45e692e91bae4afc7565301a15647dc17b91b525964e04980931ca6672e0458e8bab1b7637fc31f8ba1102a2b4c999938f84f649d26ddcb81208e2c7490284231b5636bc7058dbd1c063e9c8578df51cfe36ec5c08b21240a108c6d590af1756382c7018e110a8647dc9c7928722ce0bdc8ff83492146458c5c08e0b1c0647dc90284231b562eac708928722ce0bdc8ff8871213642ec9c790af17423e9c2a18c0524fe411c6028ba119a629d47059205084636f47018543088627a468e8ed918ca45c467b81ff1b1622d46ce90c31972304a93fd27f240a108c6d590af180a2e847d38a751c1636f47018b651c8a0b0c9cb9047180a31948b88cf703fe1d7c6c587d9116a46b29cbced9194e0b948668f6f19c647a293fcd1d24fe3b649cb8b81180a380c8fb9205084636ac6d7860f0a860abc3ec8d7d1b4648847f08913193234627f0ce7d241a2ee29cbc75f0d1247a28b1cead22c62d549488a671e2a1b9c73e918b0eb244ec8f451639c062e842a18d1d08864a446058e0b22c647a26ddd0ab1b76411c7058dbd21564a449cb4dbb9b8636ec9748b810a86382c7018dbb1cfa10045d088151fc2302481b8ead1a7e380c2a18c8d257e39f269fccd3240a108c6d58daf0c1e34fc6c683951b3a4cac6a18ed923c613146b58d39239d34fe2008b211756382c70890bb1cba24848758d391a0e113469f8d5a9b77382c81b8ead1fc2302495f503797023f8440a8b2117422bcc53a8ac71c1648142118dab1b5e183c7018e111db645842a18a471bae299c81b8fe114ce380c6eb8a4718122c8453a92050846150c1a4850521463c5458d8b551a3a337c6dd808b26123b6281bd1cf206e32046468e7d19b6399c66d8c09102a2e8493591070eb243345f7918a9ccf391468e8b551e2a1a7c8208e67217636346b5921d026e303a81bce031bae2c842a190eb185e24847cc935b206d3f8670591e89ccf24846948b2121d63c048ff8c811ab612e419d926f0f3a4b2a716c72723d13d1e70588b523d14e5e40a8ba11c164e5c40a8b2117422eac5798a751c16380c70885431bae3d1c71690bb1cba34a44908a671cce39f427b8fe106923a948a48d5b26924b2c71891e8a72f3ab46028bb90baa35043af868923d1452627b818d19a245227f0c92116423c048758d5b190206348a44e2d9e8e38b45c08d8d1c162c846488a7518d22b1c90284231b5636bc3078e1f1b32384476d916102820fec4908d6b208244b41c38fe115a24e5c9654e2d94ce380c59085431cce39f48c58e2d0eb13d1e8238e0b1b7a380c2a18b1f16aa2d4c68e91631b1538b6705913b23d1399e7018dd7191a1b9c8758e671e29458e3448cdf22c61d7a93fcba1194e0b9467090cd1edd4a1e5c0938f1c16380c8fb9205084636ac8578ba11f4e2bcc70885431a524a1c579927f1c5a380c8fb8a75158e3b6c8b093491e8e360a93fc52514ea2b445798e2d1742334c90284231c16380c2a18d5b24fe47bc38c8a071d5a38946028d771cfa4d8432191e9195a22d4807911ea6c348142118a071c4a051c14b8e0b031a4d8470191f70a4a47fc831814d124212c43908fdd1a7233a46878f4d1aa14d8677e8a5f26c206348305361891a4d848f4527f8a4a29d45688af31c5a380c8fb8b211742334c5638edb22c240ac282863f25224bd48768d43132a35447885287a59620dc30b938b156a004c1018d37189e376c6d192870026376c3a68d3d240a108c6d590af0c2e20dc7058e0323ee2c847d38a75158e3b6c8b08c8b031e360c0b7834910e2418c81d903d2082428c84d8e43124249fc5c082031b462ad490284231b5642bc7058e031c22301477d939d1a1e3b14707527f9d5a49fc71281471c423e9c90284231db640ec721903d24fe389470191611a1e3b147078e3b119e2d547c68f151a1621742a48fed1fb9388673b868923d14a1e9438d5b1a12110c4f48e451a3a3b6464e8e211cfa323448992b31d5a30149ce52b396aa1b9c9598ff89fdb234c77e511f8baa46fa9c7cb8115e638b47058e0323ee2c8490284231b5642bc7d38bab14ea2b1c7088edb22c2370c9c78e0323ee0bdc8ff83492146382c70191f70a86447c7f690711d5a1a8c71950718692428c7058e0323ee150c69c8e7d1fda41c4756538fa2ce40ac57885050106360c9c792af15a2228c6f2530198ba4c025c6ca7515a205344518f0ca55f34a49658837250d447e7058e030a86291c2008ead1c6739f4838cc05257d3fb629f8e06a2334584879919f1c7534e6438909b02de45846468e9b1ee232541988e3aa50f34a46ad9287259545c6282902102de40d44329170a71f48142118e030a86342422189e91a3a3b6464e83b718ca4e3a716ce0323ee29d45638edb22c21de471690631d6137d68239205084636ac8578fa7175629d47058dbd1c22355c97e8d8d1cba37d46e18d3925962b4488c881513d23fb48555119975618fc90284231b5642bc69c933325ea37dc6518ba122013fb676c8e99261229c294fce0b1c0645842a1929f1d5a301495f8e7d150a265c7f65333970229d47058e1125fa4b2c5688d571b1a3974902842322c24e949998d9295a7328c95092f49a73411c90284231b56382c8578ba11b7a34e47d39205084636ac857883715a637d46e18e0b1c222eac6ab8d8d1cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d0c3ab8df723154ea69d48dbb16ae382c7cc9205084636ac6de8d57188a37fc7d38dc30f763abc851830d1b16341c19d806102c242ac77e8ed90a96043486553a99b1a42ec6948d6d14ea49747518dc30f763abc34f80a10c3a42545fb92cb256237dc3ab8f431a0e4ea25fbd06f1b762b6476d916126de4d148208af920e94976613800b1bee35929d4d205084636ac7948dc29b17334466c8f43000e38ac6134ea7825e3a9a823ca75208e33dc6688cd91b76382c6de83d11b16301c58e921d22614e165c093849b272e046c94e39970238e2832cb8127293bae5c08eea988b2e046224fab97023eaa9b6cb8126d94e0e5c093829cf72e0473d538797024e1a988cb8126214c765c0931ca2b32e048ac4d0197022ea46804e4f9c9e411a779cb811de542ae85590469b5f2e046d74fbf97023efa73acb811ce9404e5c09012a1172e048454be997022fa294fcd8b208d3bd65c08ef4a1632e0459a8b2f22663bca6ffcb811bfd3a8e5c08ea2963b36ec90284230d9a058476f52e19816445a65dccbb222d36ee6778dba9c33069c8724df59aae36346e54dbb9b76331c5c090471bea2eac6dd8e0b240a108c6d58daf0c1e387c6cc8dbd1c22386485592e1163a027c4bb919321612c765c0904725c2382c6de8e1921562c746fa8bab1b76384490284231b5636bc3078e1f1b3242f461a90170f4242c689792caa5c3411c5c092e1001637dc8588e0b1b7a38648558b1d1bea2eac6dd8a75158e384490284231b5636bc3078e1f1b3242f470185431aca3d5c9768d0f243a39f494f8af514ea2b1c76d916118ba02946478f3d08da26643e3904120ca2b5c81380df1c7649749d4529fa74a30d48dd8dff15ae2c8c6e186a311463c6c385877900de3a948329095253e3cb4925cb4f1d354b866dd8df5034e30f2858d0471702382c6de8e1921562c746dd8df5034e2bd490284231b5638448578dff1aae4e946c68dcb1d6e42c46fb800b21cd42c653a9205084636ac04f8c5d1b76380c2a18d651eae48748588e7d13e24b849254e1997022c746dd8df5034e117457a8bab14ea48142118dab1c163844737800b0e8a2abc1da90811bee421c83e8f9d1c3236ec6fa81a71cde002c6fb8e2b08ba48142118dab1c16380c857863f21be2e1c93484ed1c8a302c25a910919be47a270ccdff1aae4e9470c8d8d0c7e359486f8dcb1d6e48745c3915324d213b45fb8f071a4e42b40a98bd71c16380c2768e451c222eac6dd8af51d6e454c53a8c5d240a423425a8efd207237ac3238cb2a15b42c49708cb2a11b29d4701854309da054c7228bd7181612d493590391cfa191c8464b1d9b7639546fa525d9c16380c2a189970a9639f4756920d24b937d65c09205084636ac6fa8dff215e3e9c6dd8a75158e382c7088daf0c1e387c6cc90bd1c06150c663863f163a37dc6ba90d91a8e4bd486f8f571a1e48746e18e7d215a2e046dd8cf514ea382c90284231b5636bc3078e1f1b3238448b086a3171a31746c98c8f1a52482c8b38af31d0e11b44cc87c721224194811883122322a144cb8e3aa23304546478ed31ee2325488c4b8d97021a8c53a8ac71c16384490284231b5636bc3078e1f1b3242f46ad91bb22ce2c8c4518b8d0e161de40378ea520ca425494f8e9b169e3cb2856d0ad1702382c6dd8cf514ea48142118dab1b5e183c70f8d991c22458462e8d93089a323c694920b22ce2bcc6af8e870e8a26643e3932f20ca40848118ed9076e326476990f51c5d42b68c18d5b2376357c8b38ad10e8a4cbc76c930914e24b146b18e2524623ab258ec00b248636ea87acb6d21e9357e9218dba9beb36ec53a8e0b1c22355c6c68cc7231239746fa907f15da357c6fb800b163a42b49a4806f21223b1c69382931cdd2c765c08dbb184e4c726afcb811c1638446ab8d8d1b76397457691891bea18fc6638a751c06150c6af90d9163a4c7490e8c5d269239f40378c8f089a4c0258ecb811b76382c6ab8d8d231241fc6fa863f1c224bf467a9205084636ac8b08d5f1eae4c746c990b0a60342447434dbb9702411c90284231b56382c6de8e031b763a8c5909301163a46d48fb92e91bae42ac90e8ccf23163ab46be833315d242c427b8bc1238d2c765c08dbb1c16384453a936d163a4b2c6df8c5d27024c726dfcb811c1638446dd936d1b7e4b2a74bcca702222f926dfcb81208e382c90284231b56384458e8bab1b7e20dc9808dbd0c7e09ec74b8b811b762c745d59381263a09ec7059205084636ac7088dbf106e380c2a18d4d014a39f48c38d430026388a6a6cb811b763a8c7058e11163a2eac6ff8d571b1a39749c0931d1e0221c48488907191609ec90284231b5636fc41b8f3b0ad6349c6608d4d1a8d3a5e85592751f0642c400992911a863ed2999d11520214c068238b811c16384458e8bab1b7637fc6ab8d8d1cba3a8c5908a7526da36f4701930117022c745d58dbb1bfe29d47518b211c1638446ab8d8d1cba4db4902842326663a5c95f8111177e3b64632932d170229d463283b71c16384458e8bab1b7637fc6ab8d8d1cba3a8c5688c4326f94cb696592cf1d9a4c74660932d1a4d4afe5c093331d2e2c745d58dbb1bfe3a8c590863f1c1638446ab8d8d1cba42ec9b692050846380c95f8a7518ba3c048f28349104e3a9476c9349194e4b2c41b827b17c9) (ReplayFast.packedGroup 6 0x36ec2a18e0325ee3e6468e8b5b0ade429c850909f15b239ac6a28d071b76398c70585431c064bdc7cc8d1d1c22342433091031c1636f46dd856f249642ac70192f71c1e48146a280271dfa08f420085431f3234745ad8c951e264a7c6048d072146427c78b85431c16380c97b8f991a3a2db46848e0f080248142118609169a38946b38f931d59440e7d38dff1aae4e946c692d519462e848818c4f199a4c6a735c5271cd6182478b4d798c3e35e473553439f3635d42f88f5c9f271fbc7c985f11aea3e6a6a2c4011b7615bc84f8f28a497150c70192f71f32347464a8dbb16b6100454286a308c61b2481483770efa492c78c4e91872a2ee297bc4011b76382c97b92411d22382c6de929f240a108c6d58daf1c2235149a18d070d46113426280270a1242ac8398c39211a31b490552f79d5a2d5c61f80a121364bdc7bf520b9cfe4e92748ce0b167247a292dce2b24b530fe5928c3ea687382c7018dbd26861a8c8559241166e4a7c60392f71d5a009c262844d1a0e100468b9205084636ac6d7860f1c220e548468c6d1ab64e9485d8dff1cfe36347d38c3925d23b640b79033215a35ac3ac91e2a5ef382c6de86a3215649042008cfb1b762d5c59292f7191a32247485343a482382c7bf8ead1a8b3e642008d451b7629d42b78ad90802256c3be8cb3268631dc62c4d459a8a482c64b93429a8b382c6408d45167247a26a2cc03080233ec7058f991b7a4a7c1988cdf072a3a6c6b289970eb242ac88b8903096a46a281dc2a5091e3e52659cb5919654d0e2008e0b1b7a4a7c53a8e0b1f3244646018dbb240a108c6d58daf1c220e548468ea31cfe3e9c9a1903b12b6398c9d28ccd1aca35f41998bb8a5ef382c7538ead25ee382c7cc91191b7a36ec6a2929f211a382c6de8dbb1f32351494f8cdf072a29d46019205084636ac6d78e111d4639fc7d393432042406c80e903b12b6427c7318c7b274a3b646668b8d22ce359288ccd171c0630e49748d38a2cf342488b8758a07736ec2b78ad91f32482c63e9024a6873e64198920508461df49058e9b19323b646018e0b1f3236f44cb93429a8b325c659877d241542366638c03072a35946fb8d7d00160ccc87388251f2931ee6dd856f15b2337c6018e0b1b7a3b6c63d8c03211931ee85584631a3e3754293861f1a1247848835343a156423685685d51771482e7b88b731e612e366328bb2a5ef382c7538ead1c1636f435190ab004e13142268d0718063844902842318da4e946ff8fa71db2240c856877b1c1636f435190ab1a0e3d72636ccab1c16300c7088ccd18da3e9c4ba92791c72452c44c8df725ed40e66518e3898db335490284231db23bf46708903215a3294884910b034232f45d38c6d009e3d82844cb99172a4222856cce11206445a753ce0b1f3236ec6de8e030a862d5c20e8ea7215a39f43228f150142426c82390ab20722e347058f990a86380c8568e7d207236ec5ab8ea71c22482c7058f990a86380c8568e7d1b7a411c8558dbb16ae10743228f150142426c4f6869f240a108c8468b2d06624d0c7a58ec3253e320c64c8ed913b6240c6038f9918f64a446a290c50a461d647b78cb725d942367cc85431c0642b473e90471b762d5c20e86451e2a1a7c76d91611ada410450183312119482e7d38dff1d46349c65f8e7b0016490a5c6cf7f1d2336ec5ab8e0b1f3210743228f150c3a1a7c90284231b5636bc7088d8b1d2236ec5ab8e0b1f3210743228f150c3a41bc4f6869f240a108c6d58e11171a370c6ff936d1a4e06c49058dbb14ea2b646b6901d20762d5c90284231db6458413d936925963b640d68f1b258633844818d611baa41049218afd0e8a4b84140520ba26a37dc00592429d233a8c73f8eeb1b86349c5fb844d098a330496593a51db2222c97788991bee06c47484b8d9b76382c90284231b7a131476c8ce1120632cc94f8c07222e1d149214cb3992e078488d4bf79b7635b453a856f17ed362e6dd8e0b1c223e9c6f58dff14ea4db47518d27158e15bc5fb81b1198e4b2c768827b00164ab66fb9134a07336ec5ab841d0c8a3c54050909b20661a7a846ccfb1f3219146dd8b571e2a028484d90992122428c74d8f4b1d863ffc64c843d16162c1c7c58f78a08f36ec5ab8f99083a150c70190ad1cfa191478a869f1db645848238f990a86380c8568e7d1b76289c56d8ae5165a2d5c20e86451e2a028484d869f13da29d46309237204e0cc47bf832b02824112823cd6d2082280c3488331208931ee63d83311e9542b67cc8dbb16ae3a9c66790ad1f32333c8238cd91c5a423481c841d1b762d5c7058dbd1c223b6c8b08d0709ee48248558fa70c7a4a6c9568dff14ea1a7c9d28ac7159e3a1c6c58f3ca0734ea47a1508d9c5a33646dd8b571c163e646de8e11199e4ea47a184f7241242ac7d3863d253637fc53a89ed274a2b6462e9024a15b432c53a4f079db6458408a8d8aa197336490e90cb1e86341c7838f991b762d5c90284231b56370c3dd856f1d5e028484a8f289e0f3a8c6b28df70016490a865c7571bee48748c54d8b813e41029d4c7571bee38b48c552099b762d5c90284231c1636f468384f70bba1bf48558ed91dfa152c31e929b09ea043485192089c5b382c7165047a43a411c6688cd91c163e646dd8b571d4e48142118dab1c224ea46688cd90d9a)) (q (ReplayFast.packedGroup 6 0x40a468e8cd922ce4e447c98d8d1aae35ac6ff81b11b8643742b791cb0eb140b64f5869f1c16187483991cf223a2d1c5908c91240a108c6d58daf0c1e387c6cc8e031c2245848758c2f205a33cc707902f190638349c851ffa3fe45ec81551cb889612d49704f1196422d1c6348dbb16ae324456c8eb3158e3b6c8b081ad1e22111c25c902a9e2341cc8378b211e22170c8764d459c16380c6a28dbb16ae2c8490284231b5636f470885432396343c3738e7d166e299c94f8f2319b606b466791671b864db4965827b18213f3690284231c0636ec2a18c8319ba336476c8d1d090a40a28dbd205084636ac7058e11199e459c6e18deb26da3894965831304f646dc7c25167999e13dc9d48f42a39736ec5ab8b2114ce3c525a3cb211c16380c6dd89ed168e3ab45ab8dd72396343c5338f14a39714147058e03168e3ab46eb91cf13da35148e591671642384490284231b5636bc3078e1f1b3242f46de8fcd15ea3c044908eb123fe12e473990eb2156385490284231b56382c708833b1fca001c6cf931b1c72370c90284231b5636bc3078e1f1b322f745268b97256234bc7c24e15986a405c70a92cb070e09ec41b8b9d1d253f362828e0b1c062d1c7568dd71b7648142118dab1b5e183c70f8d9922ce35b45908e111db6458453a8af11f9a31a456c939b13da382c5a38ead1a8a48142118dab22ce38446e58d8d1aae37fc6e18daf0c1e36ec7018dd7242a3e9c7128505239e35ac3758c54a7374544645939b21d53f9619d8e0b1e86336c8f44b47a39648345a351cba2ce35b42828b211b763b6c8b09077124229d45788fcd18d22b649cd4e73a40a108c6d58daf0c1e382c7088cd1198a39ca5a3cb471c1648142118dab1b5e183c8b38d6d0a0a2c846488dbd1c2236ec76d91612396322c7808a751b962bc47e88fcd1f9e41046348ad918ba36345708e631aae35ac6608d651fca37fc6fb8c831b861d5c9cd928520ee063c6b451cba2ce35b45908c911c0636ec76d91610a86472c56a91f9025e24847cc8a751f9a34746348b5b028241a28fcd1f91c1636f460793992156141459090e920ee320457391e89ad33d0c27b90aaa7372c846488dbb22c204bc0a0939b1fe147e68e58e0b1b7a303c9cc90ab22ce29c42828b211c2248142118dab1b5e183c70f8d991c0636ec8a893a5124239b49b78dff20ee38546e191f909ee4ea472281371d15472e7058dbd181e4e648559205084636ac6d7860f1c3e459c2828b211c22472c49090e920ee32047878edca397382c90284231b5636bc3078e1f1b323844896915123964b2a9ccd1671ada14145908e031b763b6c8b091f71d6243bc8768af118f204bc9cc4c0f968e459c2828e0b240a108c6d58daf0c1e387c6cc8dbd1c0638446078d6922ce2d1c6078e0b240a108c6d58daf0c1e387c2e88505164238446868053124241dc6678edd15ce47a26b4d0ab23ee3ac48968dcb22a24b2c6c68b7b16fa35ac6668d651bee46cc9c08faea0ef380c2a18e7d25d23572607ce0b240a108c6d58daf0c1e387c6cc8d6d1b7a38446dd8edb22c22b5425c852514ea372c7e89151215636346b58ccd1aca25d43758df711324bbc6e88eff1dbe319c84e4b47968e382c7018505239e4ba46de8b37253e336c01f92d1215632149bc83fb22ce17444439205084636ac6d7860f1c3e36647088ccf181e39b45739150981f333c0298b01181e34546154b478a0a4de47058e03239e4ba48b39205084636ac6d7860f1c3e36647088f010c3644b49658ccf1aca09ec5a351679c16380c8b392e91bae3ab490691e91802333c9454ae7867631aa787ccd10676382c63591e8a2cf2bcc4f685051642382c90284231b5636bc3078e1f1b3236f47018e110a86473c94490ab22f627ac223916721d630bc6798f991c1e3474787916715f22bf45738c911c0636ec2a18e0d1cfa32547fd912520ee31a453a4f0fa3122f748c18f0f1c164cec8e58eac9e1f39f419d9205084636ac6d7860f243a3c3a63dcffb224a41da706c4ed15f22bf42238ae5240a108c6d58daf0c1e38346c68d571ad637fc662921d1f4e04dc6dd8b5b240a108c6d58c7b1e8a3a2c6418cdd09ee35a476c8a751b86079c4e98b8c9c1b382c70890bb238a34a419d92cb0a36134c7068ebaa2cf2be457e844713d62bcc5728e0b1c0638446dd854318f232046468e7d22ce150c7058e03191a39f4640844713d62b945909205084636ac6d7860f1c3e36647088dbb1f3233649258ead16ae48546a2841d1e2a343c9c88f931b1a355c6ff8fa71b86389490481531e8631b47b151679c8a34745ad8d6903ce274c8b390bb1cba4714694937f2595459e7059205084636ac6d7860f1c3e36647088d8d1aae35ac90e8dff026e459c3ab8df718f62f749589182a2cf3e9c90284231b5636ec7a28e8b19ba13dc76c8a75171a370a63dca73000e417c0d88c7a971b0edc9b34c7b880a33c2636d08f12b13e4e2a18e0b1c06323473e8c811c2242ec8e28d2906764b2c7a18ebb1e27367c003524ba41a300c945517b9642380c6dd854321de43b48bd812f1f323472944cdbb22c2289c13e9288a2071d340098e4d189e46c26a2ce031b761eec5238dd71c0d39ae3ce8837173a3e0a6bccccb23a9427e6dd856f15b2150c70192f71f3234745ad8401213e42848538d790802) (q (ReplayFast.packedGroup 6 0x3bf42ee8deaa123382c7018dbb164242448fb9289069249dc91a9091168e35b46dd8edb22c2409c83980b5246a41dc9068e0b1c0642448fb8b47203a406c6de8dbb1db6458417b8ac921220bdc49080b5246a41dc9068e0323ee49048cf86911806341c2f190031a2a3a2c3ab8d7517712b268178b5b15923fec6418c9b253e300479a82f11baa375c76d8b4720363754600923520ee4834848901d240a108c6dd84631a8a430467b8d110f4a2b6453a4d45a41a17545dc4dd79e3e341c6eb8cf7199e44c26ebcddd22653cd691a8e03212247dc79a8d071bad409e8158adb04fa409c6308a74a4ef428c7568a6725f54a26701909123ee2d1c6b68edb22c23ac4944902a9baf41dc6678c6a9a2344ec04591a0a46b41dc9068e03212247dc5a38d6d1b763b6c8b085431a121b244478a271a3a40bc8158c0324da04bc3488eb105ee48d42ea857502de341c7458d15208a34447ca50779c0642448fb8b471ada36ec76d91610a8639f483b90731bae40ac49092770d9240bc3488d44a4ef424470191f70a8639f46b69077124241cc5a392770d2235162f18331200549de7018dbb22c23e6493b902e9baf42445a38dbb15b6289c13e902718c229d2848cd6d1c1636f470190ab2122380c6eb8d44a1233ab48488b471c1636f48558bd91dbe333c7395091a5d2424276fca750eda13dc6dd8adb240a108c6308edf20492f667058dbd21562d1c6b69205084636ac6d7860f1c3e380c7088dbb1db645848158bd925d2375c7568f0f14ea382c6678ad515ce47a256acedb1ada2d1c8b0902b240a108c4908dbb15aa05347418ccf241a4c747d38d651bee1d5c7e68f430eda49ec9848ed89e1f3c3c53a8c9724f63b747808e6306913b766678edc992f382c70192e91bae3ab49068543192e382c70192e91bae3ab49068b651c8a49441618f96992f347466c8ccf1e861d5c6ba8c9697b335b47058dbd215642449028edb1ada2d1c8b0902b17b2382c6a28ead1e1e49ec6678e0b1a8a39cc7564fcda03e408490284231c0636ec2a18cdd19b23b6468e8e69801e31949b3527b884636ac68384f70eda22546e18deb1db23bf498e8c5f11a6322c780890724f539ce7058c6b23d12f6653a8e0b1a8a3ab45a38dbb17b20d24739920d240a108c7018dbb0a8641cc6678e691a3a2d6c5648fcd1db21db47a187571bee3592739ce631f4e3c3c98e4bd99b763b6c6b68b4722c240ac5ec8e0b1a8a3ab490284231b5636bc3078e1f1c22473c7808e731e1e3b72734cccf241a300c9454bd992422c8456a829b09722f6473490ec9e230bcc88350918a86380c73e8b471b76458483b816f069221c483990312122426484d8f1116b640bc09785e30662400c7058dbb16b636f45a39161162a42ac6a28ead1db63d045a39161205e0cc42f1812f25ee3234590843d16162c3c5838217169244647a58ec319323e2c7bc4f41a05629d42a18e0b1c0636ec5ad8d1d1b7a2d6494f8cdf16362d1c6308f41023240927a0cc6115e62d1c7059205084636f47088dbb1e82409c25a890318b2463c76f8dff26da38e46ab8d8d15ed3c4683b90730a86382c7018e7d1b7a42ac6a28ead168e36ec7888e0f15ca2d1c8118b5d23fe43dc53a8b4726d236ea8ffd2f7124241cc1a48e0b1b7a42ac6a28b47203a406c6dd8edb0bc60cc48018797160e37548ff8a7515b242a47528281247e01ea707cf991c1e45b49878d0914ea3a5c2008cb31a724a7c6838c0105864d0a74bcd09240a108c74b9205084636ac7d38dc31db210647fb4e979d2e382c7088dff1aae363485d8af51c724db41a48ea51e8e0b0c7cb83331afa34dc61d9349176e356a61dd2cb173a185c61d4e979bd63b647058e1115ea38e49b683491d4a4df4965883704f63a5a788d0770a86382c7018e7d1b7a42ac5a38dbb1db645848158f1124822bfc66f929f14ea2b6c63083d120492bfe57f8e0b1a8a3ab49208dbb15b641cc7a084b51c1635147569241025e2d1c64b85d523d24904601901d203636ec76d83950bc60cc4860900319ee112c3d282451ba93c467018dbb22c23e64817866122d93ad68608eb49fef3d1c7fb8d750be23d727fbc2c31f2d47fe6ee8dba95fb148c5d88bb8a23b407c8108e2f0a8e43547cf4c9798063a4464b4f419806445c2ea8e91192f382c8f44aff9c1635147569241180636f46848aff1906325c88b929f0baa3a4257fce0b1a8a3ab49208c031a1229d46348aff025e21c484d907302de32345a38c9118fe3d0488e8d0f14463cbc6838afd1c16337c8f44afda22e1dec2ea8f951a22400c6858f64a0ef150c7018e7d191a2d1c5908dbb1db6458483b8c3921de2484817902b16b6325457e90289a8b2d1c5908e031b763b6c8b0854316ae351430e90a320e647fc73e9077187224848178c951fee19846b6902aa3ff351430e9073168e3b6c8b08a75158e47fc6a2861d14ea3c446348ac7243a333c83991cf1b762d5c5a38e031db645842a1902d16fa2dec90e8ccf15ea3c048b3833b1fca001c6cf931b1775459e7058e11240a108c6d58daf0c1e387c6cc90bd2306405c9658b9d1d9940b68158c6115fa40b463c91672052249c3dd8d1d19b246da8b3ce0b1c2248142118dab1b5e183c70f8d99217a29d45638edb22c240ac4f591bb15fa36ec56c921d199e4074701854318f2) (ReplayFast.packedGroup 6 0x2c945ab909f190233047538d271a3a324c7598bf70d3e028484d9032a13f42447519205084636ac84f8dc30a86382c7018fcd1cfa1b9c7088c451b1a42ec6dd8a7515b231a47d38daf1cfe44cc6de906721562c945ab8f6f2522148c7058e11191e32249d28d270dd606c486e8df7113239027b7cea71a3a324c7598bf70d3e028484d9205084636ec64a90291a1212143308ed9186e329c94885231c1647a44ed8ce320663dbc6938df71c0d2fde5928b5706423c52703c1b121b9427e2a18e0b1c063f3473e86e71c22424490284231b5631146c690bb14ea3bac6d78e7f22662c946dd8b5722c21eec97b909f1c0e40bc4ad869f0c3a32548198bf72052349c9658661186e33045ce8ecc9f9b42447518fa714ea48142118dab2266380c6dd8fcd175e42447519205084636ac92090792482424490284231b563a8c86593a91b852ebe7228baf0eae37dc667921d1ac92ebe5d78e0b1b7a419c85584f71c5a333c7a14baf9b861eec667921d1e8a3d0c4948d071dfa291c0c08a67175e019c79650479d4648142118dab20f3291c83c5241999e382c8488a751d463e9c7e68dbd20ce42ac90284231b56369c8658dc309ee38b47a14da7a40a108c6d58d0f148e369c7a151339c1636f483390ab212248142118dab1c06150c89992410c8a39f466c90471a1e291c6678cef1d46370c27b93a91e85411e2a18e032266191473e9241219644cc2a18e0b1c06191473e8dbd20ce42ac8489205084636ac6f5914d20f23a8a677cccf19b248142118dbb229a3d0c8d0936914e9432e67d8b251d4e320484890cb14e941e69d48dc29bd748749208b251d4e320466c90911e8613dc8658a74a29b001c7158fd8a26744cc8b08e0b205e36f483390ab166e453494f526f9c5635e28a6c5431c061c8c73e8cdb240a108c6dd8ccf243a453453a800f23423d0c3ab8df71ac945362a18e030e4639f48a6921d203e408490284231b7649bc6f5936718ca29d2937cb6d203a406c6dd8b571db64e843d289271ba945366dd8ad914e937ae6f591a189ee1db48d04deb99b637ac8a65133a2c240bc5b68b251b761eec5238a671d12028484a9132a0df36ec2b78a749fff36ec56c8a74a267407480d8dbb1db6377485191331baa182478b50a39b7615bc53a5067a2c2419c2a583ef205d419e6dd863d164a2d5c6b68e031db645842a190670d92289c68e902f20564a6c20e8a030d2218748518fff061a41bc5238ea724de4bdc848865919de41e2837cb251b7618f483391610d9240bc76d8d6d144e40ac20e8b5725361a448518a031ffe0c342a18e031a3a41bc08a8f3f208e3b6c6b691611b76289c8158115164a18f4364902f16ae4a6c34f901918ea31cc3718eb3108a4aa2823cb45208d41be5928dbb0c7a3b6c6b6916120ce289c8158b570d9240bc94d861d20de40645ef8d6d1db6458492c91ec97bf2bd42a18e031a3a335427a8d09212248142118dab17be3e9c6e18ed919c245ba5efcb251b7618f48b08e0b0d9240bc76d8d6d144e40ac5ab929b203218748378af51a1238446ff8e391aae363485d8bdf255d49be08a89f11e7d45be7058e11240a108c6d58daf0c1e387c6cc90bd22de2f749658ca7202e3bac664894b031a392c93781a117964c1c999516fa40a108c6d58daf1c1638448b7861716fa2dec7058e11240a108c6d58daf0c1e387c6cc90bd17ca30d48068cc90342392a8b7cc451cfe36348b790bb255d2f9630b8ca7106e2f925efcbdf23d940666dd8ad914e9419e6dd863d16ae4584833902f2536428c186861d0a86380c68e901d203640645928d6d1db62cdc818902b15b64a0c6dd8edb1ada4584818902b165a18f45ab9067205e4a6c59292371db635b48b09031205636ec56d863d16ae419c817929b0d3e107480e901b207a3af45a788110282411275ecdd51bba0a0281ecedb1ada4584818902b013e36ec31e8b5720ce40bc94d90a30d3e40f4592841d0c3a150c7018d1d2036424475e8dd510223c942e18fff066219645a28ea719de41e275ecdbb16ae18f480e8edb1ada4584818902b15b637741405237a46e29d2941d2831d7a3c7463b8c611022411c6ea8a4721f2149a818cdbb0c7a2d5c8b09067205e4a6c851830d0d3e40f4818841d203a406c5928edb14061a4478e8fff16062d445a78f25042e37546ee8b130501419e8338dbb0c7a2d5c592902914ce3c8c30e8c7d193629d46dd8ad90ade41d264dcdbb0c7a2d5c59290291936299c79190a3061a028484c869f193a325480d8edb163a3c7c81e8d6d24c60bc41ac8f1d1e0e3df258ecdd51bba2c72833cb251b762d5c8148c9b22c218f45338f2321460c34833861d0a86380c64a8e7d193a320c63e8b65212235b476d902b14ea3f5c76d8d6d22c240ac6dd8adb0ade41d27ebd21d1fad37ae60491e1218a3b643448dea9e3f3c7c5838f36963b407480c828122662b6487c4fd7999e382c6de929f1a1a407480d9205084636ec76d8af315b63f5c04f8b1d1baa47dc2118d071e6e23f477386fd12fe46828fbcf430eae001c2ba8e2b1a66402c8fb8e0b240a108c6d58daf1c2236ec8f08cfd089633dc7b48ca51cf2482a8fbced9275237aa58ece0b1b7a4a7c80e90191c2248142118dab1b5e36ec1408527181233dc87c90c500161d5c7a18b1d274a3b4473f4ee79dce)))) (q (q (ReplayFast.packedGroup 6 0x36ec5ad8c931ada482c6478c5d1d6a1b2454280a51ff23fd47978c7b18fe3c1c34a8f3a9d6b382c7e68ead0a86380c73e8f991a3a4da41bb920b191e1df464a8dbd21563ad47a3914d080246da8a6d3691c163f3475685431c0639f47cc8d1d14ea482c6de90ab1d6a31746478f47229a40942858dbb15b232545ad9205084636ac6e1807b0bca148c6e384851c5e1a048508e110f4940867519021198e40727a3ce0b1f9a3ab42a18e031cfa482c90284231b560c0c2268dc70a46370a812ce0b1f9a3ab42a18e031cfa482c75a9205084636ac8128303089a371c2918dc2a04b382c7018fcd1d5a150c73e8f991a3a4da41bb920b191e3e9c3e38c951c8a48142118dab204a370c7a38a7518ba36ec56c8c6916b6324c6b6920508463b6c8b08fc91f96427462c8e871ee640d4835912314a61a048208aad26ce198477e8ed9089614b411e82e51ec638147504eb59f4e29d490284231b56382c6de8dbb19ee15bc00783d11b863b6494f8f47083230046718eb49c23382c7e68ead1e8e424490284231b5638446028d7f25964a5c7754dc7a40a108c6d58dc31c163e9c76c84191b8e47a2812c4011e51482e7058e031f9a3ab42a18e7d1f323914848920b0586382c7e68ead204235946be83331f2d482e90284231b5636bc7058e11199a331c90550219c164c629b4c5431c16380c73e8f991c8a3f347569091240a108c6d58daf1c224da48108dbb14ea40946dd85431c16380c73e8f991a3a29d480f8fcd1d5a36f495590ab240a108c6d5925d1f4e3b646e185230832371c8f4525d9c163f3475690911d46331c92e91e8a0434e9473f8cc7204230041ca8e5ea043382c8f4502598ba2b642b79024978b022c5e2501fa03e408473453699c1636f46dd85431c0639f47cc8d1d255642ac53a936918ca48142118edb1ada4584630902b15ea37ac7d38ed904962df45bd8fcd1d5a25d466691a3080232cc94f83951c361d646fb90091a66403444c81111a0537ae7058fcd1d5a42447518cc924ba47a29b4cdbb14ea2b649b490250ade25d48d1525d872a40728d1ce0b1c0636f46dd85431cfa3e6468e92ab215647a49028423234633ac7058fcd1d5a42446e38dff1d4633241ca925c9b8f36ac7d38dc31b8e3b628dbcf31169e3caa955cb5b255545366dd8ad90f8e29c46b68edb22c24d247e48f3d0d3a4102833c90319ad309686290c10016175461252f7a186251292ece0b1c2249749d24f999c163f3475690911f323a8c84691e89f333e6497b9205084636ac6e18e0b1f9a3ab47a38c030c7e2bf2945ce0b1f9a4a2c7564fcd9c0636ec2a18b571f9a27b48338f99229a382c8338f991f9a27b46dd8b57240a108c6d58dbd19b2333c8db8eaf0c7a1eec8558deb1b86246c27b93a91e8537ae7058dbd1b76419c7cc8b571f9a27b48db8eaf0c7a42ac8488deb1d45453673e86e7187d46de8338ccf19b2382c7cc90911b7a343c8db854b215645346d38ea31aca37dc0059242a36f291c687906719b2382c7cc841d1f9a27b45928dbb16ae36f490a8f2325f606b48db90aaa29b42448a69046a0cf3f344f68b251b76382c6de8e030a86347483387230dce44ca833ce7d20ce424490e920508463e9c7018e451f9a27b45928dbb16ae42448179205084636ac5fb8dc31c5a13dc705901b1c06391449f84f7211e25647b1501ba3d2336c6678f42a05f389449387711b0a333c8178007208e38ac6bc521d9d46332c90e901ca0cf42ac31e8a671d3940be705902f1b4d2fde6dd8fcd13da2c945ab87bb148e299c6c2502f99b647a2899cfcd13da2c946dd8b5714ce3c527e6ce030a863f348998d0f0dce39f4665901ca267150c7058e03226645848178bf71cfa36f483390ab1bd63f3280ecd651bee002c9214deba29a37aa899cfcd0a86382c7018bf71cfa36f483390ab2266407480d8b251b762d5c76d8b651c8a40a46418c9d16de299c78a80a1212a49bc3dd8fff20de149c6ea86091e2d40a66dd8b572052446c1e88a74a05336ec5ab913320523a9c2428e0b1c062d947228fcd0a862fdc73e8dbd20ce42ac94f8cdb213634246659205084636ec3dd91a11af22abc69d8dad12b23b5460c8fa2a137426c85180a11ffe425480e901b1b762d5c76d8ddd0c3e37543048f16a137150c7058e0317ee39f46de929f19b636ec5ab9133205212146848b651c8a3f3466590672156481421191a121364752937cccb240a108c8d0921d1e8649bc003509b99962abc69d8dad12b23b5460c8f649d4f44cc5928dbb16ae299c78a4bf7a26636ec5ab917f1c1636f483390ab1f9a44cc5928dbb16ae424490284231c06150c5fb8e0b1b7a419c8558fcd164a424470185431d4e3424050909b226636ec64a84851ee2028484d8e0b1b7a419c8558fcd22662c94848920508463204644909f1a0e3a6c921800b1b163b6414280d91df93dc67b88d07213d3a9e68e8ea718f232046448d091b762d5c90284231c1636f4921800b0e8a362c7599117215a337c76c929f05d6446a5fbcbf71a3a3a9c63c8c8118ee3224921800b0e8a362c75990ad1db244740078a7497ef32548144eb39c16301c8f4509f9c1636f483390ab1f9a490c69d89591eb9362e30e869f1c16384473d8d8a9f9b150c7018fcd1cfa1b9c6dd909114ea2b646349205084636ac6d78e7f2266) (ReplayFast.packedGroup 6 0x3aec8c44e019c02436a960c8e50efe0e0c9604bf9a312328c5fc51b788020f0c07c89c3193213148db4f3b800e367c28d8dec9e0f19a46e94c7b888e4de2788cb7f18d242443bf92d521762cb456b8d292596454c5918fdf108a3dd2631c45d1b72002c74a9358a31f3e9c6d58ed9231e42bc64c8c629f5f301c17991169c332df45bd800b1e5e386465c8faf1eba3f046038f109e5f002c768501183023cb27ddcdbd21552ef62118dab18892efe66a8cdb195a2f8c6679353151235943ac83c11bee350c80591171fea414c3ab8f431e8a18fc04388292352389c27b81270a4630845df8bbd1f7640441c5835f20a93fd61b292e09ff336348d98d6a9d7f3afc9a84adf95be112a75ad091148639246d28c391a412b7e2f287a495c7449c9358c30985336bc3074c41981a3492701cc411c0547ee8fd8e02a67b380c640933ca42f485c7014e1d9c3a380a89ed13d1c0544fe89f8e02a457027c915524599b2302c25a9106997f32fc9224f3f991a2c9c877519f8d22467c4478f3ea4b7496c70c4c6f98de13b46144c5f9742403a895d0910efe29d45bf90bb1cba34a48958d5aa11306349074eb7906e3e0a576caed1d6d44064f491009bf337e45c74f59811643029b4d2f9270237dc65e4b05960a43ba5d9ccd102c23d0a582cb0521d544ae9a492ca9e17110c9704d018bba3d0a939c69725c1489e149922697f31bac8d74bfb97f62fe482a4da18dd60a4c6d09272a1fb1e746518b9d1da2002c5578e95189e43f47c1520ba122290c7804ba798121d3455a82031b463a14945905a9bdf3b846f791df1c2e34825d4cc0123d142168488a431642322c4f58fd316da43ba7b3d14f1dda3b848938dbd1846153c7248c011a420b0c7ca83331afa462a6ddcc5d01be027c56b8fd29ecb331409b8f449cbf4804366816119ad3a2619883c30dba00fc6448ed718e23d2a902ca67164a48144728e8897332e645ca900e9bfb36ac2118e7d1bfa449c76acccb1dda336c5e88cad1da21d145578d3b1b5a3b547a1831912522fac9999207174649ac5bd82f31cbe3eca893d1271c053d7629b90e49bfb37f46d584231eba002c9214e5f9c32069c1da845d1f393d76776802f1bee331c6b24d05916a2ee26fecdab08463bb473e8dfd1a0a337c60382f3222e1dec7ae4d059bfa341473e8dab0846481c618823d1cbe04447b285070a6e38ac8724e5f9b56108c6e48e5f228937f66828e7d1b56108c6fe8dc91b7637f46e48dab084639f47b38eed180e337c6569085175237dc7768c0719be30345d38cc7072a482c4ea87a9221234046848a751e1631946cc8bb322553c2e68b8f0b0c7e4bb497a8b8b170e4da47ac83030b9a460a5d4d067218a38ac66b84b5221a2df468e4f678016331c7684dbba40e30c411e8e5f228b2bbc5758d171c063c2c62084c506063bd48a29150997b2dec5be8fae9767481416b8ef517663bca5d3ceed180e337c5e88cad096a4a2c886910b0e8a34745d18ba7198e32f26fecdab08463bb46568e7d19c637f473e823d1b7634ec4ac8f629bfb481c60389032212441c886910b1bfa38ac5e88e19241632dc7b38ba9211134765e88e192113422482b520b9c563b42744cef51d123bca6ddccc723a934166d58423240a23945af8b651dc2481c682933b184534167768c010a6e0b0c7cd83331c5643927b5cba917463daa698c815174234c272fcc271a7625647b14e7d9b56108c70192051a0e0dbc44a84c7050a14b46e48c411dda3aac6d28e7d16ca41b49038b631cbe48141e18e0318823aac6d28c991f3241b45b18c011a0a0b5c1328f0b1c523a8c1ca8dbb16da482c7858c77191e4b6c9d28a75076e3472905d20b18be4b6c7998cf715c643542b98adf072a300464c83c308023cc468a82c31f2a175412390c11be632e499a4adf9dea39fc76d92fd1aae363453a800f1d0e3cf47818af11cba1a740388adea4173c2c9d28a751cfe319477a83b725b536ee64c920507863c2c68c8c811912323c99a8d5b058642ec7ca8d8d048e35ac05d8df29cfb37246d584231a0e380c6208ee11862477c9b483951cf9397e6008395198e397a56fcadf2595347677a8e7e9f3332340158d189cfb301c66f92df235217545dc52df980e4a2c96f5369a40a0f0c9038b6516c6380c6208eab1bde36947bf8d20988331046328a74980748147558c3120da3692810cca7194a30d2722ccf7011637242628c4ca517337c25a9116a0cf301c1189109217e12d4833520d8a7e152c6b352079c0647ec7558c31240e3922776ceed23d14c0e6d78dab0846481407c8d07067605843668dcf1b923bd41db88a31e514de68488a4326f12e3e5be8b7b229637b428d8b8f201a1d6486f52bba12239fc62292bb1de54b765d0881515a5382e5bf8a7521762eac72e914f15a21dfc77084231c1642ac591934926fa35846ad92dd1f9a3a8a96ecca31b5629d45688dc3053642bc96e93029f9b332431f92f51bee002c7685303902a2e8488981a126063e9c76c824b199a4c6a705cb7f14ea2eac72e8ad10efe3a62981d3031d4542468488e0b1f9a3ab49068e03251639148108d7d06660b0c7cb528ba122333c7058fcd1d5a4834601928aa04342446678e0b1f9a3ab49068d64a123382c7e68ead212240849b487c70efa29d463485431c0639f47cc8d1d192a)) (q (ReplayFast.packedGroup 6 0x3bcc5928d1316224dfc6f593110c7e3bcc3078e1f1b322c9453a8b11163e2b447768bf117d6299c74e8d851e4630c45239217212e3c0c66789750d9a37c29bfd37f1862299c74e537f8c1e387c6cc8b5f229e47ec84a91df1b1a4b2c6ab937f22b638e473f912f20fe443a71cce0526da360a9bfd37f26d1425e84b915a9623301c7765097974a25dc78d50d597563c426eacb7f1802404a7e2c2c31f8939c662e8c611ce12b7e28d89751f593e7e13d9350972700bc5c98d65068232e486053239a86376c5c952b9906e4ae25c9c52317252d6645a90be96eb37ac7908b751b09327e955929718ca2b645628c9f15622d6427a93230f4a3e7c56f89911baa425c86a50e9a55631e463b8e2e9d471c9c89d4dffa346326426284011e614c5e98b90909fff219c8ce4fa79f4e4c429b6cbe710563ab2988ce0516fe4c44679936d1ffe37fc7518b2121d22c445bf931126da0df46608e39173a3b32588cd2716222e749644b119c722bd45888d4304f620dc0098f8496234be48e28d571b194c469b68fff1bfe3a8c9888bc716224b265bf9379259e4e9490591c51aae3632588ca751bfe349c9b68fff1d464c445888bc725922dac7808b7f106e46646fa89eb274a1e748818f8296d738148488b211d4631a46488b0921de43a46fa8b6b18c22b5c9018c4b0b4e4e347ef8fef21922b8459f8c7e98af33046a34ea3990a3a8c69353119bfe3ffc9888c5726da40e428d9368a07318fc9b6883720724be48d583c117fa4c4a81cd0391a5642ac9b68c510c7e20dc97c936924f246ac1e0836f1b2e412482c8bd50082189262bcb7f26f24e9490591c51aae36329a3ccb9268d34ae31f8e0526223ffc8e793791a56308c9b688371ffe315c7028b7f26da09ec41b8dff1ffe30e46ab926f1b1a461c10e8ccf0eb20f046fb8ec11d9a40146cb8757179a2e743128e39091e2bd473a91c51cbe4d4a62bce2d16ca00ac93791870eb20f046cb8c570c4934ae70291cf043222c4716ce2d1b794c4653a8dff20723ffc9b692c91e022dfc7028b211a4e24848cc8d571b1a2dac87791b323893c067028b7f1ffe37fc693936d1aae36347808e0516fe37fc6ab8d8d1ffe2c848748d2715ca4c448d991c49e03372c96a8f01274a39ae3ce8e6b194634ac0094b6ba12205045908c69192237d456b8fdf18c2349c097871116d63f4c71d8fef15c23f8c87881191f8d43c65bf8c830e7234245b58b1f21e2326489e8cc51a8e1d641e08df7222e3eac82d87571ec940e6702909114ea37fc6348fff19224db49648b2125a2349c75192d3025e05046fa8c6115ae480c13e8c4b1fbe3f4c8778b71271a3fbc8648ae1167e3f8a751cb7f19164e948d99368a5a738149694fff9ffe3a8a992c79d26493ffe5bf936d225e41fc71c536da6da37fc7ff90391a4e4de47e68ea29beb2dfc4908df4a237381487490ed191a49bc85583910b4e44f281ccb7f1ffe4be46fb889912ea46cc81c920ea6db2dfc9b68dff1ffe446c7518cc925f237dc0058ed0a2372dfc96584470972372c6ab8d8ca0df3a448f44fff9bfe355c6c6912b16fe42445d28e0514ea37fc9d2936d2596355c6c68dc72176340c67b8c5d0c7e2b445d5845d186e394c7e98f111646342458f8b411eea26549428ea3034e4d2c7ff93531c9e3f643a28c6f24d62e0a7ffcda524de3eec7ff929ea697448c8488b2326e631745688c69191e465c79e830326964c527ffccc71cde002c3a283b51c5637dc86c913517da2e1c82c84ed22122e0a729cba52122318456b8fc718d22cb43d08fd316463c6c7298f74a07f407c6d58ef108463b845988b35207d49be6d28dbc9e333bac2b78f18a12b2dfc5758aef22592dbe8d186a308023a6a64acc01072a462c6be833317713e668d18c951f312e4e6b78b931ced40a61ca83331afa18fc6b74d7ba3463a6c7a58d07190635ea6fcc975199a37e497652a7a24631749534d49a1222b445138c611a913cfe70285251e7d423e5d28b2b035a3582880cba1194e44028aad09122aa42ba62fcc0518bd4b6e63292daa0372cf4848532199b61c9c9904e2da08e39228aecdeb22b92fde5f88bf317de49ac83380871f1140be95582b91c8d48768488a67148e3f9a899d1a31c92343c1ca8e9b1846191439190479882348263dcd570c1e331c6608e7f18f635aa6d3cc051f294bfe59692fea753123c6028f949b372dfc6cd510f96fe3b8470f8d9923a12d4e8488b530e92443a66cccd91e85340e5bf909125fa4e949d192ca99672e7c41b8e22a3470f0c8484deb91ca4242734c9cf2121497633e9090a5570b5c848501f8ff2424294bc49d21213bae07c90909c0b290c84853678dba4242891c26521212e963bf909097472e8c5d28f5ea0d72b8463f503596fe42ec6948e132595316683d8dad1e8a4304414808b1f1142767158c26a49b2e7c9c54ca18c7e32825bcc16f02563c745bc90ec9817302c5d0844324993f2e6658ed09f934cbc3a2516197de47ca80eccc7203a2dfc8b08cc71c2145868c58a89133a39d280ec3b51da138466fb800b1da142866969350a12718fc93a533798ba045499b50d196e2434298acb2d16461dfc78d8f751fa621147ef90932629371e5bf859b0d3a372a978cc6515a24bc2812ccc9229637b428d9188a29b3324768513796562d5c89b4f479cd6) (q (ReplayFast.packedGroup 6 0x29d45688c611fa62cb46348b2326e23dd44228fdf16e22d0458f88570a921f0c78d8e5319ee34245758eab1dc2373c77692fd186238b466f934b066230e4956821b0c923f9a956d2ad15e62df4655852312ea4e946ad90bb1b1a3bd47818e7f18f63cbc9708d1d22194ab69568add27262e4a56ecae51be23bd47788e7f1aae4e946c692f91cba1d646fb8153218217c47ad8d0722654ab631f8cc7255a3cba68ec7451a3943466308fc7165a2c8c6348df1188a1d246f58447262a3f4c7ba934507b221148688fdea5fb3bb49a99126959b29d47e08acf159a148c77a860f1be236ac2118e1f1b3242f413d8ac723764b2c97e90951cfe3b845908c8b241644b484289eb161238b27e0ca750a463bd43078e1f1b3242f44ba827b158e340c7e085231be236ac2118a751dea183c70f8d9912ea42f45c28b8b158e2b7456c8fc718ba318463391bb22a24b0c8478ef116c645a47834add8a4637c46d5842314ea09ec77a860f1c3e366485e8ac71e06319c7e38add15a22b5c8dd92cb225a497480e9127191e3be46e48ca713d2441469d92429f8339fc63b8ad115ae46ec5d2d2cb241644b263bca75217a25d45638fc718ee317463091bb174a4542883d1071f8145a6715924298cf29d42918ef50c1e37c470f8d99217a25d46338c6518ba31846e48c35174227a48b452ff992239fc97f52d98a464b626c4c7cb1b113e268938ca99d6a00ac6204caf99fe3b84657930b843222c47164caf964248cc96593a3195e31dc6308b0522a148ce85e9017241648cc4f5912c995f2b447e34cffa2b6425471bd3a32595438689692caa09f39fc7148c451de63bd46b5808b08fa37fc6e44bf7a202372283dd1cd239e312286ac3331afa4bd47da90d5225537ce11e8df2a2ab45549884bf38a4637dc44c8ccd22952fc65f88bf317de32b45e88ccb1da21d145578d3b1c5641ec6d689591e8a3d0c4148bf719962fbc5f98ed1155e36b47a18f4510522f445f88b7d076a413c65687451732002c7848be3067605848d490e1195a328c8ca9333026e2e0a870d00d08ba399460c90e1170638dc9358b8b003a223467f871f201d38de6688ed1034e38dc84e8aaf195e01f4782930b1c4e001c7a24bf797ee2e0c7b28c19266617fc8d48ca91f1220547c85123a2464cda98ad315212137ae9789090a26f37ac89b52c1a58242428dbd1b72121463e98892ab231d3bae7759010a42737ac909519f9cd2467a722d2ab1c8936ee6dd9090960b38145824d5d9c0a35728abd157212148ae9159090a41b37ac9064e899d124242998ceeb1b56341c44a876d1b6637240c09330987f37ac61f4def9bd637ba8e7ce05239d3bf677e8fa69b1f3bac6c75253a4a642426e5cb7f1b9530e67028c38a1af39a486b4eb19c0a3ac2901d203212148469089090a0db41b4848522da55648b297dcdeb25f52cf659e9090a70b2dfc9c24aed96fe2bb26c1ce051b054e565bf8b812729364e5bf8d929eff468c7bf51f196fe47c299ece052679347e7758d1ea67737ac99d506596fe41925d2ce05174a2c329a2cba526894b9e9739090a74b2dfc9d252fd96fe4bf27d5cb7f1f5548566f59214a5a3381496852bda57a42429b8d3712121316e8918c5aa2a72dfc8a9538396fe4e0a73dcb7f1cf539b67028e6ca6fb2e949be5349974a4d229b7cba526dd4b165d292c4a5872e94961538796fe4e1a8c1cb7f23054e8e9d190909beb4dcc848512d96fe44b291ecba5247949965d29264a32f465c8485249a4924242942ce052509488e9119090a5274a5c9495199a44a424294dcdeb2535497e92f9090a3b34764848523f974a48fa91cd239212147be5d291eea4c34984848522fa45e424292ad255212147465bf91d0a46738149194fc79f8e4242780d17721213f4e7e990909ddf3bbc9884de99bd23e9a76cced91f4d30be7028c2e961338145844b6ba15e4c42781cf0326213be677c90909cbb2dfc72e4fbf96fe3efa809cb7f20254d9e5bf8be89fcf3f9c8484ffd9ffa42428afcdeb22be4c4276bd3671dad4b267128fa69be3370c9884dcd96fe373285dcb7f217542f65bf90bca4bb2dfc8c9515196fe45428bfcdeb22fd3b4e8d18ed2a337448c8cd4e87a2463a1a858d29721613fce7f990909fbf3f7c8485191a62246448484e99974a3a626b0cba51ac134668d18d189d87468c7614c2d9c0a30b274ecdeb1d393abe6f58eae9d734a5c75c4e179bd6385a723d2ab1c8d30ae9b38c2a9f4349747d04db5a4ba36d2625ce05189543be70290eea1db38148764f75974a3dd27b9d1231ee543ae70290eaa12f4a5c3d24d1ba6ce346a74dd1a31d353d2e8d18f4a9c5f4aac7174ea9a2463aa279ed1231e793cde7348f369e674aac7994c4da5563132798d1a31e613cb67758f2c9e573bac7954f299dd63ca2793ceeb1e4d3c9680f8f249e4737ac7914f219bd63c8278ece691e393c6e5d28f1a9d1f4a5c2254f179dd63c5a6b3cdeb1acd3c566f58f149b0b37ac6c24f0d974a3c326ecd01f1bb1358e5d28d62a0bb291c304883d1bd6407c6c28b5518622cc459a8dd8a6ff4dfc6048eeca6ff4c445bf8ef30c1e387c6cc90bd215e2c445e68bc90c7e4dfc29f87190d6a3c0c7788523270a481c4678297028e388c6e992cb1afa417469492fd25ea44d474790171cfe482c6e6537f9bd6) (ReplayFast.packedGroup 6 0x183c6d78f371bfa373a897cd99225e41fc8e84dfd9b5637f46d9802701b206047d04f378a7e3cda9d0cb7d16f6331c897907f1a8e378c7d95297a52e002c6fb9186a52f332c7684f378d46485c79b4eaf96ae2c947578f211c5a4a5c9d050fd96fa2dec664914d21fa1d14631900ca6c742ec53a8d2926c646646ad8cc92142453c5789127217629d49b191991ab6314c78e909d06662ee2850cb6321424b2c87e8c632311428653a8d632036372a578d0bb14ea4d8c8cc8d5b1a522bc414d92cb0f3a42848a64af1a6c6100485d8a752332356c664856f184e2abc627901b1e5230dc683931aa6c742ec9b18a7518ba2bc29b1cd5b19924d8c8c481a721ce1d1453a92d518c22b5c6129127229e10047e890bb1a5229d492d8c6518ba2b3c5658c611ab630dc664909d21fa3b4419992cb155e4b145a28c4f2636341c1258f2b1bd233e433482972462374a92dd0bb1a5229d48a78bd12386496c6ad8cc91da21d145578c4f16f2341c26286a3204a368498d8dcf0f3a44548c492d525963ea47328ad7258a054c6f44b79a176496c6ad8cc91da21d148a791c318022de473092069fa32d8c99d8def1862455c5888b7895e330948938af124b62d8a9b1cc25224e29d45798dcb26c62bcc6e590bb1a5229d46ad909d1da243f41998aaf2596313c5688d631bd62d1498d92c516c6092c6f48dc924622daa9b1cc5d191e3b562268e86984b42ec6948ccb184a3b546128bab199633ac8958ed1173a002c74a8e129dab356c76890fd155e4b2c6278b4506764c6a612cccb14ea42ec8c492d515ae31847e38cf70e923bb466d907d1ab62bc45b18f1d1802309283eceed19b6448466581a721ce2abc6d6907d217634a46318e6525962d1419d8ed509da36849b14b79a29e470c7558e4914ea303466f8d2106623a6c4cb8dcf1f5e42b49458b78a4b7453c8e18c0114ea323c2268f3d1d0e371c6e58e5d15ae027c7e38dcf076e386474a8d75254a3e6c5b582c31b92496c9034af194ea466462e914f1dc2291c578914f199629d47708fd116ca2d5490385371af2002c74a9083240e2c9485d8d2914ce361482e838325964a9481a9351106e2dac5e38b891d1a3bc27e8cc311c5a2c4420e920d1b9e3b443a290ad24d60bcc25a8b7895e3449c2268f7f267638b25bcd2d516d62b5c6e483b71f8d4a9685d8d2925962e7c81a4bdb98ca12147234f1d8a9e3bb27aacdf70eae3d52981c33b25f21d646fb8fab0eae3d567a190d799b63bb28eccad118d206b45ab91d899ab153c6028bb89b4f30146558b93199e35943ac8d7d1a860ccc6d38eed0e3e3f149a98cd524da22348074c9595de3aac5f38eb0968b2d145b19323192a3bb272fc0070462336c2a78c011cbe42fa5a2ca751b9e4c8c6898b4526da435c7aa8a891dd93d5659187191ca62b448f78c7b239a36648a88dcb1b1a355c73f8f5514ea3bb466d8d651bee1d5c7a193030d9a291c77a50d7a64641046e78b4514ea2c8c38c8c7b1a264db47aa93231da2002c6fb918aa0832a247764b1982c23b625a2cb2314ea373c38c8ad123de394c6e58d8d1aae4c8c7768cdb14ce359c74e92fb1e46343c0248a47168a4dfc58c8ccf20822cc459790d71e3a341c2928bdb254941065918a751b9e2b448f78e531b9636346ab9323158e2b14770904116f229d45688dcf23de2b1c7298ac515e216447708e2d20563f449918d1721e6319480187551f8d400e6328ad118d22c8c78d89770a4a053c801831120d61f4c7c04b799c5a4074952852516f12f6e5ed8fca98f72b444bb8f1aa54b39fc77a8ef30d124a92991cdcf224e4c8c8938dcf18f6228c4c58a071e0e262c4518a750992224c1548997150a38b47708b3315de348c79990ef1b5e3bd4779906f1b913c1e7838dcf1e7e29d45688b6f1b9e29d45688e991d52301479f90ef1b5e3bc48df83331afa32825b7cef51d3243ba783cf0316d63aa47788147052e3c1c6be8ca098f729d48938dcf15a247bc63d84c91126265c54290ef1c5a36bc7708b33165e348c5b78ef51d523ccc6e4906f1de64a4c58f8eed2586338c77891a70baa46f263dca7515a2373c8f78e53224e3cfc63d91cd21de4a9c7aa8d9922a22cec6ea532396c61c6490b8a670dce359a837cea9180a0b94837932312893cce6328c991e652dbe6d78dab14ea2b445918deb1b923c349628ce51de242c45be8b7b08023bac91886691e5a36cc2ea824719f24cbc69e900d065a3e32858cef30ade42c26eacb931c361d646d7912714ea3bb46ea8b6f1dea304c779922d1b92443667191a696df10043518b6f169e3cb263dca75254e3cfc7aa908c9d5322d4776508d9dda30761ca8c01258e1d646fb8d7d00160ccc8738f95183a42345c14f559ca62b448f78cc7239a36646669150a1df183c70f8d9914ea4a9c7298dcb22a236346ab8e7f21de386e4ba8e1b17270e5477650ef9bee002c61351ef903247ba736d15b1d56449c5918c8d1f1239b4877844722a14e960178eec95cb2bcc5728dab14ea36bc56885230c7e2c8c6738c451cfe363472e845d255a4e946818f1122a633dc58f8b411eea4d2c42b92c9028e2e4c1e08d7d20aa12346748f551a0e3aa25c9d34d1726333c937929ea55b29d46308ad10a46333497c851b0eb237dc7298fc7113233dc7209173181200bc9a390c0a6e3))))) (q (q (q (ReplayFast.packedGroup 6 0x32046678d4315ae49bc7da8fc7089a33dc7b9904b19d230245fd9366a267356c66689752266219c9bb9279231144ce53a90bb1a524a049658ad112ea33348a78df11bd618fc97c92dd0eb237dc8c492d51132146c63092ef1bda4d1c7e38ed91a0e0cec1b78cf7084649bc6d98eab1dda03646049133218138d653a919918ba33ac63490bb1a524b2c8958d0315a24d246e38deb268a2eac3a48dcb1fa64c547888e35040d448e90590bb1a5229d45b591230c7e2dac90590bb1a522e4431f8a75217609ec9a880131a864bd46ad938522a92e46965829b035a37c461185230b5635bc6fb8d7d113212346fa8d5b10ce33347a98b911c81448e89192cb04f6388c85d8d2922464b2c13d92f91a86004c9a84e239ab645549a880131a863ed468785ab1846484e5928a672425448e5b58a7521762c8c6fa8d5b17e637c480d936f1b952fce97c8df7113225d4666886717e6146c7204bf3a5f22fcc8c44df594ea4d246fa8dcaa41742ec694920b22462dac7118d49259647bc89190bb1a52482c5b58d49259620dc71185230c7e4b545ce93851f0547be29190bb2456356c97c8d4300264d426a4ca7515b235244c591ee9c4729d45b58ad9217634a46f8915508c6356c71192f91afa0ccc6fb88990eb2402c8028de31a8625d453a856f08c62b6431f9381106e4da496a851b259e49e456f9347144e46bc5e68d0719f23a3c6528f1916ae308466b8d0f184643047768423231e49bc936923e9c474b2c72991efa3de372a91fcfc51f29448e90590bb1a5229d48918bab25aa48fc9408e53259548fe5d592d5217634a453a8d5b247e493472992caa47f2eac96a809f14ea318485d8d291be227c47298f3d259632045cf8ecca247482c6d78a75217639748c48ba12246397485d8d2926d24b2c40c923ea247356c5c5912b1cfe09ec41b91231a4e315c6a180131c45493613d863f270a4932905cdaf241639fc5938ed51dae2fe46f8523f94ea2b4491f4bf9a31239746e784230c7e44ac97a8ca317e6341c52f894b0d9a3bf476c926f19322fe48d78d2719d220d464487db1e622d246154ed7a17634a476a92cb1cba3b5c8c48dcf084629d485d8d29259637ac76c8ca7174227a48c4863f22564a8497a4ed796d62c8c9b74ed5a312397453a90bb04f62e749c08d5b18ba18fc41b8ed5106e18fc5ce827b270a3e0a76acdf11c46004c6a190df230e320476a926e964f42ec5938ed714ea2eac96a8c6115ae3f1c67b917717564b546e79173255a3eec6038c0118123494611925f16d54ab653a863f09a609ec21192ad005e4e146b7937b0eb244348c852ad9be245542268b9f15de3a4c6608d26a2ef49bc8bb935322e53b5e6ad827b25f2350c0099350964f2eac96a90bb1a5229d49658b2714ea2eac96a8c6115ae373c2118fc719ee49e46838ed716d64be49568d7d1be237ac3a48ed91f76393c0b0819b19c6302485f926f238a3bf2593cd5b22a6340c7888cf7163e2d04727934b26a649ba8bbcccf179a3b328e2c0d922653b5e80d8f011be2252c76c520ba4163b5c90590bb1a524714683920b1b9e108c8cd851b1a0e2eac96a8a75250246bc5b58ca5231e45dc93751c5a5962e2c8e28a7517564b5456b8dcf08462c9c5b59249255a32346f8926f1bd62c6276bd2791715482e8c48e5d217634a453a8b8b27024df49654b8ba176356c5c5920b1cb9471622384b91b952c9e6838a751b9e108c5b98ed9001e2f6c85d8d29245e372c96a938125962c9c6f58df11c5a1b34268911aa33742ec6ad8c8b14ea317474391c523352dce8558dcf1a0e252c0b0819b1be249bc77e8f990802036471681bb1d3532a6654926e9c8f42ac7238e2f1c5a31c45b9803f1dad4a1685d8d5b17564b5457a8a7518b62c848e283fb250945de5d592d514ea480c6e7842302c23b648bb9090971742ec6ad8a7517564b546308ad715ea322c8e28b21210a2c2471650418dd61b347af4f8d9f1a2f5a850cee116c642846e74bf19d5a369461190ab24c248b404d8ed8a4ab2d5c92a8e2d0c8a45fa6bfcf1d1afd37f69b691fba1564c2c611526198463ab48558da524c23492786cfd9198e4232577c40116d3322423e803f1d363cc45b48c711dae38b2782c8a50aea3d0c7a288291c4d3fd67fa90c095e330041998bb89fb3331c7ec52979d363dfc3918e2c9fb33b440058df70e8a2d8c7ec907f225e449a5d1cba3263640327ecccc71fb22ccc598929716c63b4400587451bee2bc47688aaf1e0a002c7848df70e8a2bbc5758a4726c63634595838314ea2b447868ce50f8626542a48d851dda2c7c8fd8b2b148e0e0c53a8ad11e1a15246c28b1f1dda37ac768800b16662cc467d8dc91bfa338c89f8bf1208243128fdcdaf22be183c9458e1f23f6366429b92ed20fe18fc97c8b871716449c8a88c8f089a3cb45a78f3118e2346c6b58cf10176305c60c8f8d1f4e18240c08db31c492bc696590951b32387c3078daf20fe37f48934fd996c62cc45978dcf1e6e332c768800b0e8a37dc83fcfab258d3cde79b9126a2af2c6c7619156a52f2d8c94b907f1fb2002c6fb8ccb1a8d4286523853f18c62d5471685e32419318e592929b1e4247461f78e2ca0ff449c897cee1148e4cec7168def187e3dfc322833116360fc47618fc714e94a5e5988b33165e4a5c893912f1c3e) (ReplayFast.packedGroup 6 0x356c951914f1dc235cc7818d490026350c7da918718ae343c9378d27014a2da26a4cb9f04f6479a6f6ca7518ba3cf47438d1f813e372a6b9d20b1b56108c77690bb1a5234345a292cb04f648b46ad914f13e242846008b931f6a35f46a18333002635cc77884d90c12347c7938cf725f9467e8a7920b1b56108c77090bb245a356c9158dcb022a467c9378d291a1a2d1496592d5173a334c6558eed15123a2c8c58c230eb235f46008333201e1c7c7ca51e7906e3e0a916d20b1b56108c8a791c31dc248b49378cdb19a22cec8f38dcf1bda4a8c85d8d291a924b2c3ce8e8b1846300478e8d7f1a263d9c72f8ca519462d9c82f8d9f235246248d88f049a271e749058dab0846453c8e18ee1245a49bc66d8cd116764a8c6898c011e3a35fc9008f671cbe05845b38d9f2352483c7824e8b8c7a2c945338e8b16ae18f494d522da41636ac21191e71b9e37b485d8d2914ea48b46e48ca52166343c5a292cb0f3a333495893691bee146c44c8dd0a167482c53a8ded1b56108c8f38dcf245a3724652914f1dc242cc7168331132e3a6c68387211b6629246668f61113237dc97c51e7999a4a8c85d8d2923ce4b2c9058dab0846453c7708ded23863aec79d916518462d5c0d6913716ea38b4391930324dd3aee951914f241636ac2118ee11656308c8b2cb931f5d3cee9058dab0846453c77092a31a1e3cec61191c3199a3ebe6008d651afa350c1998f951f8a337c8334ba398c23f1a79dd20b1b56108c8a78ee116f63bb44ba8f3aa3cf482c6d584231bda453c77091e718463bb45ab879d16f63cec5d189271de20c4c7c28ab500263a5462785f1164a299c78a8faf1dc22d9499d9165240d3ebe7168c310c8a337c7d7926f23120cec75d5165927e45949374ba3a41636ac2118ded229e3b848f3921318453cee68786e724de334466d833b1e86001c2ba8f3b1b3e2e8a8f3cb3723ce3a542f882031b461d348248013241636ac211879d25463bb48908c011f3647ac3ce8c011d7e2fb48f382031b463e6c55a8faf0586481a8f5d1890a36134c8f591bd17aa24447a65201a4021d5c0038e951b3e3d1a6f6d20b254637b478190bb1a5233344ba92f91bee22649a392cb1a86004c9a853479b56108c53a8deb168a4bbc6e44deda29e482c6d584231dc23aac85d8d2914ea18fc97c8ccd250225d46fb8d7d259622645688b4525ba4c0c8c492d524de146c6308ded268e3f1c6838e7d19ee36cc7768c09238a42fa784cf5b0be2141c84090871e123ddc70488251f194a8e9058dab08464a8c7764b41a17634a49658a751ab644ac9d18bab16823c42745ce9d1c59467e85980a51c5a265c8cf52a3a546482c6d584231d16453c7708bf324de336c7898617173a41927a8cca319a21b347a84f13975642ec69492cb22562d14667818d1946219c7a88f131e852fce5798dcb1756453c6d584231dc242ec6948bf315e6372c8a78dab08463b84533933b1c5a30c46f78a03066219147bf8cdf1ffa342c92b90909a17341c68584e70f2e36cc6e78ef1109a0bcc74f82971eb617c48438f0917363e3a5f9cc2318022fcc5b292070586307c19989451b3e34dc6ed938b259644ac5a2818d1dfe219c98f4bf39dc238b46188a030bc60cc45f98cdf18023ebc2ea8d0497e7373c34889971ff94e2e5ce938a9d17482c6d593a508454a8e8a7920b1b56108c77090bb1a5246249518e951d164b2c6e08b4517e63a82745c61709a63e12951c89923124b5459c914f241636ac2118ee1217634a453a92a32436356c745926f22a6482c6d58423274a4e3c7da5153a596454c9a593a29d4342ec6ad8a7525aa2ce469492cb22a64e8c67b934b24de1c9c27b8ea09d171d5c38d85f117c6336c39384f71d163d0c6628f6309da173471352a394ea4b546308ad7229e482c6d58423217634a46e78b4525964a8c69b91ef271e4be28f7cd5b013e36ec7e98c311a122c4466f9108a71f482c96a8dab084642ec6948a75271e148c6a1801326a14e3e9658b4517e6356c8a993712745448e5a292caa41742ec694920b22462dac9c78df10a4647bc6ad8df525964d44705c5230c7e4e128f7d0bb1a522fcc8558d4925964e048f792d4a71f42ec6948a752332356c9c78e0b27024b2a9c7ca7520364b52891d14f24163b842118daf14ea42ec89190ab271e356c62e919b2176482c891938f1ab649345728bab2255466e6f889f1233639fc71a827b22662e7c53a89f118ba2bcc6e58e8719023b32899d2d515ae027c6dd8fc71fa64af479e8cf70e92342476c8c81191e4a7c67192ed18121d649a992e11c394e3e8558a75217634a494092cb1ca6372c5688e989c1733ec7059090a24718fc8a7920b1dc2108c85d8d2914ea448c6f8938f231244cc53a863f224637c49c792d518c22b5c8c4920b195636bc6759199250a3f1c73f8cf70e9238d48258c09253d44ce6ad92810a364b2c8d78deb194a3b629c7cbab25ba4e3c89551238c7e49348918bab25ba44aa891d0bb23122b946ad886724f12b9696a90bb1a524934965914f24163b842118a7525ce2b92905d0bb2416448c8999123241632ac6d78a7519d631746598ceb224642ec6948a75249a2e2c89592cb1756371c9d192d526e2108c5724cb39be2466431f8b8b1cfe38d413d8b9f196620dc93a8ecd0e9a004c101918925aa)) (q (ReplayFast.packedGroup 6 0x31ec75084231b5629d485d8d2919ce4b2c8ec8af31b96358c6f8818d1a1a309c5578c4f204a3d4443390ab24de19147164b6796ce3a842118dab14ea42ec6948ce7259647645798dcb1ac637c40c68d0d19924ddc4338b6b204a485489b88992592343c6e081471ea52d9e8558e2d16ce3d848ca8b829ec32cac5b5841d16ae4d2e0d68f2298f747645798dcb217634a467392cb165629d456887191ac14b8e6868cc90e8a3b428ecd2d5165a42ec6948ce725963a842118dab14ea47648c48a75217634a467392cb15a23a842118dab1a1a4b8c53a92d518c2462485d8d2919ce4b2c5958ad11d42108c6d58d0d19d6371c9d18c7b16823c449a28fd31eea4d2c58f8b551be2342442b92c9034e43943a28f6124d62e0c6928a1d1f762dfc27b91751ec616e42f889592642422a8bacb7f09ee3d8c8ba895903b24c845f44f61a4de3874855928b253d4b8e6ad8cc90a3636e47328aaf189e4b8c6f88deb258a0e0c76c92c9194a0cb47b08efd1a0e291c77551d9a3b22daa971d1891a1a36e45578c4f217634a467392cb14ea4b547298ea1031a486c97190ab1a0e1b3452f926f1dfa1b9c06c929699cf34346738aec9ebb080c69d8ab5173a34345e88ed121ca3d7465a8545170630545e75253a15649bc9298e2c9d43343485d8ea11ab643f485d8d2925962cac53a8ad11a1a42ec7508d5b245a4d8c78d87190172373c91e8e591cba37c473281531de13a86916914f1a1a42ec6948a7519d63174750924f1a1a3e1c6e78ea119ce4a941018d3b1da232046968a7518ba48b479e8d07034e34c48c4524fa5962b449d18b41225648f47768bab249e372c6048f110e8a3f4c9a58b551a122b8a7c3d14f1dc2343485d8d2914ea31ec9658f871902332c6f680a524dd3e1e7508b9f1a1a3b440058e95106e3e1a63dcb2b0e3231ea750d0bb1a523a845a292cb1b9e48ac7458b9d1a1a20dc9b18bd11e064dfc30b8f83156a080c69d90e51da215146fd522b9d42373c53a8c5d245a34348a7918925aa069c6198ad724563f4c19b8dbb0e8a2dac9bf8d091b924a646184ea199d634349b1914f1dc242ec6948ea11a42300c6864d219a1a48b49b18d2118de2e748f386171d163c0a637cd0d14ea31748c492d515ae3f4c6848c6e9a434c3469d87451a1a453c7558a7518ba48b472490bb1a52481c6908b65162242b47698b9d05e632ec8824ed3a3124b5456b8fd31a122b8c88b86e70c8a32e47698dc92622424485781a7244a4dcc61e8dc325964d540054ea1a59644ac6fa8eed17563c0c70c8dc11d414c366868bd11eba43949278ed1240e15148c48cb5196e2c445ce82f3261948b66869363217634a49168f4f1e064d646e38d1f2596373c41b861718063e129acd22d1a1a4d8c7a78f03217634a46ad8e59168a4b2c41b8d0d229a002c74a935898073a5470c8eec9cb306346868867184e39648124f4f9a1a42ec6948a751e9e34346018f2f217648b46948c0325962e7c41b8c0b162242ec9928d5b173e33dc6a08bc319ee110c8f98eec97874b5404f8dcf096a1d7a605cab51f0d3cbe90385371a593d3e7a78d0d19ce34b49528537034e3a5490391891e5e32e46054f4fa5962b449d18b451ab62e8c96a8ca31742205494a4d1f822a347a696cd0d21ca34b49525325973e20dc686879d264a479c7a78537156a46248ca9206980734348a790bb1b8e2d146ad8cc91da21d146018d0d19923b445578c4f213a141c53a833b26363d8c81291891786063483e8f61194a3bba601ceed18124a2c601522da17634a491692cb14ea2b6484791d9165a372a916d0bb245a356c87e8d0ca45b42ec6948dc725963a2e6868a7526c6453c7708f011dda20dc7458dcf1c323a547c39351179a2e7430b8b87231237c40d3924f1b921d141da90ad20b22e2e2769206a3a3152c8e8520b96963d2a686cd0d19ee482c6d58423229e3b845c5926f217648b46ad8d2914ea3bb49b88ccf26a62f347664b8ba41636ac2118eed229e482c6d584231dc248b45c592a31d0e3bd473f90bb1ab634a453a8d0d26e2453c7708e3518461b9c99d8e2d0c8a3a246938f9ea6e34b2c9a48dc726e2372a686d14f241636ac2118ee1245a2e2c9518e871dea39fc6868dcf14ea42ec6ad8c5d1a063f1c7e08ad915ae3c0c84992d49a4f349c0098d4318ad38d613d8c0117263afa743d20b1b56108c6868dcf229e3b849168b8b14ea42ec6ad8c5d1a52466474390bb245a356c9058e351ae6372485d8d29245a356c71a919f2596482c6d584231a1a373c3b68eed199e461c5448f549d0f49bc2268c8f225e3bb4743919f18462bbc72e92cb09a631ac73f8ef3174e4d7a635d20b1b56108c9518d27198245926b9ca7518ba209c1db8e871f8e2b5c6e5519f94ea31746e38b23232d38d69058dab084634346e7914f217648b46ad8a7523323b845c58d29190238d4640920b1b56108c6868dcf229e29d4770919f1ae632049058dab084634346e792a322c935ce6118a4726622a247aa8fb4a33f482c6d58eed084538d69658e351bd6371c73f8eed1b924d147798c231e3a4612686d14f241636ac2118ee1245a2e2c85d8d5b254634348cf8d731cfe3bd477989f1214237b46408c8f24de3bb478e8c0519b6335463585d518b225126b9d19f217634a49058dab084634345a292cb245a) (q (ReplayFast.packedGroup 6 0x18fc9818caf173e3a02697d1271872049471691cf1ace3b846b58383267a425414e8b9525954cc65b58ef30c1e39fc93693311a52387c6cc8a471872049471691cf1ace3b846b58383212a4b2c62b8d2f1f3d4cc69989126972b2e7c740c27b1d0147ce5448ccf19b63024606924525163c146fb91e29eb7333c5998b2f189a462c6838f54a43b3bb460492fca2632d8c7768c092142291c6d591311b562d8c799926d2142299c5928a471dda323461c812521d638b46b38cf301863b8441e8b33165e3bc47228d191b924874671859718120a142068f5b0be21dec21490cd1a6647cc5ca8f6b20ae0a5c7ce521d9b66060406c921ca263449c66d8ccf151244c48c28cf71b9237cc0c081b51e55346664c84c51a313cce69490a116c63c346228f331dc244bc6e4906d1a523c346228b63214236ac799912f1b923bb46048cdb199e2a248988cf71be6291c0c081b51e5541b6893906d098a3dfc7164df39b6622547aa8f4321b215d40f483e912224a2c90389291be544c65448ccf19b636ac89890c11cfa1d642ba8db321b23d140c08ced1a2a4872897ceed225e449c6678a8923093cce6948f0d239a366485e8c4521422d8c5238eed16662bac5978a752662449c7228f331b92165c6718f491a523bb47868c4516662cbc53a8b63148e428499891271e66372467185971c8a2d7c5b08e2d1f4a36ac7148c09195a31742268c8f1b1e3dcc7788ce9052e4134653910f2096054c96583831dd63cb46d98cf9050a3c22826c597209a384c96583831dd636cc20693391b8a3e427a4d15b20424be41258f490eb13cce2628f32a66329d46678a8923164cc47aa50a19a522d8c7768f0d1aae373c8508c1b16622cbc6228e7f1e6e3bcc6678a8919aa3592936cb21148e299c6c34e13973e384a617c8b1185d361e10c8b551e293c767768f1d1802361c9368f1d23152f260978e2ca4db1d646be8d4324da48fe199923e9b0f373c6c38a89199e462c6948d0919b63c3467d8dcf1aae1d646fb875719aa3bcc73f8c1b18023d0c8d48087218133566be83330eb2336c6e78c0919aa43048508cf701162ccc6e485a31899361e6948a891e1a36bc6228b6b0c1e4b446b591e31afa0ccc66a8c1b96c64db45238a670a7e359a840c76d1ea9421e31f845d210e420429b8a1d18362f5c6c38bc71792250a7d9cb7b16fa3eca883cc2921792c2664589eb161130a66148d989bc330246f08bed220d476671491f09a5336346644c299852387a664ca75199242ec69491d92596394c6e58ad11d3147668ec879d26a2476468682031a764532664d1d91a1a33241018d3b2299332666491d90f3a4d42664cd0d23b2332467390bb1a5229d48a792cb174646249bb84231dc24d8c6e78b63184e427472c8aaf066637c4627931b1a0e092c6e48b1123be2f6c7428f02962334348ec8c270e8a481c58882f3222e337c7765377a17634a49658ba3231234348ec8cc919ce36ac9bb8dab217634a49658ba31cba44046e38f6d1a1a47640c68a751992392c8c851019be22c8c9b7537796d64ddc5d191891b562dac5d08d0d14ea47646648deb1db24cbc88089e90342420498d90b5049645ca9bbcdf1031a4ddc8558c23180a398494a8443170647646868cc90e8a3b4294acd0d23b22e84651929497b7003c5ed4f6da3b242ec69492cb1746462453a8f6d1e023b626e3cd0d23b233241bc8d3b1da12e8e53a8bab25aa2e8c80d8f011b8d2e8e53a8ad11a1a47645d592d5174633dc28d8ce71b7239945578e2b189e43148ec8d0d1b72002c6ba8e6514ea2b446739363258a108c9648dab02a62dac8559231184543166e381ff218a2d945c584231b5637c40c6921b1cb642ac7278c2318022d62862d1d91a1a36e45578c4f001629d45688bab25aa2e8c67b851b19ce37ac0ff90c514ea34348ec8deb1b722abc6278745229e2d146188eed24362c449458f02a18b108c6d58df1031a486c72d90ab1c9e308c60088b52189371e8ec8d0d1cca371c95a8b651716108a6e3d1d91a1a36e45578c4f0e8a453c95a8423168a30c490d8b11215a371a5c5cb8b1689371e6e48df0a56b47646868dab1db237c40c692b4a3b3339c53a8c69217634a46ad8c5d23b24b5456b8dc72176356c6738d0d14ea30cc8958c2324de332c768800b1d2a35d47ae8e13179a4d2430b9155177236ac78e84229b8f4b2c6e393a3164637d47e98e531e363dd47888b4110ae2dc486786db040e17dc6f59314a257453c77084231b5647648c490bb1ab629d49a4912b0c2e4552619d1d92312134c68690bb1ab629d461990bb1ab6323c0528dec98674d2430b8b8718663d748aa81a71b56108c9b18dcf1e064c347808745076a384c6e49059179a42b45c5512b98663d765cf8e12986734341018d3b034e30ca9a4d1d9231234349a882031a76069c61951d9a17634a48ec8af31b9629d485d93491ab547669658b9d1a1a47645ce8cb71c262e7455a8f5d22254766768800b1d2a384a673cce723b22eac8958d0d1d42108c6d58a75217634a467392cb23b22bcc6e58d631be206349718c7b16ce2d745958b6d184e2abc62790251ea2219c9294b2b96aa29d45688c691656324c7ef8dab2696328c5d08f6d22263b646848c9d1fe54d2e5b5832126952d9e63d92e31d42108c6d590bb1a52339c96591d916ce) (ReplayFast.packedGroup 6 0x3aa49c38ca095e313246c151d9992a2f9c6c19150a16f42dc80b8c9523b14e1e6008d7d06663a42804d0091dda4e1c5788eed270e338c795920b1dda0e545b18b571b01482e9058b63180242042648dcf1a6618fc91f8d6f1f822b3467b92c321823bc42ea91bca103300431f90811a52473c7958cc11ad6183c57e8ef4a10335946be83331d212bc68938a89199e2bc45b1918b2102373c4158a6725f52bc65448af12315482e5ab8d80a70f40247768f2b270e343c544802f072a449c6f88b63024a32346e48b571e2a3264905538794ea2b64804938716c62d5c70192052012380c9c38b631dda3fd4616938716c629d477691211e564ca46f88dc9001e48448f98f5b1861481689386e7024a481478a8aa916963b0c7e34ff5999e29d4795882b043222c46e78e2d26523b846f88b2f1b92003c7fa8d64a653336c9944ff599b630243ac8f551fea341c6188b331899380e9c38b6316ae3bb47958a671c062d5c53a8ad9001e425c7558ee124aa48446d28c3123be2efa701cdc91be232846fb87571b02449c66d8ccf1e8613dc6e7882b25f53606092917e977f301c5df52118432484284bcb2f166a425a9c3ca751dda3cac600863f1a6637240078fc11ade35f41998e909a6730047958df1194235f41998e90a01334a47768b2516c640241ca8d571e562c8473f8ca11de940266008d7d06663a42563cac714e940fe5638a74958b2b1453a4c2d9b9e30b45a192fa96c33ad47c48b5518813d2e6448dc919323d2a5afcb5f16c238b481f8147274a148c31f8d6f0eb235f48048d33091a4e1c6c08d071c0637226b6d24d259530b65ab863d1e413cfe6948d570c1e39fc79f8eb11b064b44616912d22a235ac6b68edb25962dec5be8e6b198636527accce31eb13cae7768f2b1c3e183c6d790a119f6449c78684630f7608a46e78b631de22e4c6008e91066617541238e2b200e34f492191cd191a46dc6e492f7215a2e6c9038669127e0a5c77b4f0d9e1a33ec89384011fb22e4c7958e1f0c1e36bc85091cd191a46dc6e491db08021a8c2648f2d169e3a6a8edcdcf23b64bdc0dd802b1c5a3b848588a749fb33cac8508fd916c648148e651db980248fc8f1907aa5ef3004671808b25ee47d291fc7591afa350c856923ea40b2d5c59481251e4133ee7958e1f0c1e36bc8508cfb1e1a333c54491cd240a2a2466790a115e2476c6008cdb17c63cac70f860f1b5e36ac8f19229218233dc4888f95128a36b47a28f431052341c6d9818114ea3c9c78084631e3a3722902cb63148e2d5c3dd9205165236147908b4d1056373c8c28dc913863c5a914c5d524523c12578cd7d15e13cae53a90a11e562d8c75c912116a631f49114eb99a5242847958b631d723b845238ad90ade1eec7578f29199e3c347768a891e3247446e791f3230a30c410c8c451e02372278ccd2919b6428475c8ee1148e2b642b787bb1d5e2d5c7868d671e420dd45a68b291c5a3c6462292111a0e478286dcf5521b547866e48f4323c21d5a795ceed1e522e4c5788d7d23153ca66cc8a751e52373c85091991dda42f467d8f2b22ca333480b8e352596406c8a88b2326dd3cae850915d16c53ca6850856f224e100435184631e513cb679684ab1e553e265928c8d024a43ac0dc8f149e3b1db46e750a19a5233ec6ab8f0d1dda428460083951e3a449c2008f8919820a748f18759078235f46a18e4d066646a477690a1072a3e248f18d7d066647d28d4cb6b1de636ac73f8b21191a46a4671933519123f9c1998c0109923e546e790671f893f9e6ae80c303723f9c30491bf1de146a66d58cfb2352372466f90151bfe1c34644cd1501b233c449c8db29f133bb485083951f1235f419991f51a523e246be83331a861d647868f1d224e322477690a1072a30046ab8b6b1de6183c73f8d6b08fa4b446ff8dcf1b923e548568fc49f1334a47868f1d224e322420090a11aae3e246948f1d224e4b7c6e786a31e1a32242008eed21420e546008cfb1aae3e6496f8dcf1e3a449c6068e2925a2132475a8c491b063aac6cc92f922b538a66948eed19be3c3478e9127191242841ca8c0119f6355c6228e29209e35ac861847d221637fc34b8dc89f33481c1618f950baa3e64714904f1ad6430423e8c831e613e26779860f1cfe387c6b58d9908fa4de48e783fb007e3e2468d8c2b1d5631c45808aeb1e62386c22691509f334b447cc84c9189230c46c18d991c36456a96fceed21420e5496f8eed21420e546008cfb240e3a142ea93311a52428490382c31e1a3c748938c891dda33ec6ab904f19ee386c6aa8eed14ea2fbc6818f97066635f48c58ca1224e30e40158e2d1dc22ccc5978cff1b32387c3078daf1de6391477a4d03872a3e5c1998d7d1f6a18fc97a8a751802175486c8cb9218233dc6818c812316449c9638ca11aea487c634907b1b32435485e8a75162e2c6c7e38c6518ba31846ad90bb1b1a454461a8b051cfe31145fb8ef2a1ab43546c6904f19222c846ae8b0502823f7c5688ad721c1435631f8a7518020e5486a8f9aa663430465c9164991334a46468c891c5235aa78eceed21420e5467d8f1d199e3eba850cd291dda3c346ab8b63148e299c85093311a522d8c5338a471e6649b48988daf0c1e387c6cc8d2f16c6428479991311b5e183c70f8d991a2e333c90e8cf714ea)))) (q (q (ReplayFast.packedGroup 6 0x332e5be8b7b1b4a332c66d8d57151232fc87391d51e0a069c80653a5a51648347dd4f2b9b5633d46d7860f24de387c6658d991aae439c0d38cbd1b26460e6fb92f89b2736ac6708daf0c1e366c6c991829aaf002c3a28df720fd36ae6d58ce19c22108a939cce124e543ae9858c2f21d638b40dc8d869c2334a47088d571e564e9477a8e7f17262d8c3078e1f1b322f449c38a750c7e2ca4768912716c2049475591cf212a4cf46b58b9525964b9c73692f925ba435a594cd290c7e38446ab8f2b274a3bd473f8b9316c62ca43078df11b564e1c7c48d290c7e29d45c98b631e564e9477a860f1c3e36647088d571cfe2f449c38ccf23164c0c6fb8d7d0eae49147e18f651ad6473c9858ee1172a42548ad4f89a24e2d8464686e7024a35747c48eab239e33cc58f933d1ad63bb46b2875907823d647268f4aa1af46cc6f18fb29ecb435c7b24b939a524e1c5c991f5066635f479593a51dea183c70f8d991c22355c73f8a750c7e4be48c58d6f159a4b9c73653a5a74a32849d287591afa0ccc5f38b63186234a49938d7d091a1d645e88e11270e3ffc9938d7d06662f9c5b18bd11b56436c7088fa5212a3664291907aa1b74b2c29190db16be4e1a7ffcdaf188a29d43078e1f1b3242547ff915a98633b846188f55224e1b9c61f933b1c593d569d28bd1199e3d525b0d1270dce2d828add2cb25ce456a83dcd7d06662f9c5b18b25078239349c38bd1274a384486d91270dce32340928f8921d641ec58f8cf3053a33047768689191235ea993cd4300264e1c377932697a338445e891cd1b32448c7708f2b25023bd46d78fc91b9e4e1c65085230eb235f4246833317ce2d8c5928c3123a21ad477881471cee1a247764c31a70e2d546188de71dd947468e88c6316863c8a5e8cf2b25023bd47e48bd11b9e4b445788d991892478c6be833317ce2d8c9c3936d1b0640fc5628de307820a746d78e11168a148c92692cb192a2cc459a91390dd64bcc77886b50ee2407c6ec8ce519f23eb280fd01f188d32566c18c9516423b84625902b1f9e42dc85386eb1c864bcc77886b50ee23a74716812f2002407c5bb500190224002578cdcf192a3cac9408ef5270e2bc46be833326da2f9c5b191231dc2312c8968b451ad92bc679592811dea3f2465051239e564a0477a9387249a448a5f3d29d270d4db694e936ca50334a46e78e111aae39fc9408eab17ce3b8457891270c1e4b446b58e1f1b3232549c38b451b4e2d8c625912d23b24b2c661936898972c84625827d18f243b491c8bc8a50334a457891270c1e387c6cc8e111aae39fc6e7938722464a046d38e3922b52bc6694860f1c3e36646e78e111aae39fc9c384c915e23f0479f4fc99a52373c70893871aae3cac6878b93274a3b445b18ef5224e183c73f8af116c2387c7558d991f83456c940912297a337749c35123a12a448a708ccc71c222f448c58ed195123bb25e8ceed224e331c9c38f2b17a20e549d28bed16c637c499d8ed100161d146fb92f91f823f247858dc9228a30c27e0ccc7224e2f4479593a51dea183c7688a75001637dc9768fc1159e2e1c5c28d471a761d1470f8d99217a2b1c7d981a726464e1c7768c09251649a42769206a647373c99192cb23764974647809f014a3cf2970ccdf25c12f469c38eed1812331c5e88cab21b2331c0058df71ac9436687391d507d2069c90390d919be1d646a1937517323c2c7d853879e564e1c5b1908d1de63bd4781860f16ae387c6cc8ea9211a3cac7798ef5198e3c0c8908b391dd944868908eed19b62a249138e2b00fa001c7a18f451052389c6bc800b0e8a37dc83f4ea9a24e1b9c7548ee1242642540d693a125953bce9d28ca1211a331c6fb800b1da14236694938716c62c946ab8f2b211a2c7c5ab8eed1e062dac7798dab0c1e39fc9d2910d1a523324795938716c642345ab8f031de6183c70f8d991aae39fc5aa8b251b6234a49c38b63211a2d5c779860f1c3e333c68b8f2b1e064e946cc8d571cfe2dac7768b1f16662cbc65092fd1eaa33dc4ed8dcf1b9238e4626915b1a0e37e26d8cee118624c2c71691cf185e04bc64590ed1b6213dc2918ccf1236380466c4db19b62373c292827d225a45449658ff926d1443689386e7024a35746468ca116c2473c679875907823aac6b5910d1c9a4cf414e8f4aa11b34a49c38d571e5642347818b6b1de6183c73f8e1f1c16366489393a5199e40246948e0b224e387c66793a51b324e1c5b1930b239e35ac8f18f551b9e3ac46c191c30d9a17748a88a751b9209f456b92bca387382c89393a5199e478c6fb875723ba470a804cee119423d546e78e3922b61b346fc51c3a386336c7a14f5589ee3d52705d38716c61b9c7c4508da11a2ce4776508d9a5242349c38b631aae3cac7058d291dda355c7958ccf19b62a248048e7f1dea29d473d92bb0eae3402705d1270dce049475492131cfe3b840d68ef51f4a2b349658e0b26a142369c38b63164a3cac8468ef514ce45fc97d91271b9e148c86d4ea9a70e2d8c3738c3f1d5238b286dd3a5199e13dc86d4e2b9c5635f48468cc7275542366948d571cfe402459c8eec9d534e1c99d8b62a70f3cac9c38f031d5242341998d7d194142369c38eed1e563c0c7548c0117714e1e9c38cc721194e1e6948eed1aae3cac9c38eed167240229c3ce7f1dea) (ReplayFast.packedGroup 6 0x2b5e53a8ad718c22cb46348ba91fa63cf45ee8deb16464d147298f7497bb4e849658bdd1caa405a79ecc8f1e7934ee53a8b7d16f633743078e1f188a441c6cc92431f664e8431f8745076a34ec6fb900d1eae4be489a8af5034e11746f88b871f722bec5b58cf7076e421c76c927323912bee57d8d591c6e4b5a57dcafb15f23f1a92ed25d25ae4b2c62e91969eeb3dd49ab88451fbd3cf62268f3c985f30bc89e534d8c7e29d497c934d203637c286bd23321ae4be2919d07f24664b2a687cad914e92ea659b8ba91a1e391c7da8d43002609ec9a84e479752391c7958ba91c9e2dac5bd8b7d1a1e462c3ac900d08ba477453a8cdd0c1e444497f4e479e563114937929f1b4a343c53a8e4724de4a7c6d28d0f14ea37746048ea318123cac6228da516fa2dec66e860f19421a243ac83c11afa43048068de71c9a0ccc65c8cb1202a4a740388ead224e473c6b584051dc93a8e6f890bd1d4625d48148e909c8f2dac7238bb9199a18fc5be8b7b0a4632843ac83c11bee403444c845d0a3639048d54bb9a5f237c46be90bd06662ee2723d1071e563114723931725953a8e8838f2b188a391c83f92ca9c9f2dec5be8d0f23161d648068df70eae35f453a8cdd0c1e37747278ea3188a3d4c7df4e4f9be2393c5d98ed918ca0edc5bf8ad71f8d393e6228b2119ba183c70f91071c9e366483f929f259639c480b925d15ae42145848e2ca17b291c7564ba9975242f46919147227e11748ee8b3923d142f685e8b37197a460c66e8f2b0c1e2ccc7958ddd0a36117453a8cdd0c1e3114883863f12ea4be48d5913b0eb237dc6be8df1113233ac9658c29275229d46308ad725f235f41998df70eae0f04824875919a22f8c66d8c0915123d0c9a98bc51a0e018419d8cf71db22f548179231257a2c846de8c231a4a43ac9708d0921d14af695e90aaa7534a7c7d583331f7e4ea40628c2325924c2c41e87711acd2cce8888b6a997b29d47958cdd0c1e32f453a8f2b1666377453a8cdd0c1e3114883913b1be241fc96590171852316c4f5937896674bfc5b551dd8c7e333c8ee8b3316624a7c66d8a8923160f046fb87571e8a3d0c68a88291a0e38446da8fa119d233e40c090550a4637c289ec21922792ea65d491871a86004c7cf4ba99b4a2ea459c91e897533cac6228b2104f636945d4926f253e3cac6228b211b4a2e7c6aa8ead14ce361c89e8c2f19023b325d4cba904f618fc9c28f9e975337c48af8ead26322ea475f50bd9b4a42f459c91e8a17b18fc5bd8b7d217a4be43ac900d1bc6117456f8d7d066637dc44c83c112ea33347958c451b4a49bc94f92791c8237c48ae8ead26322ee293cd26f253e3cac6228b210c7e42f497c87591afa36945b59279181237c497983951d5a299c6c3913d274a3872979c3331b4a4bcc6f8926f253e2c846d28a671b0e44f470e920d19be419c7dd52f3a3ea3ab25dccc011771390667c851b14ea3904979884d1f764b24708920311fa253c2db8c291e4a215c96550bd9b4a42f459c91e8a17b33743078e1f1b3242f453a8f2b188a391c9658c35164218fc66e860f1c3e366485e8a751e56377493c907e986b4c5c5b5501ba332406c61a4e47964233743078e1f1b3242f4738901724ba2c2456b9085227949e6937929f1b4a148c344802f1ade1d646be8de7091a0ccc70e8e77253a4b2475687031b0d444628d8cd1188a25d497c8df711321d5c90c911114ea37c42b78b7f18ca1f9490192792366341c19d8d6b21d2391c8e751119db20584888521999a21b3448d9218a57b09f495e4ceb9be233446758ad11bd6434476c902102c23d7a65eccbd1b3647c48b58df72596333c31f934d262e41fa97fcad918d2337479592ff188a441c5909317259630a47389017210a322c58489eb1fe23fbc9bc922f224a431c63f531795b24c5c61a8c8b0c36492283fd2e715a2434461a4e4f99b630245e290c11db233dc5bf8c6515ae3f1a89dc63f199e246c9a687591afa44ec7df8f538c7e333c9a68d7d091a246c3ac913b0782148c22e832725b23d4c20284f71ad64b447274f2b9e5644fc7d992431bee41fc3a251079b56441a614cdab185249725f8cce117e143466d590d11a512dfe6d58b7f212236bc3078e1f1b322eac96a91931b1a4b2c8ac92f11b853bf66d59154a24f34a470e912704322ef2708ce111df945ae6948dab22d531166d58c451a512b1e56391baa24b2b1c8924ed999c23b625b5cdab16d533766d58daea2bf36ac8af51479b56451a964cce1259137c66d58df09ad735ac694519199c246425d9ccdd17653cae7958d0f167a3cac68781a7198e35946fb800b1cdd39de29181471ced2cf665e8df7258d3cae7958dab167a2daa7d9c00b24852cf659e8fb31a76490a795d3a11bba2cdc7958ccb197e4a7a665cb3b166e3cac94f8ccb1d5a3c5472a91829e2b36ac7958f15166e4a7c67a8daf0c1e364c59d8ccb181211740d38cc70c7e439c0058745076a355c6fb921721be3eec5c3928b24d213b482d4d939b26387c6cc4f15964a299c6b38f15163e2d546d58daf0c1e331c73d81a7166e4a7c6d590e50e8a355c9c1913d1c3a36949d28df09cf732f46cd8e7b25960e0c6f84b3d9b5618fc6638a751b5e183c0d38e5521ce002c6fb8e1f269a36646f890bd23322cf461a4cbf998e30728c1d1831979)) (q (ReplayFast.packedGroup 6 0x20dc5ce8c811d2545468a893951df932066228c81199e355458253859bba4b645798a7519ba183c70f8d9904f618fc5ce9385188a4b64590827b0c7e20dc5ce89211f76311496c8cf5164209ec5ce8eb71d9a2ad40098cb71902333c8898d43160a0bcc7da8c2f263234a47568d251b4a2d8c0158bbc9f773eec9698c811d254e168a88efd270a36ac53a91550c2e479a669caf319a64b64622932f14ea48ec6f8856f16422b646ee91f1194633743078e1f1b3231dc655863f25f233343ac8df71afa22646f592cb225a47ec97791af171e483c76c8a491a0e0cec6b5933318ca38445ed8c85239e320c7178d0915a62f34617903b18823ad281dcc45190a0ccc756903b1c3a1f6c6ff4e1d9c3a337c7df51fb988a24846fb8757113235f43ac8a751be215bc56c8cdd0c1e387c6cc8c77164247ec8558c4512422c8475882f70b4e0e4488d8e2d1f56397c5d9929f193e3b62855cfbb215632a46fb87570eb23eac5d99190995336946548d5c985f31140928c2e9bd7311497c8df71132333453a856f15b2366463b8deb1db23c6c9778b8f1b562dca91dcaf325b247c40c6932f19ba183c70f8d9925f233346fb88990eae48ec96c8c4525f237dc44c8ccd031a33743079089188a337430792d10a4a35ac93286eb18aa4b22844d0891ad6473c7a8914b10ce35547dd523ba59644b491d8c45164233346f38fbb188a24840c68b2119ba183c96882f71ad6446c37592189bcf4b64622818d194633743078de69aab35546d25089a5b24be46fb88991946422278dcc451146149478d532f95e62dac8f88cdd0c1e387c6cc932f19a64b6462292f91afa0ccc6fb889919561d641e0863f25ba25d46518cdd0c1e2ffc96c8c4525f237dc44c863f25ba25d46668b21194633743078d891bce35ba5ffcbff23f6301462f871f246231146aa8f951f563692918d1cf241e35aa5ffccd325b231144908b2119ba183c7dd8d6f25a20bdc62f8d6b223615141c586eb24622ffa997d12d25964b6497c8b6b0eb235f453a932f25b229d4568848d1a82401c5b58ba1233a252c76c8c651f8e33dc59d8fbf181200bc4a18e7717ad4cbe6f88deb265e3b626fecdfd188947ee96c8c4512422c846518cdd0c1e47ec642920f1ad547ee6228b0525a647ea6f3cde7191a32146d290411ad5379e62292d9160a35547a88da49adf31147dd8ead10563ac26c4cd890b5635bc3ac83c11afa3efc1998de72302416a8f8ca7519ba183c8f88e1f1b3147c65798c4519ba183c8f88ba5202e45449be92ca974b311457992e7174933d667a8c45988a3d5c6f88cdd0c1e387c6cc8b3b166e404c96c8a75203a369499d8cc7197e403c9638bed17d646646be8e1917e2442493052c7a5b2407453a92c7275638645f88c0724c1403e96c8a75203a331c5b5900f25b645843a292d919a62e8487391d50a8a3782807d2d919a630245d08cc719564b1c3ac8df7201e002c2a290e6a027404c3a29242966f2cdc8f4519995e629d48cc8ad919ba183c8f892ed25f22b1c8a88b230536358296dd2d91b4a34244f48ed9098a0edc96d533b88024cec8238645187e0cc470b91571efd2cde96c8b370802407465f8ead164a457c8ae8a671ace3eec40a8e19258e45843a292429c3337dc70c4b37a5b2331c80e8b3724de4a7c60e8ead217a2c948af915d14ce2e846048d671f7639e440a8df7219a2fbc9634d678a7e485c6b34e799b4a38647dd4f57988a331c7ab8df7001639e2579caf325b1334e66992d89b1316ac4c68bb11b114b6659b92d91a75355601581bb208d4ae613d92b91aaa3cf46b852d9a5b22e7c5d48c391bba31a409284c900562bf48238e2d1d5a3eec94f93191f5e30047da923f197245e2634d2d9106e18fc53a8c69164232445cf8ad904f62df45bd8ba91872345c66e860f1aba473c6ef90d719e605046b58df1178e45747ef8cc118ae2cec5ad87590782411c8068e4d1b2e414c756840520b233c471e9055115e43fa5cfc27b175230e45b5863f106e2e7c86b81250056411c7568d5523d1435e66e860f239e35ac6608e92a5b34b646f88ba9191a33743078a7521ae343c2b78d1917524b646f890d7203604945ab501b94ea30e4264802b208e38b47568fbb253e4c647d78ccd220e406a68cd1cf1c3e441c6b58d99203634640d88c771db2329490788991bee4bd286bca7525b22ea461c8b6b21ae29d46f88ba919ea337430781252582473c9658d9b1c3e35ac88391b31b3248ca86bd0d70056411c7568e9125f2441c6f88cf5175241fc9658d59202e27ac62e4e91980a1d646be83331d2247d47cd8bf52025435e53a8cf519ba183c8e78e1f1ad6441c6cc90d6a5b32ea461c8ddf15fb049401590471c5a3ab457e929e9bbf18fc2918b7d16f62c845d48d1719ba183c6ae91cf19e635ac6608ddf0eb20f046a1900d1c9a414c22e840519e24b6482a8fb71832213487f4d3b966e34ea823d0471c9134ee6228d3b220e331c5be8b7b269a1d646fb900d0016069c61e4c07980e337c88b4f3da0262ad2960d2c11751317662e8f3ca757331c3ac874527552bf61ca8c010c7e2bf25abcb57164a1eec50b8f20a69b331c9a64d3b988a33743078e1f220e34ec6cc8fb3274237dc7ab8df115ae35649658a75164630dc9d08ba9247a373472a92d7191e4972960ca172581) (q (ReplayFast.packedGroup 1 0x18fc66e860f106e2e746ee8b6b24ea4ae46fe91cf1ad633047494ddd9bba4b64579938514ea33743078e1f1b3209ec5ce915125b23114590827b0c7e) (ReplayFast.packedGroup 0 0x19a6311496c938119a5311696c8c4504f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000040182010000008000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000040182010000008000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
    exact eq.mpr (j17.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  exact peel_all [8,34,47,58,66,103,106,114,135,160,169,175,176,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b67,b80,b84,b87,b88,b93,b104,b117,b121,b128]) rfl
