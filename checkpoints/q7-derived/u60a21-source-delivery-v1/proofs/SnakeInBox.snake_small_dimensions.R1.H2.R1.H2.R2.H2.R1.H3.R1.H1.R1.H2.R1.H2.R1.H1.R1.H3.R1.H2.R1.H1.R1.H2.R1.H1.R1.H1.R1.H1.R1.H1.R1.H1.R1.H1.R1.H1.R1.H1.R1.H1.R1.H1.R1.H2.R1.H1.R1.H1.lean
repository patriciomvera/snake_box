import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 5014111)) (leaf 123710025212113)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 127005338443943)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 70927023743041)) (leaf 4440573)) (.fork (.fork (leaf 35737416622125) (leaf 980510172086854270676569718796)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 54155709)) (leaf 70926621122649)) (.fork (.fork (leaf 123709622509781) (leaf 693292363247137775041065943048)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 123710025179345)) (leaf 55958169)) (.fork (leaf 4260169) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 58384719)) (leaf 54532587)) (.fork (.fork (leaf 130307497500845) (leaf 48934106112023)) (leaf 55433817))) (.fork (.fork (.fork (leaf 53598585) (leaf 26)) (leaf 4358525)) (.fork (leaf 136904298930329) (leaf 4276487)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 58384687)) (leaf 4440531)) (.fork (.fork (leaf 70926084202605) (leaf 4358455)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 131406606508239) (leaf 4227369)) (leaf 103915996749877)) (.fork (leaf 46734143692805) (leaf 4505999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 111, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 66528440148023)) (leaf 437603017411)) (.fork (.fork (leaf 4587973) (leaf 69826975031351)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 54139323) (leaf 708149458509379421723259224078)) (leaf 136904298930377)) (.fork (.fork (leaf 96214716899371) (leaf 140204577906811)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 119310501748873)) (leaf 4506061)) (.fork (.fork (leaf 4473239) (leaf 120406926254107)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4587983) (leaf 140202833862863)) (leaf 1109271653573455062324326301760)) (.fork (leaf 458543538941) (leaf 437737251523))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 53328528793617)) (leaf 615)) (.fork (.fork (leaf 51407077454) (leaf 86322064891931)) (leaf 4243739))) (.fork (.fork (.fork (leaf 58384681) (leaf 40266702889)) (leaf 461765157637)) (.fork (leaf 52212482138) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 53332555735117)) (leaf 4522397)) (.fork (.fork (leaf 117111747322053) (leaf 140200551833759)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4571561) (leaf 53328528744465)) (leaf 671)) (.fork (leaf 4342047) (leaf 1178595087880760525202285363292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 54628696190)) (leaf 4424149)) (.fork (.fork (leaf 35738356211743) (leaf 48933166964805)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4276485) (leaf 95118293082253)) (leaf 639)) (.fork (.fork (leaf 443643552467) (leaf 86322065875085)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 693292364427837482149534138376)) (leaf 54494462076)) (.fork (.fork (leaf 444985893593) (leaf 53762445)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 61027123585067)) (leaf 861672762837928402911926845468)) (.fork (leaf 58399683) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 128108474425541)) (leaf 4210967)) (.fork (.fork (leaf 123709085573265) (leaf 121510330736797)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 4243787) (leaf 65427989127267)) (leaf 4210999)) (.fork (leaf 114908697059465) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 135805324288227)) (leaf 134702322458677)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 99517815234611)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4555237)) (leaf 4489727)) (.fork (leaf 140204713140347) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4505987)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 53565813) (leaf 56875785)) (leaf 4407803))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 55531042054213)) (leaf 4588001)) (.fork (leaf 641) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4489709)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 136905641205941) (leaf 836910939368709853920291733522)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4374809) (leaf 61029808201775)) (leaf 95115071070253)) (.fork (leaf 583) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 136905775325399)) (leaf 35737416605737)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 443777786579)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4588005) (leaf 131403384938543)) (leaf 4407799)) (.fork (leaf 68727597867061) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 140200686117023)) (leaf 119307280490633)) (.fork (.fork (leaf 53008689) (leaf 70926889590881)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4538769) (leaf 16084304263614980227)) (leaf 139105067180253)) (.fork (leaf 85214231748619) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 125906229502117)) (leaf 473846227747)) (.fork (.fork (leaf 119307280507017) (leaf 96211495673871)) (leaf 52232238784583))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 55974555)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 56187573) (leaf 473711993635)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 846815668756404478836625522758)) (leaf 4301323)) (.fork (.fork (leaf 461496689413) (leaf 643)) (leaf 4555191))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 140204444672215)) (leaf 53942691)) (.fork (leaf 35738356228129) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 70926889607277)) (leaf 72019286728707)) (.fork (.fork (leaf 7194383321030331514884) (leaf 134705544192197)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 119311441764563)) (leaf 47833655336967)) (.fork (leaf 120406926319643) (leaf 62129856897103)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4391293)) (leaf 44535388905541)) (.fork (.fork (leaf 48051224604) (leaf 4489631)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4571523) (leaf 4440571)) (leaf 911196409186092209084383756336)) (.fork (leaf 4424105) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4440499)) (leaf 4374791)) (.fork (.fork (leaf 42682916941) (leaf 99509359386645)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 4424189) (leaf 466060649233)) (leaf 120407194820635)) (.fork (.fork (leaf 52232641437767) (leaf 58384767)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 123709622395033)) (leaf 4407731)) (.fork (.fork (leaf 53795217) (leaf 4374849)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 119311307448473)) (leaf 1049843277800734667185996464168)) (.fork (leaf 53959077) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 467671458581)) (leaf 35736342732817)) (.fork (.fork (leaf 453979579121) (leaf 1010224360840251973481320742936)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 911196409186092210183895384112)) (leaf 445254361817)) (.fork (leaf 631) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 128107668971721)) (leaf 66526426865737)) (.fork (.fork (leaf 14844279480323) (leaf 931005867666333557036501762104)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 62126769446957)) (leaf 140204444672231)) (.fork (leaf 48934106505241) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 43354087511)) (leaf 635)) (.fork (.fork (leaf 139105067245789) (leaf 649)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 99517816152117)) (leaf 439079592649)) (.fork (.fork (leaf 58022805) (leaf 55531042086981)) (leaf 4588013)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1084492905179650891422031331382)) (leaf 645)) (.fork (.fork (leaf 4342103) (leaf 99509896421429)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 55630449)) (leaf 62129856913457)) (.fork (leaf 85214097530891) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 69825498701903)) (leaf 55401045)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4260209)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 54696447) (leaf 85222151577731)) (leaf 39035280089091)) (.fork (leaf 130303739076653) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4440541)) (leaf 52822711)) (.fork (.fork (leaf 140204578660475) (leaf 4309321)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 625)) (leaf 85218258313243)) (.fork (leaf 101716973494325) (leaf 4555189))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 47782756376)) (leaf 56531679)) (.fork (.fork (leaf 123709622493337) (leaf 1247920940039705221737177874552)) (leaf 4211047))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 51133264076869)) (leaf 4391289)) (.fork (leaf 123709890896077) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 127008962797667)) (leaf 48934106603603)) (.fork (.fork (leaf 99509896388629) (leaf 1158785629363652716749034913876)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4407775) (leaf 14844950634499)) (leaf 61029942616163)) (.fork (leaf 56908557) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 460154348287)) (leaf 139100905971885)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 124806046703747)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 57730333745221)) (leaf 96214716899343)) (.fork (leaf 123709622509721) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4456951)) (leaf 69823350956063)) (.fork (.fork (leaf 57105189) (leaf 106115288703129)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4374815) (leaf 2163392811492445440261135065858036871672676356)) (leaf 118209782210711)) (.fork (leaf 101716973658265) (leaf 812149115899473287231209766920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 62127843418185)) (leaf 56628003266567)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 53332287348821)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 16084238292916330507)) (leaf 4587989)) (.fork (.fork (leaf 68727060930605) (leaf 30239724199943)) (leaf 4424073)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 136905775440055)) (leaf 99517413531813)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 119311441272983)) (leaf 4522391))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 443375084243)) (leaf 653)) (.fork (leaf 53331750035473) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4243797)) (leaf 114912858284177)) (.fork (.fork (leaf 56548065) (leaf 65427854876743)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 139105067032699)) (leaf 4309351)) (.fork (leaf 4374813) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 95118829920301)) (leaf 124808194449539)) (.fork (.fork (leaf 464852542219) (leaf 437468783299)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4325753)) (leaf 123709890928845)) (.fork (leaf 935920755438411884356153589818) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 139104933028021)) (leaf 4342093)) (.fork (.fork (leaf 55614063) (leaf 139104664461493)) (leaf 4522465))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 51132727140421)) (leaf 4325661)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 4555257)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4374817)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4522423) (leaf 29139004465157)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 438945358537)) (leaf 55056939)) (.fork (leaf 655) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 112706183602245)) (leaf 139103053652125)) (.fork (.fork (leaf 4473317) (leaf 812149115899509319876720754696)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4489723) (leaf 52642485)) (leaf 140200686117039)) (.fork (leaf 118208171548823) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 648721082183211673325238550535)) (leaf 4309253)) (.fork (.fork (leaf 51132995575877) (leaf 732911281978543932467369508872)) (leaf 4342113))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 822053844696854088489839919116)) (leaf 54122937)) (.fork (leaf 121506572230797) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4473271)) (leaf 52883652708)) (.fork (.fork (leaf 4588021) (leaf 457335431929)) (leaf 4227357))) (.fork (.fork (.fork (leaf 4309295) (leaf 30239321546759)) (leaf 140202833862815)) (.fork (.fork (leaf 136905775308983) (leaf 47832447000599)) (leaf 70927023743087)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 455858856691)) (leaf 457066963705)) (.fork (.fork (leaf 100617059377319) (leaf 57629541)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4456857) (leaf 69827243663455)) (leaf 4596271)) (.fork (leaf 53332287348809) (leaf 95110776053773))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 452637237995)) (leaf 4309317)) (.fork (.fork (leaf 136905775554777) (leaf 35736342732825)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4227393) (leaf 802244385921482852506127581188)) (leaf 53330676293649)) (.fork (leaf 123709085556881) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4211039)) (leaf 40669405231)) (.fork (.fork (leaf 58384725) (leaf 51129505521691)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42334217674757)) (leaf 1163737994057491022557568221270)) (.fork (leaf 4555201) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1134023806189564056888371396682)) (leaf 4391241)) (.fork (.fork (leaf 67626206978075) (leaf 46734412161093)) (leaf 4268551))) (.fork (.fork (.fork (leaf 455724622579) (leaf 451026428647)) (leaf 4276521)) (.fork (leaf 128106594902153) (leaf 4522461)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 29139004497941)) (leaf 46732801122309)) (.fork (.fork (leaf 4473267) (leaf 130304812884013)) (leaf 58384727))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 1218209169838954549289179250796)) (leaf 4325755)) (.fork (leaf 4210975) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 85218258280459)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 53330676293661) (leaf 66528440164409)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 1163730740281207899548793618518)) (leaf 105015105904687)) (.fork (leaf 4210951) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 931005867666333557035696324664)) (leaf 4260193)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 136904835899561)) (leaf 4522493))) (.fork (.fork (.fork (leaf 40132468775) (leaf 461630923525)) (leaf 4473301)) (.fork (leaf 48933703852101) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4260121)) (leaf 139105067245805)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4342041)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4489629) (leaf 70925010280481)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 45636067449) (leaf 585)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 96210421899279)) (leaf 4227353)) (.fork (.fork (leaf 106115691372719) (leaf 140202699514015)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 4325659) (leaf 4489645)) (leaf 134705544077493)) (.fork (leaf 62127843385361) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 50467438656)) (leaf 134705007239381)) (.fork (.fork (leaf 54663675) (leaf 4440501)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4292893) (leaf 688339999733990172990103502854)) (leaf 866625127531766708720460546126)) (.fork (leaf 29138736029701) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4358503)) (leaf 98416693764227)) (.fork (.fork (leaf 137997233119323) (leaf 4571567)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4342039)) (leaf 96218475782191)) (.fork (leaf 130) (leaf 886434585716887172541300916262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 38521659407)) (leaf 123709622493385)) (.fork (.fork (leaf 140202833862871) (leaf 70926084202601)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4538837) (leaf 1109252612881106658073752371264)) (leaf 46843117578)) (.fork (leaf 25840603750407) (leaf 48932092846103)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4342045)) (leaf 99509627953173)) (.fork (.fork (leaf 4587981) (leaf 54843921)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4243741)) (leaf 250)) (.fork (leaf 99517816021045) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 48933972287513)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 4571573) (leaf 4366867)) (leaf 5218911))) (.fork (.fork (.fork (leaf 51809779796) (leaf 57072417)) (leaf 931005867666333555936184696888)) (.fork (leaf 437334549187) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4522393)) (leaf 70926620958785)) (.fork (.fork (leaf 53332689936415) (leaf 53332287348761)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4292891)) (leaf 4440493)) (.fork (leaf 1163737994057491022556762914902) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 440556167885)) (leaf 123710025162959)) (.fork (.fork (leaf 4440533) (leaf 85221748859011)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 460020114175) (leaf 762606125262424593148619816980)) (leaf 4530727)) (.fork (.fork (leaf 53332690018391) (leaf 95115071037483)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 66524816023605)) (leaf 53778831)) (.fork (.fork (leaf 4391295) (leaf 18144022454287)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 54352341) (leaf 1084509830141125496230477217846)) (leaf 56892171)) (.fork (leaf 16079734143533146123) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 123709890863261)) (leaf 4522421)) (.fork (.fork (leaf 4243837) (leaf 62125695688749)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4358521) (leaf 134702859460661)) (leaf 4342043)) (.fork (leaf 1158785629363652716749034520660) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53385567)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 4522451) (leaf 56515293)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 58384741) (leaf 1178586625400023222798062420060)) (leaf 136901614280857)) (.fork (leaf 4276533) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 4 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4211027)) (leaf 80814775779332)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 72018481422339)) (leaf 4506085))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1049828770395719859609753681960)) (leaf 4522491)) (.fork (leaf 53332555767837) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 4309289)) (leaf 58384717)) (.fork (.fork (leaf 4530727) (leaf 62129454243913)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 53926305) (leaf 46574649350)) (leaf 4555235)) (.fork (leaf 4424129) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 679)) (leaf 5014110)) (.fork (.fork (leaf 21441483431939) (leaf 4268551)) (leaf 4325657))) (.fork (.fork (.fork (leaf 435992208065) (leaf 56154801)) (leaf 85214231765019)) (.fork (leaf 128107132035209) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 48934106603545)) (leaf 58006419)) (.fork (.fork (leaf 131403384741935) (leaf 657)) (leaf 55777923))) (.fork (.fork (.fork (leaf 4407791) (leaf 53331750395921)) (leaf 25839664226311)) (.fork (leaf 665) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 54319569)) (leaf 4440461)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 58219437)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 52828443) (leaf 85214097530899)) (leaf 61026049810447)) (.fork (.fork (leaf 128107132035271) (leaf 53975463)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 62127843434569)) (leaf 53331750395977)) (.fork (.fork (leaf 4210971) (leaf 66528037642313)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 57285435) (leaf 4538765)) (leaf 101717107974313)) (.fork (leaf 4538777) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 226)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 120407060602907) (leaf 125908377215173)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 470893077275) (leaf 841863304062557166928214507588)) (leaf 121510330736837)) (.fork (leaf 4432411) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 72019286777859)) (leaf 70926889607285)) (.fork (.fork (leaf 4440475) (leaf 110512261243017)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 123709085556937)) (leaf 599)) (.fork (leaf 55073325) (leaf 732911281978507899821858521096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 827006209981051255601953849358)) (leaf 68727329169461)) (.fork (.fork (leaf 66527500754985) (leaf 827006209981051255601953849414)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4506059)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4211071) (leaf 841863304062557166928214392852)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 53614971)) (leaf 66528440279095)) (.fork (.fork (leaf 457201197817) (leaf 464584073995)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 970595771292620742025836265480)) (leaf 42336097181701)) (.fork (leaf 136901614297269) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 911196409186092210184164016176)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 47834058006599) (leaf 68726792429613)) (leaf 114912455598217))) (.fork (.fork (.fork (leaf 65426915254295) (leaf 139103322218709)) (leaf 673482905652376172523805573128)) (.fork (leaf 56630687948871) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1025081454921766890906921844766)) (leaf 57088803)) (.fork (.fork (leaf 50601672770) (leaf 54499815)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 130306155323469)) (leaf 4505997)) (.fork (leaf 1223161534459014884902752075886) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 55810695)) (leaf 66527500755017)) (.fork (.fork (leaf 44535523156041) (leaf 136904835915945)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 441898509007)) (leaf 35737953542169)) (.fork (.fork (leaf 44535523123217) (leaf 56924943)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 53689057392)) (leaf 4407703)) (.fork (.fork (leaf 44535388905489) (leaf 69827109511223)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4588009) (leaf 4522453)) (leaf 99513654485013)) (.fork (leaf 96218744217647) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 116008879808643)) (leaf 56631493189671)) (.fork (.fork (leaf 4276601) (leaf 53025075)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 50064736314)) (leaf 436126442177)) (.fork (leaf 4358441) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 100615985504407)) (leaf 53332690001951)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 119311441666201)) (leaf 4227441))) (.fork (.fork (.fork (leaf 48453926946) (leaf 454113813233)) (leaf 4210991)) (.fork (leaf 4243835) (leaf 4440469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 17044242358287)) (leaf 69826572574767)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1109271653573455062323789299776)) (leaf 4309293))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 990405230067978467210733617168)) (leaf 114908697059469)) (.fork (leaf 31339638497305) (leaf 4325687)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 56695539)) (leaf 464718308107)) (.fork (.fork (leaf 57662313) (leaf 58384705)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4211019)) (leaf 1153833264669796396540917596242)) (.fork (leaf 101716972740661) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 70926084087873)) (leaf 68726792233005)) (.fork (.fork (leaf 53205321) (leaf 123710025113807)) (leaf 4506063))) (.fork (.fork (.fork (leaf 55450203) (leaf 66526963769429)) (leaf 58383297)) (.fork (leaf 4407711) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 123709085573325)) (leaf 56171187)) (.fork (.fork (leaf 53330676293663) (leaf 85218258296859)) (leaf 4243715))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4424089)) (leaf 34637770743823)) (.fork (leaf 4506055) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 96210421866511)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 136901614280873) (leaf 70927023808609)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4506095) (leaf 101717107974297)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 4325729) (leaf 4243805)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4465183)) (leaf 4325759)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 66524279119897)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 76424849481731)) (leaf 56628003282983)) (.fork (leaf 931005867408065628105368862776) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 124808731320451)) (leaf 52232775721031)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 117110136348821)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4358523)) (leaf 454248047345)) (.fork (leaf 464449839883) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 48930482233367)) (leaf 134705812644067)) (.fork (.fork (leaf 127008828317795) (leaf 4309255)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4538779) (leaf 4358445)) (leaf 4424093)) (.fork (leaf 58384761) (leaf 4260119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 51132995575837)) (leaf 4243763)) (.fork (.fork (leaf 31339772813353) (leaf 4563499)) (leaf 4301323))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 47830836387863)) (leaf 45631544647683)) (.fork (leaf 1005271995260933923337441165334) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4407683)) (leaf 68725718556749)) (.fork (.fork (leaf 55528894341157) (leaf 125909316690019)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 107212249784323)) (leaf 58384743)) (.fork (leaf 4211023) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4342021)) (leaf 4309361)) (.fork (.fork (leaf 42334217707533) (leaf 106115557138605)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4325757) (leaf 4440477)) (leaf 114912858317001)) (.fork (leaf 110511187435657) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4227401)) (leaf 4588031)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 7129)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4571585) (leaf 136903762043093)) (leaf 473980461859)) (.fork (leaf 4432411) (leaf 87421577519247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4538761)) (leaf 35737953558581)) (.fork (.fork (leaf 96210421899303) (leaf 4374841)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 39058595863)) (leaf 4342049)) (.fork (.fork (leaf 4235779) (leaf 4456849)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 42951385169)) (leaf 4505993)) (.fork (.fork (leaf 96214716899367) (leaf 4465183)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 43431850270727)) (leaf 4571547)) (.fork (leaf 70926621089897) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 30239992635415)) (leaf 24740152582149)) (.fork (.fork (leaf 4292909) (leaf 53332287234073)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 4260137) (leaf 55237185)) (leaf 851768033450251791294591041608)) (.fork (leaf 4588027) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 92919001391241)) (leaf 35736342749201)) (.fork (.fork (leaf 95115071037453) (leaf 87421711769627)) (leaf 4456919))) (.fork (.fork (.fork (leaf 4424185) (leaf 767577834835439091427274276902)) (leaf 56138415)) (.fork (leaf 4325725) (leaf 69825364353055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 54893079)) (leaf 4309265)) (.fork (.fork (leaf 107211712913411) (leaf 58384737)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4473337)) (leaf 58384685)) (.fork (leaf 69827109511271) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 54712833)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 70927023824991)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 127008827564131)) (leaf 802244386511814691661852196868)) (.fork (leaf 30238247673863) (leaf 734096635537178628))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 4292961)) (leaf 124801482793059)) (.fork (.fork (leaf 105014032031895) (leaf 58039191)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 136904835670185)) (leaf 70927023743073)) (.fork (leaf 18143888236565) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 478275953455)) (leaf 443509318355)) (.fork (.fork (leaf 4374789) (leaf 871577492225609516479219892256)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 445120127705)) (leaf 455590388467)) (.fork (leaf 871577492225609516479488393248) (leaf 4456937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1242968575345848894931856703606)) (leaf 4391247)) (.fork (.fork (leaf 70926889525313) (leaf 140204578889967)) (leaf 53582199))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 84122774184073)) (leaf 69827243532351)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 4473333)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4571565)) (leaf 58186665)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 43433863536647)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4407727) (leaf 62127843434573)) (leaf 111610833232003)) (.fork (leaf 105015642808479) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 4473299)) (leaf 58384647)) (.fork (.fork (leaf 4374801) (leaf 4243781)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 95110776004621)) (leaf 51944013910)) (.fork (leaf 4506093) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 1158785629216065251710269030484)) (leaf 57731273482279)) (.fork (.fork (leaf 99515801968661) (leaf 66528305913909)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 72019286745091)) (leaf 18144022437905)) (.fork (leaf 4497955) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 472235418401)) (leaf 4538783)) (.fork (.fork (leaf 17043571204103) (leaf 577)) (leaf 54680061))) (.fork (.fork (.fork (leaf 4506029) (leaf 140203773255855)) (leaf 4440557)) (.fork (.fork (leaf 53823291506) (leaf 4473257)) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 68725987057749)) (leaf 57645927)) (.fork (.fork (leaf 647) (leaf 47380054034)) (leaf 4489627))) (.fork (.fork (.fork (leaf 476933612333) (leaf 67626072694811)) (leaf 4456953)) (.fork (leaf 112711552868493) (leaf 4391245))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4538781)) (leaf 434515632827)) (.fork (.fork (leaf 4473237) (leaf 1208304440598833875863278780520)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4374829) (leaf 35736342749209)) (leaf 985462536780692576485103419406)) (.fork (leaf 95117218521101) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 136904298930391)) (leaf 105015105675311)) (.fork (.fork (leaf 99516339658901) (leaf 123709085573321)) (leaf 681))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 21442020302851)) (leaf 1143928535577245169356555534414)) (.fork (leaf 105015105871919) (leaf 130306960662733))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 53332555800609)) (leaf 455456154355)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4571575)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1238016210762704572061983604852)) (leaf 114912455172233)) (.fork (.fork (leaf 124805644050563) (leaf 4489665)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 43433863553039)) (leaf 4456887)) (.fork (.fork (leaf 58203051) (leaf 53332555702301)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 56367819) (leaf 53286355050)) (leaf 52231030431771)) (.fork (leaf 70927023611969) (leaf 4456913))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 134702322327605)) (leaf 4424165)) (.fork (.fork (leaf 58384665) (leaf 130306155323589)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 4563499) (leaf 4588003)) (leaf 822024830477183337389646970892)) (.fork (leaf 58384693) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 42280214599)) (leaf 139103322218701)) (.fork (.fork (leaf 44) (leaf 62129856897071)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 450892194535) (leaf 866625127531766708720460546078)) (leaf 70926889394241)) (.fork (leaf 4506001) (leaf 24740957921293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4407707)) (leaf 86322065793051)) (.fork (.fork (leaf 4325683) (leaf 55040553)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1148880900271092483464258715728)) (leaf 114912724066449)) (.fork (leaf 439213826761) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4292929)) (leaf 54876693)) (.fork (.fork (leaf 575) (leaf 34637770743847)) (leaf 172))) (.fork (.fork (.fork (leaf 43756789853) (leaf 87421577420827)) (leaf 4596271)) (.fork (leaf 59928820162629) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 62129722662957)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4358513) (leaf 53331750412305)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 42145980485) (leaf 70926621089889)) (leaf 66526426882133)) (.fork (leaf 4506031) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 53331750363153)) (leaf 45501833335)) (.fork (.fork (leaf 4571549) (leaf 458677773053)) (leaf 4235779))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 673482905652448238364382052364)) (leaf 57731273269289)) (.fork (leaf 458812007165) (leaf 901291679798411096616602468428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 66527500509225)) (leaf 61026049810471)) (.fork (.fork (leaf 44964896879) (leaf 15971647750865510403)) (leaf 4358451))) (.fork (.fork (.fork (leaf 467537224469) (leaf 43891023967)) (leaf 53332690018385)) (.fork (.fork (leaf 69823216672815) (leaf 138003542139035)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 945862961526514563876414799934)) (leaf 62129453998121)) (.fork (.fork (leaf 70927023349823) (leaf 4456841)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4309357) (leaf 1257824460501553204927940493436)) (leaf 103915996995637)) (.fork (leaf 4473335) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 48933972287557)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 5021876)) (leaf 4391281))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 124807791796355)) (leaf 629)) (.fork (leaf 4325697) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 56629748359175)) (leaf 55253571)) (.fork (.fork (leaf 4243795) (leaf 4276569)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 43435608825863)) (leaf 53332287332425)) (.fork (leaf 4555177) (leaf 51272843340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 99513654517813)) (leaf 80823433846787)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 4522395)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 881482221023039860632889884708)) (leaf 4260161)) (.fork (leaf 53332690018337) (leaf 66528037642343)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4309323)) (leaf 52229017165851)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 137997098901595)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 123709622460617)) (leaf 841863303177095435342177665044)) (.fork (leaf 861672762837928402911926845516) (leaf 51129237069837))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 26941189365801)) (leaf 66526426767385)) (.fork (.fork (leaf 623) (leaf 69823216607263)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 4243717)) (leaf 62128917192777)) (.fork (leaf 713101823203226734181224742928) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 673482904471784551806394269704)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 139103322218653) (leaf 1262776220732490710621275799678)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 4506083) (leaf 4292973)) (leaf 846815668756404478836625424406)) (.fork (leaf 70926889525345) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 29140078338053)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 69827243728991) (leaf 30239724216359)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4473305)) (leaf 53332555767885)) (.fork (.fork (leaf 4489725) (leaf 4506065)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 140202699579599)) (leaf 29140078370853)) (.fork (.fork (leaf 4276505) (leaf 4506057)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 66524279136309)) (leaf 30238650343447)) (.fork (leaf 119307280507029) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 432904823479)) (leaf 69825364418591)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 4473303)) (leaf 4260225))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 53332690001999)) (leaf 4473241)) (.fork (leaf 70927023825015) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 713101823203226734181090525200)) (leaf 51132458639373)) (.fork (.fork (leaf 70926889607261) (leaf 4260113)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 122) (leaf 53221707)) (leaf 871577492225609516479488393296)) (.fork (leaf 138003407855771) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 1247918824308831417896466317432)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 68727732084829)) (leaf 4522389))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 58384753)) (leaf 1158785629363639204299945443412)) (.fork (leaf 99509359501333) (leaf 4456863)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 137997233135739)) (leaf 98)) (.fork (.fork (leaf 34636696870935) (leaf 633)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4538849)) (leaf 452368769771)) (.fork (leaf 48856629288) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 34638307647519)) (leaf 54303183)) (.fork (.fork (leaf 62125695672361) (leaf 4555261)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 35738356146207)) (leaf 48933703852103)) (.fork (leaf 69826572574823) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 140204578824415)) (leaf 4555181)) (.fork (.fork (leaf 66526426865689) (leaf 33538661785629)) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 1242968575382764907675556167798)) (leaf 1084509830362490931463398277174)) (.fork (leaf 35738356211759) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf42c085db0ffe0a244be816d121226a424a807c99fb33140a04cfb912a0b8a67cc3c70abd32c665885eb064d33de4398cbb17762edc65e4cdb8752305c6098cd7103a2a9c3038b35199a1ce466d852c99e73344665858912262a440608607158a32da67ac9970e361674678860b094e33d46588c7d19c60d842598327077217ac1598143030633ca67ac31908120c9a679c6d519cd33c663e865519d133be153881918da31c44ba4ced8fda043c6734ceb8caa31fc674c86919cf2f1420a4ce3995a2bac5f78bed052e069c3b38cb299cb332c5b68b6b16ca33945b58b6519ae0b246188c3519c61ab2672caa7186630e416486ad0ef60302671cb310ef609cc670ca9119bf181c5624cdd995625945b78b6d00ca10f44de852d154e217c2108cdb93be119a66ccb0316d62d9424e8691006a334a66bcccb0752030440e877b0c0e1ab45628c3b197f09cc598ca5316622cac59689bd0a5a023426c4b3199562594081885f011a26f4598852c99ab33446658cd50b122a443038913018232dc5628273011a32fc2968b5f186a0b2265fc7070b122a4430380c1122632fa66acccb19a2244c2c480c116c62da4669c2c918621ab2668c707199708c4667c8dd04e6294c6668ccf165a2cc46654ccf999e0bc43f188dd06da09cc553808d181e14b2667c10309b225946558b2b137933365978b33199732ac4de8cc990be2592663c3190812129a662c49d075204844018ae30c4e037451b80f912a5330e24e8c3d186e2c0c01a86910d5a2d7c1644cc188ce14b265fc6ad196e30ec562852d04e6023265ec27500cd32e65278cb899771b2c65cc80108f932de65b8b5f16ce0b246198aa6996f1ab46188c3905922d845534cb589222fac4084cb38922325c4084cb194f632be5018cad95d60e42655c7550c4132a647f85ac994f06ac2d64ca5940e16b2651c5f10b59328610c85ac993f10342d64c9d84b216b264dc5ad05b2077a64cc5ad128a077a64bc5ad07a2077a64ac6190d6d324e12086b699231ed435b4c8f91a2210a646ca491085322e42888429913132c4214c8781ea210a642c78f1085320e42186af097d320642182cb097d31fe42180d9097d31f64218aab097d31ee42188b9097d31e62d681f701cd31de2d683df01cd31d62d6801701cd31ce2d68b0f01cd31c6421884b079931be42184c5079931b642180ef079931ae421894f079931a653586b698cf102c35b4c658d6e00e416b4c638d6e2ad416b4c618d6e1c9c16b4c5f8d6e0d6416b4c5d8d6e231416b4c5b8d6e1f1c16b4c598d6e01cc16b4c57879a029c4214c55879a29e44214c53879a1bbc4214c51879a0c5c4214c4f8ca6039a626c27b01cd312e3f580e698930f940734c478036039a622cb1101cd310e25880e69883039c5508940987f039c1a48940987b039c29489409877039c4db89409873039c30d8940986f039c1218940986b039c21b89409867039c02e89409863039c56d8940985f039c42983cc985b039c26683cc9857039c07b83cc9853039c4ac83cc984f1de435b4c25874e1ada611c9110d6d30861e6858701cd307e1e681bb01cd30761e68a1d01cd306e1e6868f01cd30661e6814b0001305e1e689ab000130561e686130001304e1e6823b000130461e687ad0001303e1e6842f0001303628381de981726540ef4c09843e077a603cabb03bd301639581de98070d7c0ef4c0180ee077a5ffca3f03bd2ff635d81de97f70b7c0ef4bf99092077a5fbc4c303bd2fd60ef8b210b592fce0ef87990b592fc61e281de97df077c16685ac97db077c55785ac97d7077c45f85ac97d311cc16b4be781320b5a5f2ca6305ad2f8e36f82d697c30c1416b4bdf90ee0b5a5eec453097d2f6e03d84be97b3291425f4bd78d8212fa5eac4c7097d2f4e07884be97a3254425f4bcf8b7212fa5e6c1d1097d2f2e35584be979312fc4dd8842978f12fc30f8842978b12fc23d88429787077c0a289409783077c4d38940977f077c3068940977b077c11a894097772bfc16b4bb983160b5a5dbc9e905ad2ed632e82d6976709fc16b4bb18fde0b5a5d7c47105ad2eb652e82d697571b6416b4ba986020b5a5d3c86f05ad2e9616b80750d6d2e8e35c82d697430b5c16d86b6973f0b5c07586b6973b0b5c4a386b697370b5c2d886b697330b5c0f286b6972f0b5c58e86b6972b0b5c3ca86b697270b5c06f86b69723127c16b4b8f8b2e25025c6c6a312812e2e15f8940971320cc4a04b87895e25025c2c0cd12812e0e54e894097031c4c4a04b7f8f5e25025becad512812dee3a3894096f30dec4a04b7792821fd40734b759282025c0734b73928229840734b718dba25025b7c94110ea039a5b6c9410236039a5b5c9410bb2039a5b4c94107e2039a5b3c941004e039a5b2c94115e6039a5b1c9410732039a5b0c9411206039a5afc9410afa039a5aec9410a5600025adc94102a600025acc941137200025abc2d706ce1ada5aac17505ad2d4e4ea82d696a3190c16b4b4f84d60b5a5a6c7d705ad2d2e22d82d6969300043638940968f00041748940968b15640004b43830a00025a0c9e700012cfe32b8000967b09f40004b3b803e000259cc00113160f3259bc21700012cd600088c307992cce00089c707992cc6000862f07992cbe000844907992cb6000807107992cae0008a3d0799) (ReplayFast.packedGroup 6 0x395e63e8415132e0c9c0878b090fda2a543d44e15844a190426783c3107622ec22085691c2a395c18887d50c0e17ec1718e0719a2336a75ac2e31d6717ec3ea4eb1878e17d2757cd910dc224f4756c8ed1d5714740014e638ede14847314ea99baa1dcc603820c9d4f0c9c4cb8ea5881239ea751cdd709b93a8621981069d3f32642488327132e19dc3d484fd16122a52737c4391cdd3a7648484949bcf33c46f383269d37158443c4e99819e3a5e0ab83ce9c9b37247264e159c2a33ca74ac4d50cda08a2749c4fd1967121c33b88fb19653a466e187b29d1f0f1c52f4d5d98363572746cde7064d3a2e6f383269d13209c4494e87820e224a742c3110ef5393e72783269d0715842794e818ede398a73fc2bd153d39f63d487ec9cf7129c3054e1399e60a4457186271c260372708ce11146d39e66cc898e9c17359c7054e3f99621a6471f4e778622056403486709ceb056403489fa997736dc65d4cb995462b72606cc09181a32ee23187df1976051c65c4e73962639c617c8e438306390c65882b29cbf02d44848e5f12f939be333813509e639b63b788129cd712741d483111cab39543384e698ede10e4733c66709e5399667489290081398e151807c9cc3102465780b09cbf199c4fa84f302da1dbc72d82a305c201f272ec5950e99396e55c8d7f0e51396641d88ba9caf2a442c484fb13f63956034895302b221542d284b69ca712dc0ac80689ca30fac0c34e4f99321244663c997195a331c3054e159c2a0a42726cc2f18e231dc0f34e4b821e28c2724ca371c8f200c06e862715c53916434859c9c87050c4cb4e41830e0fac1de4e3f8c16265a71ec6b11c772ab4126875b08fe33ca71ccde109f6200c571862701ba28dc07c87d5044a17ec32084cf10aa0f0c2d2883b096e22ec0ac844100d206743388a71062200d43bd849d152205043038cb713be33045538ac504e6381c1714e3782da01f44fa84951c6b25f44844e339b9e2174528869e9c6316540f04e2f9a2236d469c8bd595ca2f543144e2d9b6a162c69c86289c570a34714c95303da215449a4e1d9c3a2cac4de84d919aa13ec4018ae30c4e037451b80f912a5389e5f9844e9c4b25a45cd82f49c4735a463f8c7d077a1e241a18a9b115617b46aa8c1b183e319a66bcccb19ae1dec5538c390d5938865a58dad071a387e0cc8b830515387665589650206335427d880315c6189c06e8a3701f2254a70dccd1154d3866401895315c603e43138a3701b9385e303881d05913856571862701ba384e51b8e1181f2254a6fccdf9164d383e5da8dad08d20a2a706c3d502ae26fa705cd911279330659a8cc1199938266a282f310e610fa65bc3a90e7210843038a91103a1dec65b4e039b76380a703cc13166138161e38b269c07066c4964e0194560f526ffc761051537f664a82329bf7222c10e4df9878e004a6fbcb271beb0f1c58b4cdb982e304c5538b3516ce33342968cdb08ce32dc4ef877b1be21ce26f9cac5154d33865af8b610d5a2a9c3bd8ce09be32a443034cd1958a09ca679c5e519e626140de8cd099e733cc0e982731bdf30445984ce98caa33a26f6c491064e32b46f5c319081137a66f188109bcf0a5c18c8409094e182c4cb4de589fa19dc2484de395d61d9a656ccad034d32be65780a89bc3244c6684ccb8182332a667c9a5199d377e3aa89f89bbb1b9c1864ddb90fa13da6ecc5e1041d375e1fe80309bab2bf43ba4dd3874a243a6e8c585036d373e50c868a9b9b0a9c40c4dcb893202ea6e4ca890e01371e198889a9b8b144409d4dc38832012a6e0cabf0e6136fe1b488d69b7b153c0bb4dbb93b219126dcc26f0fb936de23080889b6b03fc4b04db38b8607d26d8cb0d0f0536be1d8891a9b5b289c34e4dab856e20b26d4c58d1971369e0e28cb89b4b289465c4da38d2e32e26d0c2b11971367e4128cb89b3b1d5431b4d9b8eaa097a6ccccb908f21ada6cbccb9013e1ada634cc69197136562ee8cb89b27082c65c4d9187f232e26c7c02d1971363657c8cb89b171dc465c4d89874632e26c3c90b197136162c18cb89b0706d465c4d8185d632e26bfccb910ae32ea6beccb909a232ea6bdccb901f632ea6bcccb912ba32ea6bbccb90b8232ea6baccb903e632ea6b9ccb907b232ea6b8ccb90f0232ea6b7ccb9075a32ea6b6ccb9123232ea6b5ccb90b1e32ea6b4ccb910121ada6b3ccb9090a1ada6b2c7550105358e5258cb89ac31b0c65c4d5f85ce32e26aec7551601356e3aa89a29ab31d543024d578eaa107a6aac7550a460f326a9c7a5197535462118cba9a9f014465d4d4d958e32ea6a5c73b197535261b88cba9a8f32ec01982d697772eec65d4d4599761ddc16b4d43951632ea6a0c703197534fe1998cba9a7b227465d4d3b8a2632ea69cc13d197534de4cf8cba9a6b180465d4d33845632ea698c41b197534be65c8785197534b665c83b3197534ae48e8cba9a5332ec2c98cb89a4f32ec0e38cb89a4b32ec5148cb89a4732ec15c8cb89a4332ec4178cb89a3f32e42568cba9a3b32ec0648cb89a3732ec54c8cb89a3332ec3868cb89a2f32ec19f8cb89a2b32ec5688cb89a2732ec15582d69a2332ec40f82d697232e4465d4d0f99760b1c65c4d0d896a32ea685c0d5197534265528cba9a0f1c7465d4d05869a32ea681c8b5197534063aa820099ff)) (q (ReplayFast.packedGroup 6 0x32b418c8ea50b3a2a8c56e87ff12fa0e845188e5709fa121c63e8ced0f52327431883430e1231bc6358f8b0f9e309c6e38233174a3a8433b849117d63d444088327175a23ec204893f104e3d944494f8d9f1e20445f58f8d09221f3c33b8c271b8e08cc5d28ea09f1f378c7c7867709222f8475c4ea18ae6378c49f8811064e10244138ea09f2331c4635816d1ac6368c29f4ea191262eb47504f8f890e31c46358de311f619dc3cf84911a8e389c6978d5102da358c29f4f8d844a190472b84fd132e31f467687a91b2e30c45b98e0704e6306460b8c1317d6124419389530cee102442a8573104e169451d8893096e19d40ac81d300d239ac71c867102821ab41888f4d0d92336c7c685df005e2b1438f80af0a32308c0ff8d5f10713e3643089fd005d3e2e60c8f330faa011437e85810bb602743a78c371f120d841a58997195a0c647528929008216745518add0ffe25f448480b5044a19041448a311cae13f464e8631068610442e58d9718622dcc7038c7118d6305c609870b11c2147c248816d0cee396c6b185731bc6373c51d881112a6074c7358e3902821ab47a686c915f621840ff8c230e3d3e266188c1917da124479987d5008a1bf42c085db013a1d3c5f7895310223e246f18a310cee13f472b4f89986e30d461988b306962b741b087ff16d6074c4be86ad121202d471c4f8798de31b47c2cdc50bcd384e6e58c7118d605246d188c69bf336d46b38dad1bf224ca662cc11166209cc60a8aa7158a314c6628e130a320efc70588389f07101446787cc9f031b141e14e8d97de2fb47464ccb99960b227bfcdb1050d3df66a2811f1752092a745cddd0ada2f443af4cbf82420ea424e81411882338465f4f61886613727a5cba91a8a2404219886304963c0e781846a9e8b30641718f45026a2fb45f788131e9633ac7b088111bc63a2a7a5cf4b0edd38ee07c8e3a9ef737746948d1f15d13de65b9823c9e3b2af478e4f778ffa35cc5344cb78752335c24e852d0282119c65b89de9eeb200c571862701ba28dc07c864113a6215442685a51a7239d27b9cbc3177a2f8c2d185569ee32b143244df383462f8c13c4cd7966a2ce45b18b6919a62cc466b860704e630cc6f94cd796c62da466b82c89edf29f43e48ba29edb019421e8dde9ed7270429a831b09120a0c45b824b00ce2e145bd8b709ed302447b3c62b0a693d967438bcf0b913d8e46984769ec33c1c6754f5f91662b727aecce512a639240904f5b8ffe25f27accb91049d398673083269eaf1d541174e35816a1ffc71a4f5597da2fbc6594f538a12347c37c4f259b6a3c927a8c32717d620446f182970632102441388929e9f2d8c5b48cd30242200c571862701ba28dc07c89529e9b013c2a9817d198210845534cf18caa138c1dc80d3048a065c184802b0d0e266444a881305c61dbc6788f4b89e61674333871b08713d2608184d912ca26f45958caa9d1b3a347a3cf071bd13d1660c8c7f19ce0b8c1dc813510261dbc279866708721c6c259859d06c2393c6744f438fd210ea7a0c5fb04d1338e27e8bbd17822fb45f78ce319661bc416a80b11a9a078a79fc3111e7b1694729ce530ce1334e1d48a91103a1dec6694bd59b6a2e445ea4f3b9b6a2e441118d41049d3a961938ea519e13ce65f083ef020d3cde6348dbb125937ae6718deb064d3cd611286409e6738740e94cdf94662132670cc41187e30f461b83a9196e33844ef82c91982207466f8aa69e6301ac69088f4996b326c64c8cad852e32b46f18cb49e5f36b409b886111dd392607c8e489e5b38f44a94dff977221846ff4f2b8a3a0f5a794c80509b93c9e5a686d111dd37e66fc893c9e4b236c7054f2380c6249c32c4cbd977636ec5d48d3d09da32f2790c4bb1aea28e278fcb91168a18a278ccdbb1a8a3c6278ec80509b93c6e44886bd025d3c664b38d3b0c453c5e6d8812e9e2b36b45d585fd03313c4e4e9884c9e230a5c3784f0f98d21aa2786c2a3142a1dbc09a84f305c6199c67a84389e1706745384f099b7631a44964e69878e24ea67dc3611ce609140cb830900561a1c4cc8cfb102633d47344f07992e331e2488cc7064d3c1621d8f038fd20d3a780c19b1dad378627d8de10d593bfe1438efd99f22c5a727c9970c16393c2534e75896e39d41df4ed99b6e3b6277dc81302693be64f98ef787d602e2727cc9b1c9d3bd66b089a90dc1393e7278beb10220c9c6f18ef388120a5c18c4ef191262f8c7504eef9aa22c8a775c5731dd53bb627e84871dd719dc47d8cb49dd3370c11f4ee7915229a2772cca50cb13b8e2b98de69caf2f1472b4ee18ffe047276fc22513a6387276ec31b00122fc276dc96d0b393b5e6348ed69db3234c44c4ed79b7624b276acebb094e182c4cb4ce798fe390c6734ed39b962c8a768c59503d53b3e2a5884c9d9b33c42ce4ec18e5e3b02737ce6f05c53b2e6ed88069d93199c43c82609cf739ec4cb4ec792a621542d24ec58162124465686f09d871f646c04ec18cf6389275fcceb0b393af627e881111f6121a75dc573052e0c6420483269d4f138c75386549d3f3a3432a84e307721c6c259859d06c225b474f87ec9c7b16fc71e4e3b83ae38ea738ce71003932c6658869899e70a446794e739ce60b12721ce430da93ae619388930812209a659c57319653ade54a8b09064d) (q (ReplayFast.packedGroup 6 0x33941b080e11cae12f4660860716ea334c7998b5510563e8c03e8f0d13a6371c4498be31bae10cc5d68c971b323bc4083884d0cf6066c0588cdf1b3e363c01f800d162e0efc28e83c71ace000c1c7893b0b52038c359829511ce39da7cfc7cf15ee125455e807c999b33347cf8be31b8e13727c1c8111bc60a5c18c8ea50b3a2a8c56e87ff12fa24241d084951f3e01f45aa8cd790563e8a666ceb3112610cc61e8ce506c2395c2d5806f1982181c5ba8cd31a162eb467a84390cce13cc6668cd719022bdc24a807d19662e7c5d08dc71c4a300c7c18249078234027d3cd99109a066c66f4cb39126371c26e4ee390e239da72bce391e5a3acc5d68bf3069628c472b84fd1dc632cc2ce843315462b743ff897d12120e8424a8f9f00fa2f8c78e4fa58a3a19ca7d1cbe3146a20142364ef197523bc27d0cdcb146a13a45914ef1912624047784f9f86aa1f3a7cecd99043a222c3c48f8a99d736ec033828f0c45384e6b08e129e7b33043038c1919a60c440e94e7799023b2a670cdb71131330e6db850c996f395c51888b315ba1ffc4be8909016a0894320885512a539ae72487d512a608942fd86411cd632dc661885504e605042d28ce1096e39dc0e94df59bea24ea661c9531986215479e888099cf339c1dc871b096616741b08e4f19d53c367ba8f0d04493e6e58b8f99878e20527cbc3f705453e564bf8ba91e313e4e2a3897d0f6e1ffa75ccd5507d622aa7a4c2f11e913c2e41d88bb08823c2a7bac02b1f1f0c2465ac1971d4f0914739ce7301a60ee47538319196a138c7c7865499b733c436289529c7b38f44a94f4d877212ca724c9531c9232fa71cc74f1f230274743c5db19f71604796c6fd1d673acc22c8f2c99e305cc66accd519e23a3467d4f8f9d1a0d8266ace4f19e13ace02287d5082e3aca70ece1d0faa17ec60b82e29673335459c4e1d9c3a2ce660a81d29d673ccc1714cb79c0e0b8a668ccd11d6632da668cc1305c533266648cd59e9213ec66a4cb79c3a332660881d2995733246554ccd999a32dc5978b3300c93d3e7508f4f0c0d3a867508cd116722cc2750cb3519da2a9a735cc1905c53cce60c8f3299db33b473580e713e20f32735ce6b128224140734e6b8002283c1e64ced99da39ac0008681079939ae4a0839d01cd33b6073819107993e366db830f13b53bae5d38db51722287c69986289f1337741684cc19c0e09cc60b8c130e722b144ef8cc1154d32b64cb8cad06323a942ce8c191e661f5402286fd0b02176c04e874f186e327431883431f120d841a58a311cae13f45518add0ffe25f448480b51dd63e340b082250c82254c42a85a5096e05640348f5113f6200c571862701ba24d46dd83bd1b2e3e2c5198d2d1b160efc14681ed17222e9c50f86289f1b3e3460c8f330faa011437e85810bb602743a78c371f120d841a58a311cae13f4775879f079624fc5598997195a0c64752859d15462b743ff897d121202d411289d30c8212541d0811d05121bc463e8ced0f5232743188343082227cc6188f4919aa381c1398c17182621346a28e6b18323ccc11289d3109a395c27e899718fa33b43d48de30cee12441938409104e35146388c6b1126081c5f08bb71d423e3c5ff8e87095605b47c88e5b0162373c2168d3d0ada2a0c03e4e8791261f3c6e388f31d0e1ec41304e6b90220c9c4a9840910aa209c2d284b702b2074c03484fb1cd638e433881410d5a0c447a684f919b62b1428c8f7518323ccc4e9884d1202224a7bacf7d1a5a3dd469d8d3d107202c46af834111261b845db88db087e136c38f4f519e92335460c84fb03a53d966eb8a669d4337440808e271aa205b2775ceeb090d3e366cb8c37193a18c41a183bd132e306479987d5008a1bf42c085db013a1d3c7c48361069628c472b84fd195a1bc418c8ea50b3a2a8c56e87ff12fa242405a822513a624a40208f8d1d4237443208487079230c47a48cd51c0e09cc60b8c131eca306405a82250c82381c1398c17182615cc6f18a3b1022254c42a85a5096e05640e980691cd638e433886ad0622336c56285191ea13d9633b849117d620444a988fb10aa095c55985a5096e05640e9806909f639ac71c867110060504356831115c63d3466d8627158a037428c89351eca36ec7c58a331b1a1bfc6c7883903da02c4082859f01263d4a7b2c9531a8e21341798f650e3e2ea4320885510062b8c31380dd126a019c7ba8d3b1a6220e40f682951e493d961798bb512fe10fa7a8c6c91ea23e2c6c68d8f107202c4082809307f53d463648c191e6602d411289d3109a0bcc6e3802e9f1736ec3544ea19d42175c5788f8a9d43124433b8de31022282c1cb8f8b909a02c46c786a89f1b3e3460c8f330faa011437e85810bb602743a78c371f120d841a58997195a0c647528929008216745518add0ffe25f448480b5044a274c5188e570de232743188343077a365c7c58c191e6608944e98e5709fa365c6f186770922175c578884d0162363c3544f8b9022282c1cb80b1109a363c3544f8d98323ccc3ea80450dfa16042ed809d0e9e30dc7c483610696265c65683191d4a24a4020859d15462b743ff897d121202d41d082891462395c27e8c7d19da1ea464e86310686104438485cb18de31ac7c68c191e661f5402286fd0b02176c04e874f186e3e241b0834b132e) (ReplayFast.packedGroup 6 0xa82871c3c7017d401606b8a1b2009438606b81671745437e06b842911c93de606b83451ef1437606b82fb1a01436e06b8aa8a1b3035c39150d781ae229286ac0d70361434e06b824697e329b44a58bf0a1a329b44668fcea19f29b44e58ba29c4f29b42a08e26a19b29b413b50cb94da2b02864ca6d02b9431e5368720a18b29b41a950c38b6e09b46c050c18b6e221c6334c438b6e166c62150bf8b6e07246aa50bd8b6e285a85dc5b71599378e1f580231bc532761f58631193942e61f583731ff542de1f58837188542d61f58570a1670fac0fe50b187d606e2857c3eb01d942b61f584929c2b1bdc1918e14a1571bdc31c8fcea1531bdc1da8f9e96e31bdc1418b70a14f1bdc1ba88e4a14b1bdc46a50a38dee0eaa850c6f71365427e37b8450a13b1bdc41e509b8dee154284cc6f70ba5425e31a83d317e1425631a80151a55424e31a866116e12cde31a86f3166d424631a825d1c4d423e31a89ad1ef1423631a896f1a01422e31a8b0aa11318d442250878c6a0b3a842c6350e79420e31a8150a10318d4523507f90720aa419b507d9072127428c507b90722a446674f49954e1c7c210817c9ee32a9c38f8f711e9141e644589c9193941de4458011190941d64458a4d1b0141ce44585ed18cd41c644582c3188541be44587111aa941b644588d8a0d7222c2605069853a3852833c48b1c2941965948e14a0c72324713506182d6389a82fc79f1c4d41762da8bf0a0b716ac7e7505986ae34aa82bc25b1745415629d8ba2a0a700647cf505187c23e7a827c14d1ef141362928f78a09722b47bc50498c2a3de2823c62d1ef141164f68b70a08706345b850418aba2dc281fc05511c940f622388e4a07721ac680503980de340281bc5d11bc540d62758de2a067059464e503186b63272817c53d193940b64ab8c84a05711746c05029931a319a813c4271ff540965648ffaa047014c7fd50218396310a80fc6a7188540765178c42a0371a846aa5019921202d280bc1210751372e24e814099e72b8c6794cab8aa632aa77fc9df1957119c6554ce59b6a3392773cdb11dcd3e866a68fa09e0336c46bf8d751dfe3c0278dcdb11e353c9e6d68f269c3f36b470f4ef59b623bd2777cdcb1ddd37366e68888a02b37342f750139b960012808cdb11501403e6e782baa01b375c277500b9b5a24ca804cba51369401e6e381d8a00b34b405e50039bae0c1a800cdcf0ab53ffe6e7865a9ffb373c0c44db79b6e04e27fdcb7511c53fe66d688ee9fef36dc4ce4ff59b6e17fa7f9cdb111213fc66ee856c9fdf372c29f4fed9b2e07fa7f5cddd107d3fa66e588c69fcf372c0b44fe59b960d727f1cdd50eb13f866d884769fbf37344ba4fdd9b9a0fb27edcdcd0ba93f666e681169faf37341024fd59b8210c27e9cdb10dc13f466ee8ae89f9f2f243e64fcd98ae03127e5cdb702f13f266ee86b29f8f37740714fc59baa2bea7e1cdb1025d3f066d883249f7f37541064fbd9baa177a7ddcdcb03c53ee66ee838a9f6f370404d4fb59b8211d27d9cdc114c93ec66e082849f5f34bc48b4dc59b8a12927d6cdd50ee53eae6ea802e9f5336b41454cdf9b821fe2778cbc7125d3c366d689f69f3f2dd44904cb39b5a158a669cdad0cd13e9e6d681989c2b2fd44474edf9b8e24da71fcdc50d2933a66e28a229e5337141574de79b8a208a752cd690101378e5fa8aee99d735146754cdd98e637444ee4f8b98d23e2a7becdbb1ef93c7e6da8f1e9ef32eec7bc4ce39b96338a7accdb51eb13b5e6c68ed69e1f36ec7874ec186fe3b02606cdb7181938be5d88e2e9c1736d47054cf79b7633da72dcdcb1cb53c866ee8f209eef36c47bb4d6598523592680cd111a01389e6a38e269e6337747984f539b623d4a7aacdcb128634a42d74e2197723882701cc691c053cee5d3858b1e7532de6c68f0099db33b421e4cd99b8215bc55e809a9e7f372c5de8bc1078234342d74f8398d236347c54caf995e3e0c2ce8f3f04c1395e6e28a87139e084c34a4ce5972234fc5724cdb9832074c66d83c3107622ec220819d14e230f467a84390cce13cc6728f2d1b82395c657859d04a23cfc551826115ba3e0c3ff87cf12fa0e82672c36112a62ef45e18bef19ca336418881410ce201a40ac84b70b4a32dc42a84fd0c823d5411284bd016a2bdc3e78be3100a060413c8b3b19ba09441aa8c97187a265c4088de3052e0c64752859d1e7e09847968bad127e21044e78a870f620abc5e1836115462b743ff897d07421f3c5f18f1c995f24fc6578abd192e379c6f188110866371c7124caf957a325c6f38de3102230f467a84390cce13cc38a8355175a32bc05a8af70f9e2f8c7944caf9e5a265c7528caf192e2fcc6f38de3102219ec0588d9f06aa240463e8ce912a638fc6cc8c3d19ea10e460c81d3044a3b7c70a86411f4e21543c485a5111612dc280815900d219c41888cd319662e945f1898f0f9e258c66683a09967325c6f38de310222eb438a8abd18fa33a471f8cb2999b05b44fa897c9f071ec45d6893f17c63c7279fccfb187a33d421c86671832074c08e88790ffe242456e80b5154608944a983610c82215479f8ce499a73cb47598893192e30f467283611982181c5ba8cd3132e038472b84bd1f06224c0708bad0866333475980e1112630f467a84390cce13cc7cf8893187a)))) (q (q (ReplayFast.packedGroup 6 0x2b5c78e5213a3d62c0c5b68b6b16ca484c90891eca42744dc5b58b6523c1484683e9131186244b2907cda900f217147f3520d97862ef48ea9126a4172ef45df8fbf0f463ef28f0d07b199e30c4742520996da2dac8ef920916ca30c46658c3916da44d48ef91e0a41347b46f05207844a3ad432092059caa4742901cd5f1fa548067448ef323e347c46f651ff96ca332c8f58b6d16d644b470b8cc123da39b474291fd8c8239528fdd1eb16d644b483d907d1d0a33048fcce531cda479a8fbcc2918563dfa8facbef17da47ce7888ec523e3325c6f451ef89da21cc7308e88a3db30548f04c0f99aa3b1c7298b6b16ca37c48ef8e471c223c4c7a291cfa39e3a127b8cf71181e1c7c39c817c981f303c59851eb9f0222047858e5323d33d148f3c6411d8d47965b68b651e8a37bc3208f491d8e3d0472988811605478e6af8c271c161e7432691aea3c3386c6f751df9be22dac5b2901723bb473489751db9b1645628eccc31225a41f46af8f7f1fa6475e5429192a3ab06045d089e4a3a7362c14a828d22b237dc79b51d196d62d9479e51cfa26e47366188e16a3972dbc5b68ced0f7609246ef51c997de2fb42b98e92a38f471c5b68b6b16ca44dc7428c3b187230c45988e171c35471e5b68b651be2332c8e2cc351866386c59851c391022dac8968dcb16da3dc47a48df11bde3a12655c0650a5a26f4553871f0552228c3d08caa9d5f36d46b38eae9bbf01946ef4f198c9636b45da8f191e0a23ba77fc0650a5a26f455384211dfd4706032852d137a1c7c0278caa9ec736c46c38f62a37f35146dd83ff0c453c765f18f1c9c1f2d347074e7997e6055c53f8e78a01314741a390089f5f0f1c5838faea37b3454536860f0e853fb65b985b705ee3fb28ddc3eb09523f32778cd150dee015c3a14d139a2618d43c58ef0a373345431a842b0e8546de5f9888b0a0239e28dac88b0efa3eba8d9c88b0a4e40228d8c88b10523f328d7cb73111625ac7f651ad9a26077477851ab9a2a08dc3a151a997e604a473c51a797e60c7c73c51a597e602ac73c51a397e61bd473c51a1842a3eba8cfc8b12011467638c9008a3372dcc4338feca3332dcc0868feca32f2dcc2708fec9ee720145a98f729c5b2e445d78e2ca32b30ac6d7832aa32730ac6d78132a323376c0d2518f972236d4221518d972236d43e1518b972236d45724e09976e36ec70451899b7a03ca8c3cdbd0b7546166de89549d232f0c7484ee997863ba28c1cbbd1ba216428c0cbbd1ba20eba8bfcdd3177e15328becdd3177e275a8bdcdd118e6191a5accdaf16b225328bccd451b761ef28bbcd451b76019a8bacd451b7610fa8b9cb911b6a2b928b8cb911b6a18a28b7cd451b76092a8b6cd451b76188a8b5cddb13fd45a66158daf0a1537266e48c770b65459e6368dbf0cfd45966dd8c690b41458e6dd8c69146545866dd8c69039d457e6ec83e2a2bb374c63a868ca2b736ac60e8566a2b3359c6da893ca2af36d46b382d2a2ab36d46b385a8a2a737446398270a2a33744639817a98f331cc6e887e09b8731bc6e18c7910692d766e48b5d156135765ab851d0bc635726b2cd0f078e099c6b2514f80ca14b44de87391dfd4536687888b0fa635928a5cb571116100c6ae51499a1e18fc6b2514796ae260c6ae4d9d9b7a31ac6ce4d9b9b7a31ac6cd5145974a1fa40c787f6a2872e944f787f69d4b2f1c0ab89d11d4945065e3851d0c7a3a9289fcbc7078e0994752513d978e222c3e88ea4a2772f1c22b8ea4a2732f1c0b88ea499e3254c0f68cf10d8a1e4a71dc9531c7607b27c0c95319e23e0272cc3bf1cb211042b44cf3877e33cc06e86269d0b074c74286ac9bc337840e94f0b9e16074a89bc1d306220ea289ac1d309f61622899c1ed12b624d2898c2c910721a4428c4ccf859220e440e8cce9e830b2434881409de73bcc1934f4d882a010443489289c8710541b08e431e993bee20a80411c861e1a722ce450829392e72584149f230d842a38f911546017a738c361008239c42594e9b86c2138c7a64cb999720d8271cce3906960d82753c16d04c23a9c74d4cfb82da098467d89f502393a1e743828902d93a0e0b68ea71d0532d665a86e304c13b861308ee119f53e3e17187cf1f1e0fdc77d4f7585c601f47ba8a15026938f6171884d1e8238f2736c2e31cda04d2897c6ad02421dea896c0350d593c4678880b09ce739cc30e8546a2571edc2a34f978f9e01f47c78f96a2531f3c03e8eb315ee1252893c7cf15ee02d2796cf2d07421f3a74ec07d1d3a3aca658c997112632c43054e7d9cfa265a892c04109c61e1a767c04112da24a266accd51d9d2e8e3f486331745448e3f48acb11c934063f484e51a0144863f488aea23f1fa422a511d8fd211aa88dc7e915b144663f488bc9a5718ac1ee8d2aa22f18ac3a088e4a22b18ac0888d00a22718ac12951118c562b3a887c62b0e954436315807ea21718ac14f4c8582ae16f46424ec382ae3b0a633c15709fe319a884c1571649441e0ab8688a20b14740f78c84a20714740938c669aab14744188d54a203147408550ff8a3a199287ec51d163d43ee28e8922a1f314741f950f78a3a00f287ac51d06ed43ce28e87c0a1e3147424d50ef8a3a12826c0c3c7010a3602876c3c701963552875c3c7071d43a61e3891ea1cf0f1c42350e5878e) (q (ReplayFast.packedGroup 6 0x385c974917522f22e6468f9046a5d72acc64d8c9925ca4baa97dcc9b19323bcc9798deca40b33046f88c1925ed4be697c8c3d240a32e297cccc11be230647638e5325ef3a145af925ca5eb3b1478892f397d637a2978cb03226241f4977cb5f225933965d38ce4a5db2d5454b9046a5d74ba45d49174a5d34b945598ba9023e45dc6f48d211a3e3794973c0c7208e2e8482f4b9b975225fc8ba4b8fa5ca28ec5598fab0d922e3c6f4917522f237945cd8d2120bd4b962eb839725c737a46f252e190e638245c78faaa5bf31b463585171fa94b766368c6b0e6e25ec7ea52db8f62137296cc13719a54b5e7638641044a40647ad8cb9177e2ef47d54e999d32455a96ad2af1c96472496252d38ae6175c1cb8e92a5a339ec75d8ab30f8a3a345da8cc11be230649688e851ca63b1c320822520323d6c65c92cd22ea282466952d18f8a2ed409b8cd2a59f46dc2d38fc6a59b3b3473d85d7072e3d1c77952c5986e3aec73d8ec71d9a38d63208cb91c6a08928fdd2af1c96330460c8b6b23d6303c8fd91c9225a34ec3e28ab31b964b245da916d1412334a710ce2125894b2e7299136a58b30646188cc11be23a147638e529c432ed49578e4b198230647638e53226e41f469d92b70f8a1d443dc8ebb218e33ac8bb8edd040e3a2295fcc3719ea10e47338c311982306473d8f811d763c2c3e28b03257e08947108e7b1d762acc5b992c51ca62ce469d8cb1176e4b2c8bb4e21a0fa41fc89b912d2592394c59c8bb513863a046588b6916ce305c7108eff044e334a965d2791de54b2660b8e07258f3d245978b33166a4702962c7c51832305c70391371e7a372c5b392b71e914b0e68292aaa57f3ccc32092bf1e254b0689b8ec71ca54afe5b98cc1183239ec7638ebb1ca62acc89b8f3d1f2a41f26facd8f13123e246fa9288a56b4ad472d523398fa48ca95dcc19198241f47038f811e162c0c83f8c17186244b45b38f491cf63aec3e292bb173204dc66952bd85da1ec46e252bb9cf63aec3e291baa57333d421c8f331d0e3334910d22119714ad66d192b4a56f2eac09b8cd2a3772eac09b8f0ca56b104409691091d6214146cb8c171b1e4ad418a8989195a469c62f91baa56b363c7c44f4d8caa4abc63e8f4ca5672ecc24785c8a56333047a88c191ca639d489b8bb3091e339483e52af9e663d7c71c8f5b24414ab66388c6b1b4e3fba955c5a3207146ee8618d1523754aa68d78b1b2015392e63e8e4aa54f2f1472252a5a0224a8e88588b6a5430a548aa529f992601e48a0529da412391c6788e291ca619047a291c69fb331c46368fd8a53730ec61c906ea53347ac5818b6d16d62d948e2912d187630e46188b312262386a94bcd071fe54a567838654a5273a3432a52918e16175c82f528f9b264552946c7c5175641544468fa6a5172c147e552898aca4592943cc35186635528e2d07d238a333a942ca0122a948565d69214a5072d945b58e8519954a066968d8d1b0e2ce46788ba9239b0ffc8b74b3999aa3b1a7e6cd15078e0ad47e64cc99ea2332459c906ea4ff405c93f91ed1be241f48978a55239949fe89a8de120f630c452a8ccaa4fb1c6c5e28e431c8a393c32a527b879624fc922872f17c23cc4783833b1bd149e648082071e8d49de74e8f5b0e3632e421c8e6b1cce3a0271bce8519953ace759800f0b4638da67fccff1d6549be6688eb51e9e38f4937924b1c3a386c5985275870e3382939cef719c1478689b91e0a3bf34e48b852319aa248c2938cccd1d39499e69d8fc2a4df3874937834f1e86499c6e38e0ea4cf2acc0aa834f1e86499a937d26f1be2384472391dd22ee347468f92711c8e47748ef90171862385c5a68d450256047c5048ff90f722b7c867908f1802425a938c97f225d49be8ba91dd1c22391a936c5fd1dfd49ae7fc880b24d334e48b852679c22391c6f890171c2e30c4897913523be38e48ee92251d7604dc7fc8b6719fa42647a78b9516963bfc4bf840504062b5c7445265837e45c2931cb671ff240445a581cd1dfd49866298a8f0f3a497e8ac9155066a356292ed1371c2d496e1a08ae1024a48f477b89f303b63d8c6bf8f889d87365c7888de505de367c7618d81234e31948cd51dda02e37c426d846923b949667fc8a0922e9495e26d846924a549567339019224e49549208ccca4ab399c80c9127001e3332929d12d1c2d493e89b924ea4a3378489a8b5f1995493e667924920f549366e58b03225a2d7c7a0524b965e2ccc8a7524996be3a1271ccf5f1c723d6c923d0191cd5491656b872f10c5389e34d8e26a4873844679524196a6343481c4ce78e36339c7468ebea47f3d6c7708f2d04263a72631cc471946318c62b8c511b1e3e2c3c4906d20ea368c3f391511b1e328c63f885d1f164024006523d98ae314c0928cc2a4770fbc82f4eed8ae63bb291cd223244e48d47468cb8a46f30c46f8922b1c2241f47238105225d48d663f9233978a3bea918d0131dde12e45ae522da41247249168e74a45f39ec7088ebb19e648b60b08eeaa457405c914ce111c8d47b675091ed165e2ccc8a7522798fe19547a6cbc51e99489663f8e4aa4473d7c71c8f5b1eba488680c92069c9739f4725521f802633e43c890ad243b357c618921b9efe475c901521998fe4864725cbc51c95486673e91c9a3923ada90bd127242b) (ReplayFast.packedGroup 6 0x4e347668e7b24664dfc9ca8ebb0f8a32c49dc8be3184e3b3473d8e4f19ea10e47638641044a40649cd8c311d762acc77993191606372c83f912d1abe46bc7f687890a0a3e0c59c8bb7266645dc8ba8e611a4213e47098de9273e33329dcd2c9169e2ee40d18fa8a71b4e54766923326fe4e347668e7b1d7624fc3e293b9169e2eac65881a317c64e7478653b99d9a39ec7638641044a30c475d8ab326322c0c9648dcb20fe44b45cd939116714ec67a092c9169e3b3473d8ebb0f8a32c45dc81a31f514ede9db8ecd1c9e33d421c8e671d8e190411291271cf63aec3e293b11d9a393c67a84391cce3b1c3208225224e30c480c93191b9644b49d78cb0a7634ec496453b79e824b247668e4f19ea10e47338ec70c8208948938e7b1d761f149d84c439d9a393c60b8c131da2310c0cd9162a76b0d0473053b3957a13729d8d0191b8e23cc764889719a54ebe4e193ad9e8e3a029d5ced11fda4ea66b98f8a9e8f2eb47668e7b1d7624fc4208e4f19ea10e47798dc711e63b2405b87b10c762af46e284dd1c4a301c5fc8f46a56b3b347278cf50872399c7638641044a449c42e8c271cf631bc6358d5f232e466c65890ef1c022eb41198dc7174a32546f693a5040e3e0c59c52559a863f0a95fd16d14123fe299ecec70c82089499e8db120323b347278cf50872399c6e389c3257e3a0299ececd19622f8c98c8c312592372c8968ec70c82089480c8e4f19ea10e47338e7b1d762acc7ca8b39267a356c740531f976e4c7a95fd33d257d356e7668e7b1d762acc7ca8b39175a2da45b38db11d8e19041129019127e1c947278cf508724c645818c6d182e31ac6e38ae7135e3b243d8810709ba375c1cd8e611b1e3e2c0068b171d5643c473f8e691faa3f1c7908d5b1b46376c92a9155254232ac6d98cf1039a21fc65d533da63230c49648dcb225a3b347278cf5087239ec75d933d1b9e21b41f4846f199a39846b1810125694e9e33d876b1e8d4e967668e7b1d7624fc0838bcf0b914e8e5f18ecd1cf63aec49f8107179e17229d0d31d1fa54e7e78384ab20bd4e762bc8106a7373aec6e882ef020237b46668be926014e664e7903ca72f3aec5d08b57235e374417781011bda4c0466653959d9a48cc9bf8e7b1d761f149c69395169e32c45dc81a31f514e567668ec70c82089473d8ef326322c0c964907f1abe32c493c8b392722309c42e91af0f123e0a9c9c34124054e3e8b68d1d20a94e467c18b1719f2363498c8c312592372c8968b6916ce40647ad8ecd1c9e33d421c8e671b8e4e446e788a906f208e4740912b271e33329c8cdc71d9a32c45d68be32032393c67a84391cce39ec75d893f1f02480c9c88ecd19622eb47278cf50872399c73d8ebb127e485a9c8ce8115ce2b0c7648e590f6200fc26e538f946a39ec75d80e51c9e33d421c93191606305c92a8fb10a9232aa9c6cc19226e372c9648b4f198230646188df11d0a39ec75d87c527054dfe60c8e53226e372c9648ecd198237c492e8c3126fe3a129c5d16305de159465653899b163e2a9c3cf8b22c6362c71593859dd639d29c1cbab270304dc7fc537f9b8e2eac73d8ebb0f8a4b629bec8a91d314dee7638641044a40647ad8cb91932326c97153799b8e1d747e288591d914dde7638641044a40647ad8cb91932326c9b45375818e2f8482f53719a064bb49b88ebb10e63a229b9c57b07de3d1a98fcd3b263d4dc66818a9716aa412c863935ca48f48847649246a6df2d949b2cec70c82089480c8f5b197232649b2536d8d363c1a9b5c56f1f8a2e347a953698af60fbc971533596d22d9c9a28f531a0a4cd29b3cb6916ce095c99c933b049148069578e4b072e21cc2eb9200a6cb326c9725363a5f64cba9b0d13720f9488638d84391e663b847649220a6bf367c730535d975234ec8bb535b85da1ec47e28f390af63d1a9acc7c517562d347fc8e7b1de62acc5d58a0922ea4d5e93c8cb0a6ab342c4159046a6a717f479351099b4604b48848fc6a68f30dc9a35351977e2ef47df4b898f8a095c5c4534f9e0a2e6a9a6ccc11832474492e8c3719714be67998cc119aa3c4c607822520323d6c65c8c3725f14d2e98d932d1d8d4d2698c8b031832372c7a09137186e30c4729912d268f2dac99753459a7e3f0a9a1cd0325d94d068b28df725414cfe5d68f38a66f4cdc7e1533d96d22d9c12b93191606305c99c8cab267734145a992aaa67307347a952b7a56e3cf299bcd431cc12e266698b891ea54cd60e68248a613031c78393091bd14cce69e8ceb22ee37a40128f06a66330f4997ccb91d8e4cb67ad932b8c824ca680c8224a59730646e58ec725954c9e7408224a56b30dc67a843918e231ac7ad8ccd256a44aa992c901040e4b8a991d0c716ca340c69d908f22ee33ac5fd8bf0a6432b0c74c531fa4f245da98ecd7f1f8d4c6e7468e4f19714c6660c8f811e154c5e80c931599723d6a989c57b07de25dc8f94e9998da31ac74c8fd499671ec40834cd399a62e646595311a55e392c75d91c91cf63b1c7668641044a40647ad8cb9261f326464d8eeca61b2d347d4530b97c61372984cba9260f047c8ba53058d364bfa981c4ab2603354482f52ff9a062d548234d7d97d2417a6bdcc7118d600343c491031bf635ec6be8fe8a5fb34fc0b08ba717a94ba66828248971f2acc9728b8f225a))) (q (ReplayFast.packedGroup 6 0x41f48948ccd1b1a0dac77a52cd9982296c2e793cf20f94f6e60c8ecd0c823b1c7299137224239ec75d8ab31de63d447238f3319823c4c9ed8ba9259a4f049ae93cb07fe34b468f8d3924ba48147148e7520fa4c24375829511b6411c5ab8df8a7bf3b3473d8ebb0f8a330460c92cb1d8e4cf4729925ca7bb2dcc9ea8ecd1c9e33d421c8e671cf63aec3e28c19224e08943208ec71ca644dc6e592b725914b4661891211d9a39ec75d8ab31c9e4c649668b9b225a372c96892c8a7b72dcc8908ecd1cf63aec5598f330c823c4c76392cd17364f667298f3ca7af367c8db53d59d9a44849e48cb0a7a742e41de53d19eb630647638e53226e10e47a88e471982373c9df8ccd140a044c895907d1abe480c46d8fe11cea010c7758e28a79f384c66653cd9ac629449df8fed0a094f2e8908ecd1cf63aec5598ba9259a45da9e4cecd1cf63aec49f8ef30cea4dcc5d68be315ae041a9e3ce0123354f1644b8f0ca7870bb47df53c1a2423b3473d8ebb15664b348ba53b5a25a372a9dfcc7118d6358c6d18fe8995f0bb46e2535f9a92417a9bfcbe30d364e6e6a4939aa73f3b3473d8ef3274e4e7a890d23322420d549bf536d96aa2eb4559927922ee45d468f811f208e4db46f4537f9d9a4dfc73d8ebb0f8a4d7c80c82250c824b2c6e3933ca0bb369c73c535f9d9a32c45d6912126fe2dcc9198e4f19ea10e47338e7b1d7624fc3e28ef31832371c4e188f306724cf47648dcb25961ec489b86411ca608947408abd09ba38945d28be124f23c1c6f68b391bd2310c33d935f23494956660907d1a064952999cba926654486890937f16e63b347278cf50872399c82e9127044a19047638e53240a48cc6588bad1e5a3b347278cf50872399c73d8ebb127e371c12880e11d9244a43d88abd09ba2f8466d8deca0bb44847668cb120ba2eb45f18ecd1cf63aec9bf935516e648cc7278cf50872330460c8dc704a203849db82250c823b1c7299137240a32bc5d68ebb127e333476487ab0f624efa657ce9d195e4e946f693050ed64ed282ececd1cf63aec779937f196241745d68be322422dcc9198e4f1e66330460c8dc704a203849db82250c823c4c7638c431ca614140268531226e48149e08bad17c63b3473d8ebb26fe4d54919893f1c9e33d421c8cc118e231ac6668ec91cb61ec46e88963020e4bfc6f6876b277a41f29e0ce9d195e4e946f690310ed64c1428a8e6120fa3f8c7098c78a76b4ed483e53bf9cc213741cd8106a77b384c730505d975a2acc9dd92791e0e45d408f8de8972708948fe91369e6b3cd47635385a70a38a2890d37f1d9a393c67a84391cce39ec75d87c51b8e4cf49658641044a449c9bf8b731b8e44847668e7b1d761f1499e92cb19aa4c645af8dcb225a066c8b1800d1aba310c2828641044a40646348bbb2466393c67a84391cce31c46358c7d16aa4d546668cb1272a2f8c5d68e81085a396c6e88963208e46746928d7b172641529aacb5526a94cf69648bab261944869bf8ecd1c9e33d421c8e671cf63aec3e28ba9261a4b2c3208225224e3b3473d8ebb15663bcc5d4937f27763c1c6f4811f26ae45d29ddcb5517522eec559869b17d2411c6928d1f20aa04ac8b6530da61a4b229bfd23326fe4eec9bf923322424dfc919933d1d2a3b347638641044a393c67a84391cce4e540708e80a2433b347278cf50872399c8908ec70c8208941aa9126a2430d547668cb1186230646608df11ca63a147968b69175a3b347278cf50872399c73d8ebb127e21047468dc704a2038476491290f6202dc31d8abd1b8a3ca426e8e25180e3ba45f0912120b94eee1aa8ecd1982306492e8e531d8e19041128e4f19ea10e4733939501c23a029ced3ab05594e7e5f18ecd1cf63aec49f8bad24894ee640293a49d4729bc22f9064a7371dac82f4eef946a3bba98fca351f654cf674a8ecd19624dfc99e9233175a3b3473d8ebb15663bcc6608c191ca644dc83e931f17c630c46f88e85184624fc12b8e4f19ea10e47a88e471e66371c12880e1276e08943208f132736373c3749367266a3a7473a8ec91b161ec47c584dd001a1e246eb8eab235e4a846878e291a6a3c6a9cdcdc7175a330460c8e53226e41f45f18c311be23a147668e7b1d7624fc12b8e4f19ea10e47a88e472736371c6608c191ca644dc83e8be3186237c47428ecd1cf63aec0b08e4f19ea4ac49b38d8b10da0fa42378f8b1cc21e2458b8e8f1cd23a8c1778101080232b474393b922553a8e6fd8bad1cf63aec49f8e4f19ea10e46388c6b235e396c6bf8cfb1f8e1ec4751539b9d3a3d6c76487b109ba041c6eb839b1cc2363c7c58b171cd23f1c7908da31b3e33346568d07024a2624714912b1a6a167c47e8fc0a77326247ec533d9d9a32c45f1933d24654e567668cb1175a393c67a84391cce39ec75d893f242d4cf66af8c31183233046f88e531d0a308c7668e7b1d762acc7798f331ea2371c99e8bad19614cf61aa80e1276e08949d88f131b1a3e0c3c48b17235e33e4374920311b639d401f938d927e058426e829b23194ec693c8b9aa76f3b347278cf50872399c73d8ebb127e485c740537fa4664c64581937f276e48cc98c8b0327624e34766937f1cf63aec3e2933d169e32c45dc81a31f514e367a092c9169e3b3473d8ebb0f8a32c45dc81a31f514ec698c8b032762) (q (ReplayFast.packedGroup 6 0x2edc9578e4b1d6e30c461b93e5127e2acc9ea8b7326924e3c9648bb7186e4f9c9ea8b7326924e3c9648c31198237c460c8deb1de64d8c9ad8e531e9a4ec474253e79cf633ec7a653e59d7647249628e7b1ca63d349f28f4d176e30dc9ea8ead069e447467d53e5a6120d3c88e8cfaa01f4aec8e492c51ca63a145cd834f223a2b5c08352bb976e2acc49f9175035a041a67dc25101c248849f18e8f8f623c72756cbb718622dcc9ea8cc11be23d447238c19269a3a147ad934712fe2e6c80c916d040e046448082251a5a34c469c91f30c8238a473a8341052a236c705d2031d5a382a9c7cbb717c630c49578e4b198237c460c8b4f03464e3c8e492c51ca63a148dd87b9218e2e6c103890117e14e3e6a287c515663c34504888d271d4de69578e4b26f23a22710d3471d094f366138c3727aa373c2e793cd257147ee8fd8cb9265a38829f1c71b0872399c7998e81240e49da984ccc11be2306489b8e851f2a41f29bccdc7186230646608df11bd64f549b18e531d0a3aec55992f926f24b345cd5379a6f232c49ad8f4ca59b3bcc1cb85d723e14d6e61b93d51bd632e47ad9019044a19046188c19198237c49b18e531d0a44dc75d8ab31ea2391c7ca8ba912fe41f48b68d2d1a7a34c469c8e611c5239d41a0829511b6480c7568f249cbf2ebc69c8ceaa6f330c460c8cc11be237ac9ea93631ca63a1475d87c516e64d249648bb525b14f2e6a4937497270a3479b527b9d9a39ec75d893f1de649ec5f08f071d8237a293dcbad1d9a39ec75d893f24894f766e78c270dae173c9ee8e60a78340647668e4f19ea10e47338e7b1d7624fc3ae85371d923a043d88abd1c494ca63208ec926514ab636792aca6bf3d0496453dda79a33329eacdc727a9448668190469e6b3cd472953d5a7aa44847668e7b1d763bcc6589373175a4f749af93c124f64d7c9e08c431d9a32c45d691211cf63bcc9b98ebb1476363c5c98dcf1f5a37449ed8f0717c24e925c9cbad1d9a39ec779937325a23c1c5f093a4a4f7398493d8c430a0a2eb47668e7b1d7624fc7278cf5087231c46358dcf0dae25cc5c9875d0a6e3a746668ec91cb61ec43678f391bd92e4e7338cc11832449c5c993caa7b72eb47668e7b1d7624fc7798e4f1bd240c42198d9f020e2e948d253c1a6be4f549ee8ecd19624f048908e7b1de64dcc7278cf50872399c6608c1927b62ce41128e532032449c89b925d240a309437593791cbe3064729913720322eb47668e4f19ea10e4733935b1d9a39ec77993731c9e33d421c93a50b9e4b345d28be1199a3ac46f68da326114d6e29b8e809cbf398404986d71cbe41f4740899306d64f429bcd1211d9a39ec75d8a3b1c9e33d421c8ef31f5a031c78393791bd14f46795900aa6131b3c8d3535fa7aa4f747668cb1175a448473d8ef326e63aec7278cf508724d7c98493d126124f547668cb127ba4d7c6118bad224239ec77993731d7628ec6378c6b1b1e3e2c0068ed121de4d6c5d68ecd1cf63bcc9b98dcf25a23c1c5f093a4a6b73eb46e88233174a4e929e8ce6124f6373c36b89731fb2333429b8e9ca6134f547668cb127ba4d7c5d691211cf63bcc9b98e4f19ea10e47338ebb1982306489382250c823b1c729913726122dcc7668e4f19ea10e473393d5224e08943208ec71ca63cf47968cb127ba4d7c5d691211cf63bcc9b98ebb127e28ec0b08d8f1f1600343c48b171f4a37ec67c93d11f8a4d6c6e986c91d9237a405193dea613398493d93cb81264f2c83e83831c023e0a9efc9271f0d4d7e5b993c122423b347278cf50872399c73d93db167208947299019224e3cf49af93df1cc21b5c29b8e80a6bf2eb476691211cf63bcc75d893f1476393c67a843926b61d7476453dfa032308c7338dcf279a33342e785371d014f769ea8ecd19624f045d691211cf63bcc9b98e4f19ea10e47338ebb27ba4f7c3208225224e3354621850526be4f549ee93df1d9a32c49e08cd5188606847278cf50872399c3208225224e40648908e7b1de64dcc75d8a3b182e304c6c78f8b0f1241c4984903125a2367c64a8dcf234a37447d6535f9cc249ec72fd0191d7631c46e786d712e6333472f8dd10d9e37b45f0935ea6132eb473d8ebb127e393c67a84391e0e3ce46ec87b11d922a343378f86a5a3001c7668e7b1d7624fc7798e4f1bd240c42198d9f1c4a375c7e353c1975a44847668e7b1d7624fc77993c1023e06b46f48f391e0d4f767668cb1175a448473d8ef326e63aec9ee92d126124f8c9ea8ecd19624f7461392d126122eb48908e7b1de64dcc6ea8ebb127e28ec7278cf5087231bc6358d8f1f1600343c48b171da243bc74790e91cd233ec5b98ecd1cf63aec3e28c192576406411286411d8e394c89b8dcb256e4b2267dcfad1f8a37446e98233235e2e9464a8d7f1ac6357c08385c9195a37b46ec87b11bae1594453903519f63f1c4c4856b201d4f8e730927b16e644847668e7b1d761f147278cf5087230646e789731fb2333480c82250c823b1c72991371e7a372c96c92c8a7c333e49014fd9984e31c46358a512756141472d52bb984e373c9e691211d9a39ec75d8a3b1c9e33d421c8f5b199a03a4502811325763eac8958d5f1ba646bc7ec8465131232b2984cb731d9a39ec75d87c518322ce472991371b964adc96453cb9e5a399c04986d712e6) (ReplayFast.packedGroup 6 0x4f549bc940d187a38d49f78b6525f22ea46a292c927b22d343a887b915be4fe4863917726ca45d2a08cd5121214c0675d93011bd94d9668e811f02563dbc6008edca81f503c6e39364a6af4f546e885c5211e342c95c540fa7aa4fb498a940f27aa4be4779935727aa4fb41aa9314a6af4d5c7a6540f9cf60d547a65365a7aa4de4a068c3d1c6a4fbc9578e4b1d6e4be49ec87c51d763a4c744540da7aa4de49028e5326963d349ea92f927de4abc7258eb726f2481472993110f8a4c645af912d1b9650346e393d8a81b4f549f6835526294fbe9578e4b1d6e4f549bc93191606330460c925d1e82394c9a593bb27de3d34a0692af1c963adc660937918324974729931115664fb49ea934b27764fbc7a693651f024c5497c8ba926322c0c3758c2524024d748bb91311a5a34c469c8cf125763962a06d2c91b8e394c988893f15661f149ea92f917524abc7258e89240245d40d68a0919dd502e69c9176a5770a54a00c8db1bf133be0838ba11e194fbe6e393eea62b1c6c21c8e67224e39ac98a53ef99824de460c925d26322c0c7a08e1727da4f549f78c3d262a33bc9ea93ed19824de460c925d1c2e4fbc61e93151ca64c4442092af1c964cc45df8bc31d12379c479922099df0d549644de7912e1ec46f353ef9ca64c4455992af1c964fbc74453eda6f24f5497c92af1c96330460c8eb727da33bc9f693d525f250045f188730cea4aea677d3111ca649749028dc7152e30649578e4b1d6e4c44729913725a647242b99405187a2a5c5aa93d5198231c4635852f218e436c84786e51a52343c6858d031f563eb495c907d1ba60c746e78f9106ca500c6778de50db6369c6fd8fe8a8133de40505407a7b24b245da93f8a80b2d545d4917722ea348468f811f1ef2412476e940397d2418a9fcc7b915be431c9fc908ea8032acc9f692af1c963adc9bc93d525f23d447238cc118322ea4a008b6525da4d5465e8d0f1a3e340c8bb8ceb237e4dbc2eb91f31ca644dc902907d187a365465c92b91eb6384c0a490190a0a089472e86411fc2234c7145401a7aa4abc72593791982306492e8e5327763a229ffd3191606330452d85cf2262384c95c53fd969e3ea25b6cb6d26614d966609379183249747298e1727aa4be438d84391cce4c648ff912d26ca2e6a9f6cdc727d94fee863904aa7f3347c8bb53efa6f24f5497c871b0872399c98c91ff225a4fbc5cd536d8e6e4f8a9f6d2af1c963adc9bc93d525f2330460c93ed26da4c44729925d16aa4abc7258eb71d262edc5f193f327f20d3c88e8ad7020d4fe65aa8e930ae62edc9f291751a3e047c8258ebd0d36325c6f253f78d362d546908d1f27eb389c82553f39d262edc6a290c7219a4f948ba81071a3a264486753f19a7645b29b6d3ed26f24f5497c8cc118324db49ea92af1c963adc9f89379187a38d449f92f9176e4fcc67d92c8a6db3d3473d934b1de6394c9b6925ca7e74f543e292f9176e2d3c7d451fb987a47ea9f8c93f15664f5497c8bb717c64de46a2871b0872399c98c8cc123fe481472993ef173645d48bb8107225a34744c88e1716aa41529f7c20712024dea9f6d2af1c964fb475d8e88a71f20ac685908ea3f7474499753eda7da4abc72593d523f64e3c9dd8e88a3f74f5497c8ba926f24fb461e8e350f8a4b245a78fa89cbf23b47bb53bb9bd64d8a9c7d3d525f24de46608c191ca649749c78c3d27aa4d5495c8ba915664abc72593bb1cbe3a229c7ccb11e99397e61e93d51ca6474465c8f5b203208943208c19226e3d447238cc11de637b464b8de91cbe33ac73a8d3d1a6234ec7308e2920fa1eac46988db1c263ddc962ce5d0a094fae5b6932e9c6b4c645818f4125962d9471a52d79982306489b925d1b964cf29f6d2af1c964de49ea871b0872399c8ff92051ca64d8c74453d9a5922ed49865379a7aa4be49bc93d91b8e4fb443993d5186e4c546188b73255e392c6608df118324b5c9f591c9258a394c7428b691736055485090a31dd24fa43ae9220a7b3371c9578e4b1d6e4f5497c937927da30dc98a8c27175230c46608df118324f649ea92f926f24fb461b9315184e2ea449f938f1cf63d3442e93b1055a3fb46af835523f54f6675d91c9258a39ec7298f4d1d0a21747498b9b069e44749d882ad1fda357c1aa91faa7d30bb43d880b71bcd3ab64958f909d2715cc10389011d254ec661b931510ba309c6378c6b0466270c4798ba527c648843d88abd09b94e3e55992af1c963adc6188b7327aa33046f88c191bd63bcc9c793631ca63a1498493b11d5a3d329f6cdc7255e392c9f693e927aa2dcc9578e4b15663a249008deb27b14fb675d8e88a7d730c460c8cc11be24abc7258c3716e64b5c8e492c51ca63a145cd834f1e864f549a492b725914b5e9ea8ab314762e6c79e92d71ca54f665cd936327b14fa69ea8c37262a30c45b9935b1d764e3c65883551e994d6e9578e891c954e3e3e293d526924b245d48cc11be230646f593631ca64b6474253158e3610e47338f33224e3cb49039314a5232fa49485379a7aa4be49c79378a7cf236c8f153e58ae62edc8bb8ceb040e3a4a7aac86d146a3d52807c20712023b728fdd3d516e64d249648c31186e4be438d84391cce47ea9c7cdc7176e2f8c61892af1c9633046f88c19271e21cc807538fa7aa2dcc9a4938f2592))))) (q (q (q (ReplayFast.packedGroup 6 0x4cf49578e4b1d6e33046f88c1926f21f143a887b915be3aec8e49311214243348428e531d0a2da47448be326b23b7479c8e2728254de65d58fa8a76b4f5497792c9263233049028e5326221f149da91bb24a5389e3d88e90a6b315ec2198106a4ab173c95c5053a0a63c429fec6d714163f12a09c70b17d209e29c3d3871c8d4fae61b93eaa67b371c99e54179ba211945288ded25724dee5f09300a67b4abc7258eb727aa330460c933d187a30c471a92c926f6505ca0987c50ea23aec98890a11cf6394c7a6925d16c63ba47565413a67a4f5461e8c311c6a4b2496b8e5316da503c5d594129d5b428c9578e4b11e6270c744922127c6225c3d8863b1e51505e9bd933d255e392c75b94171d5a4cf2a0bcebb1cf6505c7a6537ba7aa4cf461e8c311c6a4b249bd92af1c963adc9f78cc118324c540cd8b4f27fa3aec9888e7b1ca6497496b87b915be01849c7910b25723d3460c93111ca644dc2b993ef18e231ac92a93591ba2258c8478de51a522fa471353599cb614147689162a7fb4f5461e8c311c6a4b2498a8bab0f8a4ff299ed3d5198237c460c92ef25922eac99e935927aa4bbc9648bab26f24abc7258eb7198237c460c93d91d764c4472992051d0a309c42e92bb26b64b9c9ce533d9e9a39ec9a58ebb1ca61f1496c8e84a5cf43343dc5359a6f24f5497792c926f64d649ea92ef25924abc7258eb7198237c460c93d91d764c4472992051d0a4aec74487b917722f8c86685c9179e041a9accf4d169e39ec75d87c519622ee47d45379a7aa4bbc9649315169e2eac9bd92af1c963adc6608df118324de475d93111ca63a148dd8e890f722f8c8668ad7020d4dee6e393d526f630f46188e3525922dd49578e4b1d6e330460c93591d764c4473d8e531e9a49745b192e7282e4cf43a890a12146429477488f31d12488444b87b11bce3ca4603832922f94b9e9bd8c3d27aa4abc7259359239232e47ad9019044a19046188e352592330460c8eb72622394c92e8b4d177644dc75d8e7b1e9a15cc9f78f511c8e31c4635931525ce2eac0cd875115be01848b1909b22161e2458b8dfb19f24e3c95c92551cb637444b1908f1bca34946878d171a3e340c5f48fe920fa3dbc6ba8fe11ec6086c0958daf2829417626b91a8a6af2d949985417a7aa30f46188e352592330460c93111ca649745a691370ae631c4635941715be01849ab938f22164ae492a8e5b025a37ec3df8fe313c6145482e8eeca82f30c49888e5325ad50567e58e28a4ab373c3d5823924aa3c429acd3d526f630f46188e3525921f145d592d71ca62db4a0794139f522d2c12485fd19a54cce6268ee6a81f2dbc9984eada7aa30f46188e3525922d3c3e292af1c96330460c930d24ba394c9dd8e8917723ea2986c7c525922eac98652e7a7aa4dec61e8c311c6a4b2498a8bab169e3ea29bdcdc726f64f5497792c9198237c460c92e727aa4bbc96492af1c963adc6608df118324f6475d91c926223a247298bb9240a3a14613885d25761ee456f8061219a442c756939ca5cf3d3473d934b1d76394c3e28e8519622ee496c54078ed637b279ecbb125b13ab65a7885d184e3064729913727aa270c9f18c3727de33049d585051d5a41f46af93c7a78e3e0a9ecd2af1c964f5497792c9263233043e293d9127e1f149578e4b27aa4bbc9648b73184e217495d8f3d1ca64eec7448bb9273a2d3c7d453d9a40a394c9dd8e8917724c3470b92d922594e769f793d5273a4ec295dcb7327aa4bbc96493471ca64ada9bdcdc727aa4bbc9648bab262a2d3c9f792af1c963adc6608df118324de42b98ebb23924c4473d8e531e9a44dc9028e85186e2dcc5b491bb026e1d443dc8adf00c23d0c85090cd210a422c8858e8917c6460c74887b109ba375c1cd8f111b1e3e2c58b8e6920a60d0429087ab20fa4f8c9bd92b8a0a74fbc6c793d5186e32e47ad9019044a19047a88e471e423f1c6cf8cad024a26247148f9110fe07a40439052a30709e43288bfb05ca460a756d3d518e231ac9bd92b91cb6373c1408ead1ea54dee5b48b67146a341c436908d267209229b7c9cf214d4bbe98c8dcb25de4d229bcc7c527aa4c549da934925922d3c8dd8f3d1ca64d2c7a6893f0f8a4f5498a9319255e392c660934925922d3c5d58f0d2376225c2bc912d1e7a385c7298c37277648845738e891e3a4f8aa06cbbd178609e29f6cd1d1a3641529dad31916be4ed499e53ef9b8e4fbc1a7911d15663aec9ea93ed262a50349bc936f1ca648149bd8c3d255e392c3ae85371d1248849f187b1157a38929f7d3d527da4c54a068c2526f24dbc72992050dd64dec9f78b65187a32e47ad9019044a190460c913725f22ea47a88e4719824d748bb907d1a5a34c469c8e29257639d2a06cdc727de30649b78e53226e372c9648b4d26f650345b293d525f22ea49ec94070ea21ee406390c7260f4c1c76e537ba81a4f5490092f8a6df50349f78b65255e392c75b93d525f22ea4988936f156645dc8ba8d211a3e047c973937aa81b4fbc5b293d525f22ea49bc8f511c8e330460c940d187a4cc471a8cb91ca63d6c89b9019044a1904a0793331b8e504a999cf4d1cf63aec7798ab326664d748bb91751cc241f46968d311a7236e408f8e291cea37a44698125052a3fd41528eab1e4a4d649645413a7aa4fb498a8355281e) (q (ReplayFast.packedGroup 6 0x2da45b38c191ca644dc99e92af1c963adc660835501c23a249f18bad28322964048911d22163d9c9c387891bf64d4499e93d5186e32e47ad9019044a19049c38b171cd2003487f8eab1e561e241289247016e03849f18c23255e392c75b8f51190231f46af8f3d235e39d480186e9276a414a9a8d07d26a230dc6e7886d08de4ae49df8f10a6a34ce41248b530b464d42958ccc11832394c89b907d27de3d447238d8b1b1e360c9588f111c5243142378a0d25d14d46682908ca82b4ddc5f1893f175a2b5c083541ba7aa506c9028e5327761c6c21c8e6723fe505449f92af1c963adc7448be326ee4d9a9cecba70bee3d62a0dd41527aa4c646608df11832506c9a3912d1d0a4abc72593d527763a245f18f81267a24fc51d81611d6e33049b39313273a003458b8f2b1d5633e49a893ef1b1e3e046118f3d1cb24b9c1b5870f24054b9e5d693d527c6123c9c65351a0fa4d4497e8e58a83750546608df11832394ca0d8e84a2fb34fc5d9848f22e538d601f8e589727360c5c95351a7de4abc7258eb727aa4eec74493131b1e4cf49a885171c694d469578e4b1d6e4f549dd8e8927c6296c9a893769c6b25ec8ab5367975a2b5c0835255984630dc9ea8d5f06d646bc9f18dd114a249547df541b9832394c89b933d18464fbc9ea8cc12836193429b93e326ce41f46af91af0f123e0aa0dce53183244dc0b0933d19823d44a0d8e751c6a3d4499e8c191ca644dca0d8e7502c2095c9ea8cc1001a39fc8be8b1719f21e247a8933d1832394c89b941b1cea2da45b38c23186e375451d93ef27aa357c6c691af1ba24b9c1b584452406491c6e793c2a5cf1e246fd800d21fa3aac7958ba7267a4f549578e4b27c63b7c05192e7201545f683e9367266a33948be93e29c6b38d49ea8b73269a3d6c80c82250c824fbc7a88e471b1a3cdc7758e2a9c6b4bf483e52e7a5ce3a245f18d2527194e1e9f793871ea1506e61193ef1b16506c9f793d519823cac7558f3d20fa4d9c9f185171c6a476aa0dc00d1f154ba67a98d3507764ba47e1536794b64d9a9cecbad1ca64fbc7c58d2d1b16360c6788e59143e00fc7ac54159d2a4f54a0a92051ca64d2c7a693bb127e4cf49578e4b1d1250665d6871b0872399c0708cfb27c6485c7355415a7aa4abc72594151ca64d2c9dd8f4d1d124f5499e8c37127e2eb467d541596e64f546608df1183244dc742934d1eb64064112864127aa4d1c99e8c37127e4abc7259415001a1e2458b8f2b1d5639fc67c94191bf64f549a38b6916ce4cf4660939d1bf64cf46118f511e7a39d461b93d525ce4f8c5d393ef1b1a30dc49f933d27aa038422285171e9a48849018cb10f621c3c5f1938d020e0e6c730539da0fa4e749f193d5268e308c61b893f04ae4fbc7a880e1088a145c7a69221201632c43d885cd17c62eb426e91db1bae39d496f8dcf2669506673d8e891e9a2eb467d541582c24fbc9c38f509a4b4f547a88f3d06d639d424793e2a2fb373c6eb92dea5cf2e9c0b093b51cc2384c95c8a35248209240df85f7231937fe6c78e60a61b02dc3ed814f1b894e7661b93d526ce373c237886d1cc24b5e9df92b89e7b236c7928e358b9a402a9dacd41101e45ca99ecdc726794bbe60c8dcb26924bbc89b8b652662394a99ed33d255e392c75b93d5198230649da8c3d186238d49648f3d262a2eac96b87c50ea21ee475d91c9262242848668e5324ba2d8c7748e89273a4f8c650856b248d4b5e9ea93b5187a30c471a92c917564b5c7d493d51ca62db4a078b4b049217f46694ca1a1462eac3d88de71e72216476e4f3da7aa4ed461e8c311c6a4b2499e92af1c963adc9f78cc118322d3c79e87c50ea22b7c869857323924c440508e53226e497454b938f211e4ae46948d0f1a0641f495b8ca10a0a3b4465b4f3da76a30c49578e4b1d6e3cf49ea93b5187a30c471a92c9169e4abc725930d27763a245dc8fa8a61b4f549da8c3d186238d46608c191ca64c3492e4f3da622394c96b5379a1223b72650ce13255a3c446f28af128054ade6188dd5255e392c75b93ef18e231ac65b87891bf641b47098f11256e373c72d8fe91942454a95bcea91f5a2bc476e4b899a12168c680904ca76b4cf49578e4b1d6e4f5498c8cc125de4b249da93d525de4b2499e92af1c963adc6608df118322e249ea92ef267a4c6466092b726f24f5497792c91e7a4cf295bd2051ca64eec95b93d525de4b245a787c5255e392c6ff8e88a56f44b49868e1697133aec8e493111ca63a147448bb917c62e243a887b9219a4f642e48bcf020d4ed65d593b527aa4c549578e4b1d6e33046f88c19256e33046f88c190f8a4b9c3e28bab25b14b9e7428bab1f524f5472993eb168e2d2c12485fd19a54ade75d91c92622394c7428b69256e1d4485090a31dd24b9c5d592af1c964e7474452e7a7c63a249f4856b248d4ed690293b51ca62d349888e170f8a4b64896539d8f7243343a893d925762f8476e8433157a389295dc7b9219a2b5c08352b79ca62dcc95b51d9a3a647629ecc57b07de3b725c4cbb925b1491e38d8439248d3cf63e28b4f27aa4abc7258f3d1ca64eec7448bb91f513cf661387c527aa4fbc6608df11ea2306489b8e85268e3cf473a8d8b1f161e245c4864d235d2e2661b93d51982358c6af92b920fa044c5c45379a7aa4bbc9648bab169e) (ReplayFast.packedGroup 6 0x3adc9ea8f51190231f465b800d0f123aac87f8dfb26a215cc75d8e7b1e9a33ec52c8091271e3d9c95c8e131eca3c449b193b51ce94d469f7941b196e1e246fd800d21fe3aac7df8bad1b1a33046188c191ca649745aa8bbb1b822f8c6e38c3d267a4f547a88c8118fa24fc9aa92b91c263d949b18e751722123c82a9377864213729b1c8db22ad3efe6e3941b186230f49f7933d18d24f549578e4b198230647df941b186230f499e93ef27aa4abc7258f511c8e330460c9363255e392c9ea937727763a229bbd37719823064729913720fa4d44a0d8e53198230c460c925d26ee44dc83e8d03255e392c9768ebb1d114d469a88cb125f94d8e98a819b0dd630941aa875d1d1232c475d8deb26c63d3412b8cb91ca63d6c89b925d20322d845b182250c824d14a0d8c3d27aa37ac65c8f5b203208943208ebb02c24d8c99e86eb27de066c7a88e471b1a32dc0068b17077a3cac7558f9921623cf473a8ba70bee3bac9da918d1c5239846d988d3266d4d1683e8d0314b63f0c9a28f5325d234b46a18e751b5e38a47018e61052a4ef27dfd3e30a6e145c07093151d1232c43758ebb1bd64d8c7a68cb91ca644dc92e9355152e4ae497f907d196e3efc67f8c5918be31746bd53bd962e0ef47cc90b1266f3fd485c915d862a04948ae52fda83630f49ea8cc118623064729925d1d764d5495c93051bda4bfc6e882571a064fbc7a88c7118d63d3497e8e751b163e7472d8dcf0f564cda9bbd2af1c964f549bb93bb1d114dde99e937701b614cc62e93bd1b8e506c9578e4b1ca63efc75d8e889f7f33046188c1924ba2a5c8e893ef196e2c5c67c800d1f4a3b443c48d8d187a31a49ea8c1714764d5497692b91a1e3dfc7e98c4f11a60d946e78fcd1f223efc83a895f1b4e491c9ef9030a6ef4abc72593d526ee4eec7445377a77a371c74a92b79982506c6188c191ca649745aa8a9716c62d848e88c3d27de4cf49ea8f51196e00347958eab1e7a39d45d38b89049206fc95b816125da347c8b852b78ae617dc8c689c102b64314847938f0dca343c95b92b8a77b4fbc6c6941b186230f499e93d5198230649a88ebb1bd64d8c9de8e5301b649749aa8cb725722c5c6b08cf91fa608e46588f4ca77b4d44660941b18623064729925d27de4cf47a88f83001a1e247958eab1bf63cf473a8ba727794d469578e891c954ef6a0d8c3d27aa3aec0b09355276a4ef495c541ba8364f549a89315267a4abc7258eb70e3610e47338dc70eba14dc92393e326ee4f5499e9351262a14dc9f1875d248e371ca0d9319255e392c6608df1183237f47448abd279a4b9c9e693d5267a4d4498a853727c64abc7258dfd1d122af43ae92470f622eb461b8dc728363adc5b58b6716d24d1ca138cb90ae63d6c80c82250c824ac4a0f8789284a1b4c85090a31dd24fa2a12cf3909ba38946f28ba5262611949eb52e7a25a3a1483e8e5314b64b54072863b1f6d4dde8ff92051ca64c449dd893f1d121ec455e93771c494f369ea933d26a24c5429b93e3255e392c6fe8e89157a1d7492387b11b8e506c75b8cc11be230649e68d5f26a24f5499e93150eba491c9578e4b1bfa3a243d88bad186e14dc9f18dc72836309475b94270ae64b9c3c491af1ba211945288de525720fbc5f094251e714f367428e5325aa039449f8e2526264f3431d8cd8a84b3544a125427816e0bb43d888410c7637126fed3d5267a4d4498a853727c61d749238dc7283630949f78cc11be230646378c6b1d7637ac9b18a3b1ca644dc74282ed1bfa4f5499e9351262a1d74923941b183233046f88deb26c6394c74282ed1d7628ec6e38c2527de357c6c694270f122c5c8d7925519f237449018dcf1f7d509e78793ee9bfb41f452d8fc51f7e37445fd93ab1bda0ab46fe541ba67a4f549a89315261b33046f88c191b8e0d543ae85371e9a491c9f18e7b269632c43d88ebb1de6394c5d68841127e3a1431d8abd261a13746f48be11e0d4d466e39350a65f30dc5b7932ea6a34d4499e92af1c963adca0d93111ca648146118c19198237c474291371d7647242b993ef27aa3d44a1393511baa4cf49578e4b1d6e506c9888e53240a308c60c8cc11be23a149f78c691902357c6c693c30a6e145ca0e8f37001a1e2458b8f2b20da46bc8728cf91f3243ac8058ef524063dfc2e6839322a21c3c56991d7192e328c8c891031ada330a9e1cebb255e392c7448be327de36346af8dd5267a308c61b8eb7262247242b993d51ea2320463e93e325ce00343c48b171e563aac87f8dfb20da46bc7348dd10c9a3cf473a9003091e4d3470993c300b24ae46e78f91146a134c7d98fbf221e21eaa13d07d284e2da45b392af1c96296c86a5427a7c6145c2228e89248e2f8c176942726d600343c48f2b1d5637ec80585cd23b639d496b9335091a28349ec90cd26cd509e9578e4b1d6e4c4c7889367012643343728fc4a84b447483052d7986e373c08992d6a6d74fbc6c78f8aa1ab3a2455e942311d610d488793d921aa21ec9b554239f663edc2d19421919e0922a0fcf8b27dd50766c68c2309ce0a3490f900aa69b2eb49898f1126ce3da49da53c39c263f1c6cf9150a5cf3e0c9f753bfa2324182829ca6f21514d469578e4b1d6e506c9888e53240a30646608df11d0a3aec73d91c90ae63d349ea8c3719723d6c80c82250c82))) (q (ReplayFast.packedGroup 6 0x4c444f086d10b8e2d3c5d587c51e9a44b470b932f27d648849f18e8903463e9c44b8ae7248d48863e28b4f05264b0c78a8248a2bb3e9c44b9246a5d32b9c764538b9da24e2c9d552bb9082273c81e829b1b89389ea0d8cc11be2306489b8e851b96171c9645391927e2acc93c8107064206b49f6916e9e6b3b249ffc8971f4d460e98c8cc11832460c6e39319160633047668e7b1d761f146588bad27fe371c79a8ecd1cf632c49e49233175a393c67a84391cce3aec3e28cc11be230649c88b4f1c3e3a147298ec70c82089480c8e8115ce3b2444b8fa6a723371c79a8ecd1cf632c49e49233175a2f8c7278cf50872399c75d893f1de64c645818c192592372c89b912d1ca62d7c7638f410c82089480c8e8127222b9c59c8ec924f232ca9ffd07f20fa4b248968b4f1c3d460e97792c923062d3c6e392af1c9633046f88c1927fe4f8c71393ff27c62eac5a78dc728364abc7258b8310c24aec7a68eb7135e2b9c92392e92836136c97c8d8d17562d3c9578e4b1ea24d1c7c58b1719f2480c5618e1f1cea1f143dc8ebb219a3a245f187b1007e1372974d2051ca64c443e28fa69c4f3a1472993bb1d6e4d2c98884bd1d122f8ca068e271ca64abc7258eb726221f145d58dc715ce491c44b8fa6a3074bc483e9137225a4d1c7294e27a82a3d3295dcb4f1756506c5c18dc71cf63aec3e28fa6a7ff2eac5a78dc7255e392c6608df118324ffc5d58b4f28364abc7258b5f16d2218470f87c50ea21ee456f8ebb21424334842908b1d122af45f192bb09ba389c8c153ff9d0a394c9dd8eb71d124c445f18abd0f8a24fc26e92fd8af23e9a79acecd1cf63aec3e293951e6a4bf266cca350b9e3eca858cc7118d6040411c8e5aa79f4f3c73052fd998237c460c91371d0a372c9648b4f1756387a7dfca3517d212ac23653d5867a411a99ecd8d1846236ca0e91d31e6e487c0068eab1e794fbe1b59386a837506c6188c3d27de4cf49578e4b1d6e4f546e38fbf25fa4c540cd83550eba14dc92393e30f62301c8589311157a039449f8e252626458c31d87891bf633649ab93fea163371c7df92fd267a4f5498a83550eba491c29b93e3180e1ec45d6941b16ea30c49578e4b1d6e330460c8e53226e49745b08b6321622af469286d30122427c885910f25d24abc7258eb71b8e3efc97e8bad27aa4cf498a875d248e1ec41aa853727c6301c8588abd1a4a02447b3941b184a4fbc7a88cb7001a3cac7558f3d1cea162c8c652e9a0fa296c7a992e91f6e098c4e78b589a4b15cc79c8e251bca15ec64b8ebca163506c61e93d51ca6474465c8f5b203208943208cc11862306492e8b6316c244dc6e38fbf25fa4cf498a83550eba491c29b93e3180e1bac9f7819b1ea2391c6408c7d04ae058485892fd1f7e4f5499e9315175a0584612941b0dd64fbc7a88cb7001a3cac755900b1e7a349473a858b231942c683e8d0314b645f47a992e91f8639d46d78e291a5a0a54701800d162e0ef475590ff1f3242c485c92a11fea45747b24c078f622eb47a68e7b1d763bcc420893f0c762af426e8e2517c23c1c6f48c0718063714405905aa5fb3efc6e3941b1f024fbc99e92af1c963adc9ea8be325fa4f8c28b80e1088a491c5d6819b0f624884729934b26223d3449f84dd020e375c98991631b1e003475591571c69488699e93d525fa4f8c7df8445248e1ec45d6851717c6371ca0d8c31187a4fbc6608c1923a244dc92e8b5524422a5c67d92b9270e41f4681908f26a1488699e93d525fa4f8c7df8445248e1ec45d680e117c6371ca0d8c3d1e9a39ec75d893f26aa488426e8107257200346eb839b1cfe4b7c3088e60a4434fbc99e93d501c211147a6922119621ec45f18bad020e13741cd8dff1f154e1e6c68cb71dfa3bd267dca9716aa2f8c685938f26a3412452c93d9020d4bf697e8fbf255e392c75b9311127e2af45f18dc7175a2b5c26e542394b6508aa0cc35528314bf67df8dc7283630c46608c191ca6474489b925d16aa4bf483e8d0326a22a5c52d908f209213d49ec8faca6a33efc5d68cc1283630c460c8e5324ba44dc97e907d1a0630f49ea91d119723d6c80c82250c822d549f7933d255e392c75b8f5118e231ac0cd86eb26a215cc75d8e7b1e9a33ec52c8091271e423c8858f672572374434d917d1bca39d46c593871f3a0ef472d8dcf13023d4c6d790b8a6a3506c9f7819b198230c460c8e5324ba340c5b08b63187a4f548e88cb91eb64064112864116aa37047a88e47190231c46358c7d04ae05849aa904722fa4ae46e88e751b16380c0068789162e3aac87f8dfb1f32396c6e78f5325d236bc714829525423fd40af8f64a5fb3304a0d8c311832394c92e92fd152e2d548e88fbf17c6371c99e93d526a21d7492387b1256e1b4c52c90cd223a4f6484786e51f5634a442c90611db94ade5d68f1ca6a33304a0d8c311832394c92e92fd152e37545aa8dc11f7e2f8c6e38c3d267a4abc7258eb727de4f547a88cb726a200343c4857321fa37ec76f92b718ca036c9a693ef283632dc3c4906d1bf6003487f8fa51d563b4499e86eb1b1a30c49578e4b1d6e320463e8f2522ae25c47b28f871c26313c5468cdd1e024694776534d9cea4d3470992b91f46342c7bc87a6a5fb3efc5d693ef1b1a3304a0d8c311832394c92e8b551b8230f499e92af1c96) (q (ReplayFast.packedGroup 6 0x372c83f91371abe394c7638b390c82089480c8cb126e63f647668e7b1de64dcc5d68c271d7628ec7278cf5087215bc9ee93a524f63ef45f08e611ba23c1c7f693da9fb33a046e38fd8a5a344b47428dcb20fa394c9648d5f256a3b1c5d592330c820e142aa82251672449c6138cb126e64e947c18be10f124b446f65349a40a4bc48108e531c024d24a0d931916062d7c7a092c909b64dea9a4d12d1b96385c964846926f52cfe977931525922cfc98a941b26324abc7258cc11be2306461b8f81269230dca0d8cc118322dac9a384db10c232e472992f91eb644dc80c907d044a190498a93971e9a39ec75d81611b1a357c6138c3717563d447238f830f122c5c8d78cf91f3239a42328cad1bda1594658941717c21dac73092211e9a39ec75d893f17560e3455e8ad709b948869f1870f24062b0c73a8eeb1c5204947908f891bae35c4910918ca69344b4742907d1ca6357c96a934b277624fc9a48d5f262a309c5d592af1c9621748cb89c31d1243bc9f1838d27614d267a683850aaa4be46c6934914a24ae47878b1721ca33e474491d928360e1496a80e527d64cbc55e85cf1f663edc1e09420a3b34f8c8ec8e59007e4d7a59fd2051ca64d2c9dd8b3f1ca64abc7258eb726224eec9a59315283621847a68e8922fa506c4308f4d127e1f145d59315157a0e3470f8ba109ba1ec44799246967f44b470b8b7b0fca3d34744917d255e392c75b93110f8a2eac98a838d1f4e225c4799246a5870c4c7d3517d93864f8a9afc1610f8a2eac9c6918d1742202c7d35349984e46bc3c48f0ea44336cc66153979abe309c42e93c6a6f73e0c59c52d188ca46ba7eccd8d1abe309c7668e4f19ea10e473d927b1cc21c3c7c18fd90f123b4466691af25a23744232937b1e0d3c7ea0d8b83170a2e1c5b48b671d9a393c67a84391cce39ec75d8841118205843e291831e6633047a88c191e5a449c11286411d8e394c89b8dcb20fa4b245d584db10c23c4c9198d8d1f162c5c67c8f1f283621849198ecd1cf636347c58b1719f243941de87891abe2e0c75d87c51c9e33d421c939728362e045c18b8716d22d9c3e2831325763e9c5a58248a72f3b24658838d1f4e2d5c9cb91af05de32b46f68565124e26843b58de31cc21ba4092898923263f8278fd1291152480c5618e751962371c5738fa71d922e845ca8b4b0f624e3412482031b8a067c78f5183a8364abc72591832442389c7298d5b16e64d249108e271ca63b348c1941b26324d7c7298ecd2836259c0828b3922fa48ca9afd12d1b964b244f0864b246645f459c5349a6924d2c9dd932f27d64b244f08f4d1d124d7ca0d8b4f1ca64abc7258eb726221f145dc81a31f4e4d2c4f08f4d01ca2af49618249167e4e8c01d8fb6a6bf270c9f14d5ba8364c646608d5b28364c645818b5f0b8e4d7a6add12d1b96385c71ac6d1259145f67298cb110ba309c7638641044a393c67a84391cce270c74088051ca63b1c32082252032393c67a84391f024abc7258eb7262203940b08db11b8245f472c8d8b1f1600343c48eab21e246bc6ac8d6322ae33346eb931f90da4c7a910d18328364c646608df11832488497792c91c6a488497792c92306506c98c92af1c9633046f88c191ab6460c91092ef25922d3c9578e4b21624bbc964941b09b64be46608c19268e309c42e8e53226e41f46c68d5f235e1e247c550b1a40a394c9dd8eb71d124c445dc81a30f8a387a6add12d1d0a41f472993bb1d12356c9578e4b1d6e4c4407287c527763a240d18bb9169e30dc99793eb184e21746af91991d6242c495c89c327c628d455e8fa72482337c59f82489ab7385c5b08b6316f24e8c4e193e29c6b38d4a0d8cc11832136c43092f91e9a4c6c7ad9019044a19047638e53226e481483e8d5f1b1a356a71ad12d1d0a41f4729934b1e9a15543f292f91c2e36346af8c271f161e2432691aea5d3003c92051d99b1a4c646608ac323b1356e613941b09b64be47c587890c9a46ba9d1ce53255e392c75b93110f8a068c5dc8b4f1f4e4aac124899b11e6491a910d18328364c646608df1183248849d192211d9a393c8c1941b263233046f88c19182e304c6588be30346356c9108ecd1962068c5dc8b4f1cf63aec3e28e1e9ab744b4742907d1ca6356c7668e53177239ec7798c2710ba357c8d78789274a49e47c18b389ab7385c81084691c023e0c59c53a3a466155443087e5225a3a1470b907d1ca62ce46af8c271f061e2432691ae99572b0c3878e98a443460ca0d9319160630649648dcb20fe44dc8968e5316be3d046af92211d9a30649648dcb226e394c7638641044a40647278cf508724c64581912d16be3d046af9183184e506c42e91991d6242c46668cb117062e1c5b48b671b8e270c4798ecd1c9e33d421c8e6718324b246e591371ca63b1c32082251d0228d480c8ec91cf63aec42080e526322c0c60b92411956273c6e28cdf0b3228b49d15221a4660bcc59c8d8d184e3e2c3c4864d235d460ea0d9319255e392c66091831c4e394c91091831c4e394ca0d8ecd1c9e39ec67a8ebb08721f147338ec70c82089480c8d5b13c22d3c5d59233272a32c474081a31f4e225c9744d5b9d9a460c7138e531d8e19041128e4f19ea10e4733941b26324b246e5912d020a48cc9ca8cb11d022f8c6ad5221a7764bbc75b934b2592) (ReplayFast.packedGroup 6 0x489470e8f4f19a22cc498c8df11b8e4ec47088e46a76347749d887c50ea23aec8078e889c7f3844723912e9e6738649d753b197564b648978e111c8d48866f8926ba45244d2968ce191bc1505e1e090389e3f4d6c75a8f1f282e3844723901725a23ad493592211b8249ac65b8b171f3233e400690f11b1a2d345b08bab1b5a39ac75a8d5b197238e47a78e1d19a24ec46da8d551eae48949d68e3b245e3bac0b0815b218a3aec3dc8f3316f21f9491393db1d0e4e9477f8dc71e294ec69358cb71da214c400690f51d5638040cd8d8d1d6a38445a68b611cd6356c65c8e391e9e38746688e2719e6359c6aa8c53198a45546eb93b11b1a32dc0068eab18a645546eb8ed10a6238040cd8b4d16c239ac65c8e1d1c7e363465b800d1d56314c8aa8e39244a315c6418c7f1ace3b4429890ff162e1e246348b4d1cd632e46848f47256a3aec8ef4f479a1234446c68c571ace31a45a68bbb1c7239ac70e8f470fca489c73d8ebb236a40e46c083c11d0e369c83c8f071b8e2fe49464e3f9dfe38fc71c91d9169a1f146e38f14a3b33aec73d92270fca3d1a9d8d3b11c72489462b8c8318fe32dc7688531001a43fc58b8d8d18d22d345d58cb91a1247646e08d8d18d246d481c8d8107823a1c6d18f64a3b315cc75d8e7b1d6e47646848b4d0fca3ccc56f908d211e0f040638e871bca35846d38d80a3b3477c91353b19dfe38fc91293b111ee0e346589226a7633c543e287b91d76433474493b11c4948866ad9277196e2c5c7cc800d1d5636347088bab1c7238746688e271aaa314c91293ad1c764dec679922f1dd605848628ebb0f724e5c4e19226a82f30c49d792111c8d4e5e5a687e51f521d84744537b9586476a9edcd6104723f4a9d2c3c1211938fe9ee8ee10626273c78a875100c24284851910f1dd23edc71f8dcf1fb14f7609f866f1fb2082481351dfa3be1d4456f90a12146423477483c11c7e3a1c11c8fd8a3bf37045d58e891eca0e341a08fa71fb2225c09f8ee0a587225c9614f339f520e347444f479c7248945a68bab228a3aec73d922711ee3ea43a893d91d1149ae75a8b4d16c22eac6ad8e271c7a49bc234926b175649bc71e8eb51c22391c7a78e1d1e8e4c646f891351ab638e491284691e9e451475d8eb71d263a227a3ccd1166149ae93b8bab1d6a3d3c70e926b1c222eac6ad8e3919e636445618f47198a0f247188eab1dee14c447693ad1c764d245598cad11523ccc7734f479c22391c7a78e1d19a244d46f89319166149ae9358eff0bfa06fc7fc8f4724d149ae5d5926b141202b47fc91df1e8f3d9c03053ad870e3b62936c1af1d7945165a68b6117561f148a2926d1ff132b69128ebb1cf6489c9698eb6a69334c48df51459a1234445a68bbb17561f1482390391ff23ea45fd83c10f1a223447b838d230241548a283da9db3315c6298ed8a56b37048da92b520ea34349a452b59b8246d481c907507824d267438da31ec94ec66298c551bb21ec432c866f1dc149ae5a58d39175645b41a791191e8649aa799cc4f1fb146d66878d6120720f047434fd986723f8a71fccb91ba604fc3018ee11f22225c18982631c7d3c7e9ad8eb525aa3c7c7088e47202e4b4475a8e111c8e3d3c70e8cd11fb20d547134fd99fb2389c61286eb1d6a31fc62a8c531906314462b9401236a356c79986eb184a314ca0092431a722e9c6ad8e39167e09d49d893489e6714dc93b51b59c7a31a46c68cb7033600343c48b17077a1d7429b8f2b21ea43fc880910320d637ec73490032016196452b87e7192a457c6548ca521720d9410489071c9a396c79091b49fb344d46f8931916613c7e61893af2422391a968d07b20fa47b489a51b5a36a41d29a4c6eb184a314ca0092431a722e9c6418c5522da46fc6dc93b31c760a947cc88d321ea44048128659038232a48af4b3fa44e39ec75d81610bee45ca9d8c34f223217dc8b953b398ae314c6dc83ff1c76234c6c38ce0a75f332c80b91351c2e47b2a00cd9128014e2e3d1916ea633492c70d535b9d6a33f296ace1d19a24b545b08f4916614b5675a8f4f1ee230c470b90172422391a7b8d24b1ee1356e70c92089c4f1c6c21c8e671e5a449c7ad8e6b197248247238eb51c21484675a8e10a3d747ac5818b6b16ca4842957c04d1afe358466e91a4a307506c8c192af1c4e356c72992d5127e4d6c9578d5b186e33d421c8e671c4e394c96a893f2306506c98c8c6f18d63b347638641044a40648938c27271630dc67a84391cce3b347638641044a449c80c941b020a48cc9d78cb0a71744b46e592c913c2192c5d59233167221749c582ad196208cc6e389c311e62e947408ec90f624eca9add2ef262a4d2c9dd92c9184e27843258bab1e9a4be49c5935b055a371c9d852afa306506c98c92af1c96330459f941b2632330460b8c131d9a393c9a48ecd1c9e33d421c8e671cf63bcc8c1941b263233046f88c1925a23b347278cf50872399c73d8ef328364c645818c19170e3c7c7ec8f1f184e3b347278cf50872399c8c1941b198230646378c6b10ba3ccc98c8b031832372c83f9137256a394a799d2c909b632c4799938b055a08cc4e18c95195a15948b18789235e357c83e91371ca63b1c3208225275a4062799cecd1962393c67a84391cce3ccc78982252032270c7a38e809fb348cc43082f32592)))) (q (q (ReplayFast.packedGroup 6 0x490c71992d50dd630949ef900b0a6e355c7e7881aa7bf07c47e7ce0122c52f2e75a8e111c8e44d46f88b631c3a4c646688b30a16304ac7b753a59a062ea452a8d3b16a234445dd83ff26924a941a7852f116e3404845908f274a42c488591810642086c7e18bff142225e45e587e90a8a3f3a5e5c6cd212943465a88d1116c22eec845908f23022ffc8dc9094a0030fa47c84d2b8f724d348639348a193344449c911121164204864918117fe2fec6008d2b1ede1b3442d8321200225e450890d0a00346248008bcb1fa138ce5d586d116a234446818bbb1a7e38cc775815b218a4204847908d0f7228347fc92411f86223449c93df1edd38ce69f8bab0da22d445958d0316be4d347fc880b22e22704862909f141a38ca9efcbcd23114d366818b5f0ea2018484f910b1c654a8e75a92a318624ebc9088e46a5474a8c9a68f1f23623d3c70e91ed1be238fc77f8e271e6639ac6ad8cb91b623844723912f065a07349ef8c5924de47b47998c591be23844723912f039a389c6ad8e391b622e9c0df917102c227048628f671d76426c50688b71cf63e5471e93bd1c7621fc7e58d17256e48dc1aa9226a4df33cc93789671c7a362c29b93bd18be49dc71d8e87160a21b494b848d119e429a937cc5923da37c47088e47225e07347138d5b1cd649bc8f68df11c22391c89781cd065a356c65c8db11b1614dc9de8c5f24ee38ec743887f160a341c43692b7091a203484d909d214a429c85490891f9615244e78c0d1a322d748bf8edd114e3eea937ce3d1f2a2acc45b8ebb221639ec71c8f5324de296c29b9276a4df0d5491353df9b624f7c69d8d351c7a4ef471d53df9c22389c7a78d5b1cd632e48f68df11c7e387477f8e47225e33445988f4927be33cc2e38bab065a49bc3e282571566498c7ca8d071c7a3a1c6c58c5ea4df2eac6ad8e39244a3aec75b926f23da37c47088e47225e171c0e6832d1b62362c9de8c5f1c763a1c43f8b051a0e4adc246909b214e2f6465d526f9c7a49bc7498e88a79b2e9c69f9264a51734d41dd928a9bfb3e6481b5345a68a476a9efc5c717560cb469f9265218a1ee46e38cd2a5474a8c61893af2422391a951d34d1e3e46c4951527598ae314c93a4d7b82c22e9c69f8bd49f3b45649a2c33522a9446e6c09198a54747b47998b2f1be233445988e6b1ab632e471c8db11c3a389c7088e47225e4a8c7088c271b2e34146ad8e39244a314462a8db11cd636b45d58b4b026e171c78c8ff91c7a1f14030857322164adc71d8eb7051a360c88d8d3f1a8633cc788926120e6325483c93452479446e6c18c5718a640446d78ce11dee0ef478452a39e9231649519237170a2e044b38e3d277a38ec29b92771a0a446c5d38355167d446e6798d8b18be3a1c4368f1b091a19f484d911b1f394a8e8f68df11c22391c8978e271a0a356c71c8e6b197214dc93b92a323da37c47088e47225e34146d893bd1c76167c43f92b71bfe123433e8cf32136446c6c58f9ca54738f47ca92a31566296c75d8e7b06aa489a62fcd6323be3c3a62ccdb11a7634d471e93bd1c753e7601b8cbb17b22f447878789243e3e7474353bd98ae314c1468d8317262c5c8728f99266f330c67080b323294d1677b83bd22c94d367a78e1d19a2488498c8b309c673f0c8088a4116b1475e08c916ea1d33f9c4a48feea56f34d42cf90109fab39fc7ea4f19826e25fc78c4f9d90da0f047da521f984e358c52891ae9bff34fc775859f218a283480852a39a763e549518f1aa54b34ec952916ca76305848b94f1f9e3e4ec475a92dea7633c7c8a193b11c3a33448d88eb51e9e37fc59891c11d6a39ac9118c5118aa389c7998d971abe50848ec8e3d243e34b46c88d951b0e490c5d49225256a38ec1ff8eeb22de058475b85732289487e5d491ed1be23d74911921f06d6236c93b92431a723844723912f12fe4ad48b682f306aa2cfa90fcba91b2e31546288d5f23b2309c7ae8cb9243e14dc805875d1b8e0d542738ee11f3a381495b8d3924ee309c6af8d972446489462b8c5118a631548728cf91f3243a46c08f7f1fa636bc5428dcf23ae3e4466182631bb60954719919b18ce2e9459f895f202a1ad414c8ebb195a43349598e88a56f3cf49214f9d984e365c8cc87e7205137fe75a8f4f1c3a3344910931916614d469a8900aa5bf2d7c9688e1123da391c8978df0a6a33cac6c6800d1e6d45166f280251e2138fe5b38e3ea56b0d3c88c8e2ca3833d245978b332381487e6138d5f1b2e315c6288c7f0f222c6c009921f1dee32748d790750ea648f495a53d1a7a20032752cc930d7e3a928a1ceb524d749ac8f6922b20f949ae935907aa7633c7c9d892d11d6a2d7c8f68df1225e384472353b19e3e389c9d88eb528423ad47a78e1d19a2488498c8b30a21b2f34600833d0ec246248869142a4b311a455987c5169a2d8c5d5914524b149065a68bab1ff23ea444688f7216334246888bbb2116423c9d28f6f274730048c052d196be3ad4968517d8b1600fc8c6535f91ee4b62a10cd8d1e66357c8ef8f0ea3b3309c2328c9518ce466a8efcc2718ae314462a8c7f18d200343c48b17220646bc83a8c9518c64ad65288fae9e8f34349d24efd9dfa3dfa8d8cdcb1d6a48aa68acd15236148a691493aea7633ad470e8f4f19a22cc498c8e3d175649bc9108f5d1c72) (q (ReplayFast.packedGroup 6 0x385a94ecc9919363bb40b08ba71a7e2f52a19cf9527e250e68968a551c2d50eea1d90191eb63d7c912931b1d6e3d1432092d50e3610e465c929923963b1c72994391e8a19047ad8ec724124a648e58f5f243205849e68e7515661f146288c5318aa399c6d68bab0bfa50cc6698ff916ae4a746d68c5118aa31a46c58c5924c200348398c95205e1594784529d9e264fc49ae93491b724a746c292611bfa41cc6cb8d9923fe41e459683c90e0a497aa1cd1e528723c4c94c84391cce40647ad8f5f243214dc7408a3b06aa482c91351c198a231546cc8c9520e547666cb8c5118aa32548ec91031afe468a905ca5b1b8e482aa1ccf450c8240647ad8ec724123d7c90c8161279a39d449f82571c8e37ac9128c5118a631547338d8b0a6e50e49de8e8123fe38a462f8d350776333494bc86d252d2cb662b8c5318aa394477b92751986312c7724dfd9bd63d6c7af9225192a41e474487610232029491c91f51d9248f40928927134237f2a1dd43b186e30f47a286411d8e394c440924d23da4bc46828c9920323d6c7af92251d6e326c7768ab304ae32fc7238b77165a2cac6088b31182a4b548e091ed1ca6220497887c517562d2c951912d1c2e1b446e38fa8a383470486a91ed1e8a19047638e5311024bc46828f5b1ebe489498d8eb71dda095c29b93bd24ee38a469a92551f863c6c8968e17011e0d5491350d59e2634ec5d48f95225a385c52a91bf1f864044a1893df21a950ee80c8f5b25aa1c6c65c8f450c8240647ad8ec71ca63d7c90c8161241247b48f592251d6e315c6298439287647b48f590191eb63d7c90c81610f8a48247a286411d8e2eac5a5942f1cea50cc6e38fa8a87750ec5d38d3f17a950ee73a91e528763c4c5ac817f06aa48e25accba91a7635146828ab304ae48247238b6b1a222cbc5958fc3202250c49f8935d2692373c6d7912b16b236e471489cd1b0a33848de8ef720b2076c697848123ea50f618a8f88a87740647ad8f5f243224fc16a8deb244a31446298c551cce362ca1c91ff18be3334a1d85371d0150ee4368f3ea873362c6348c250dd6066c701800d1d5643d48818dc722aa19645d28e891bae3764a1bcbad09b950d65c98f9b19c1479660a91c318624792a19cdad1e8a192c7898d8b18b200347c54c5998a63aac9a28c58a8633f0c5209010a85f34fc5ea538b87fe4e2c8df533587ea40e29f0cc2710ba357c9f09198a8571c6c21c8e67285632e461f8c4116624c6499a8e6d0c8150b67368640a6334c6459a8e1aa857471c7298ec71cda190299acdf1266a2d945af8ec71972394c61e8e84a66b4cd465c8b6b28533b1c9b3ce53239d4cd661b8e5524b94dae96b9283187630e49b552d7986a30cc9b5d319166143563e58b589fbb19f44068f432481427e5d487510f72427c86391bf16b1509e5d492bf8f8a2acc95f53a59b8e23cc79a51cfa39e37c2868c0a51bcd34ae69f8ba702c22f529e9d3d31e114b566ad8cb91c3232fa85ecbad1d11495652d8355244d2f2e58b8f36a57b1bb495e52a397562d2c09b85c71ff14e065d58b4b27013c7e78f92a317963ad467e8e1125be2d946818b6316c22eec7358e1d1c4e495471e8d3b14aa2ea485e92a324aa38f45d48f1f14aa3ad467e92df16ca340c7138b5125aa38f452a8ba91a762cac6958b511b8e3ea296ad2d52786499c8688537274a49da868cb6521a214dc93b50bd9dfe42f45d48a551a762d9471c93cd256205847b392d5116e45dc1aa8caca17b33cc85e8ba914aa17f45a68f270f724c8c56f50bda5aa1bac61290bd17520eec1ff92a4a17b38ec6c28537217a283440693c3218e2e74675917717e246e45fb9094a17b0e1c69d8c5118a6315493390111b9e29046d78f9124ea0a9424b90bd21ea43e43f88659284e320c6548927194a459c7ee5427a0f235b66cc8c9522054e9652d93a4a7874f0c40650d19656295469d8d0316be499c8088a4110da296c5ac90d10f954f0e52a932314194f7e52a8b5116562ea45af8a4116b24c8c4e652559e3e4a8c5e58c8318a6315463f8eb519fa384496f8e6b16ca32e45b18b611c3a389c0cd925525463ad496f819b18d23c7c5e58c511906314c62a8c7f16ca38e47138b5127be362c9e186eb184a14dc701800d162e380475590f521fe44048818f991b8e0d543ae91550cb22e948af8dd71eca3764654923d204e38ec6d78d351ada023c9138e7b19623aec5d694269adb2fd45b28e39244a340c8088257091a28344068ebb1dba43348478e8917f638929e1ce271e3e4a8c5e593df1d6a4b7c9e18d8b0336314c9a28e05162e3cda9e1cd8b033636c462c800d1e6d495677f925525463ad496f8b651c723c7c5e5922519fa39ac65c8e27174e4f340b090d91d76193c73d8eb725624b546e383550eba14dc74492271dc249dc247941ea4ab33cc6c592550dd614dc7019277001a2c5c7008eab21ea43fc8808f991b8e1d748aa86591eca3b848af8dd9150e273c654923d204e38ec6d78b0521be101c38b8ee91e5149566c58eb525be066c6298db124aa4d1462c800d1e6d49560cd8e05162e3cdaa12cd3507764042a0fc7b11a494ac69e690c50f722e9c9a95427927e1372973cb171e6d498e3e28257207249be7d483f51f8531666298eab21e23f3e6ac91daa68b362c9a253df9d6a4b7c0cd8cfd1b62) (ReplayFast.packedGroup 6 0x2b0c4548eae9e0b38f478287c5270244bc7088e469e0b2eac71c922523da37c462b8c5118a615cc7088eb71c8e44bc8ee93811e0a25fc3dc8adf248651ec86394651b2249dca318e871f3a34f43ce94a31e21427ea2990389c83390432c54599b1a4dec5618eab11da3bd2a51cda320e952869128eb70ae6315c62887b915be4314a328f8b1d0e1e2483a8da31e763c42595d42b1c7248947a2864118222cc48f68c151c4e2cac80c8f5b197230dc61e8c9919363adc7768ec70f8a394c440924d29424b1a595cd051b62389c595942b1c7248946088b31182a3ad4a518c3116ea4d6c9638e111c8e4ebca2a94590da23aec921909f0336362c62c800d1e6d427e71e909f1c1e068c74454a3a85630445988c15293e50ac75a8e2716a647b46f894a3285647b45d58df11a7e5264951912f28b6391aa51d243294636c46c58c59001a3e2aa51ce3d1e32386489754a1a8aa4a8c929549fa3624b1aa4ecd31271551e66188e19275d5226a44907aa8f7168c5a9947b0f722b7c86394792119526e9748ccc9dfb066c76b8d8d1df952663dc90c517a9525e6d2913ca92b27f42aa8fa8a13f34ec030910b2862427c80853fb9ece45ca8b6d3fb22d9524e3b68fc6a92334e46848b530b4642340ad8bd49d9f03842228ecf1dc1523e7268fe8a91b023c54b904ea917030c7dc54899c3244d2a2fcd0520712f765ee8cdea85750ac7ad901919a23874598945f263151ee5a9947aa90f2ea49a4548595ea284c83b5483974e34e4a40c97f22d951fe7148e4699672f8c5d68cb2a8fb368c7f2547b85263ea2a3ccd1f22d94f165d58123278951de98c8b309ed32eb48be52b397c62ecc24792b31ed245caa35d46b1dd551d64e090d927b2193c083546d8b4634145a98ba71a7e4234a365473a6322cc2a2ecd0516a65172781cbe30cea041a767cebb1d9e39f475b8e891d7a2f8c74989870f623df47818106a8e302dc17690a8a8df2ea46e384451d123b845f1900f196551b60ad8bd4a69b362c9a28e05179551665d58d091a222d545dd86d11a7e516469f8b2b0f724d348628eeaa8b33fe4405888d22e25164a35d08d02b551a67f685051fcd519e69f8bd4a8cb2d4c0078d0d21194ffe5d5812327fd4f8645493e0a703136c9c05463975625fca30c4db22d93c1669c8bab12fe136c8b68f052701517e75a9220a8bb168c680545b9d6a3842a2ccbab1f523fe41db880b20ae3d9c8b854579d6a4882a29c7c516aa514aa2ac7c51a122d543688bab2072514e82389251f5151465a782931c3d513e6c68f0ea88f3b545598de924f23df2a26ceb51a6634e471d8e3d0cd63b5aa21c20724f23792a25c4db237550ee6c58f0e9e3f1dfc73d4e279c4e3c7c80c8f5b1ebe50eca258c11182a3d149128b310c82510c61b8c3d1932326c5bb92fb1d8e394c440924d289a4064a218c9919364bec5bb9446a89b4b1c7448f5b1ebe489498d8eb70a6e49dc55e944906aa489aa25cf1f203250ac7ad54499dda24fc9b4856f237950ce47b8f3f1f524b645a69252a5fb2eac2e48e2517424bf2a23cf5b1ebe489498d871b0872511c6e38bab1eb63d7c9128eb71dda24fc3e289c30ad63cd49138e891d922e84a195447a4ee3a246e38bab1eb63d7c9128eb71dda24fc3e28abd288a489c9d288f317424b6e96d8ec89e7f21843f29252a88b3bb449f876126d246f656b8e24a41734cc9055443a0323d6c98d8f450c823d7c91292d50e3610e465c8bbf178648646f58ec71082394ca2190191eb63d7c90c81612412391c7a286411d8e46f46c88d871cea3bac71451bda37a3d1421c944518d22d2c5d590191eb63d7c90c893f05aa1f146f592251d6e315c6288e671b8e3cd49d28fa91f4e3a0491385791e7e3a22a22cf13169640647ad8f5f24321f146fe51bda39640647ad8deb1ebe48645e18bbf2379510ea1f91e4a8832e9c0b0917ca87f40647338dc70eba14dc7448ec91d021ec431d8ce8a37b2eac42087c520323d6c7af92250872399c6e38de71e2a3a045d08e891b8e24fc55e8ad709b94f7e0df85f72319379e6e3856b1d12379c7644f238cde3c8a86ac4d727ad37f65d58f5b1ebe371c9d28fa90aaa489a717c1611c5d3cfe55e8e25262624347c58f3f162e33346b08da31b01482e50f8f58a4ab09d41798e36a84f21843f29092a5872eac9614f359756371c2b58f34a4c3162c2fb918ca8773c7c713943b1e3e4064a158f5aa8674da46594cef9756371c2b58e891d92225c3d88ceea53b38a47159337a15a3bdc99b543ba0323d6c7af92251d6e3d1432091ed25aa50ec61b8c3d1932326c65f8eed1c8e3b1c5598e5311024bc494e8e7528663d14320943b1d8e32fc80c8f5b25aa47b47af922526363adc61e8c371ca62204978929d1cea326464d8eed15664984a138c3d23da30dc7a286411d8e394c44092f119323d6c7af931b193632fc7238b770a6e49dc92a925f06aa489a92ad1ed1e8a19047638e5311024bc49128eb71dda095c62b8c53277a4954714920b1ea6167c6fe520b9ea63f0c6d78d351c5238aca1a54279e263e548968e1714aa4d749728355244d498692691ed25e22acc6088b311e8a3054963926118b200347c552619e2634ec7ca864b225a4984a1354339b0a362c7148f1307fe2ea4a19525f820a023c9294dfda25a340c70b5261969a))) (q (ReplayFast.packedGroup 6 0x48947ae9207203237ac6298e6725d23334a2c8e811ee63a22a4ad1cb1e2a27f4149922726663a0276bcd8d1d8e4824723922d1c52234c3358ce11dee0ef476b54718872399c8ff8f450c823b1c72991e5169e2ddc911921902c21f147ae920724123a348f68c530872399c5d59471292a2d3c5bb922324321f148638d8d16ee488c90c84bd1eba481c80c8c531cce4ba466693e128b2317c74085a3052648329f0cf5d240e40645bb922324324ba46668d8d1abe365c7a286411d8e05849128eb72412391c62b8c511cea48b47148b930f1241d46d18f3b23e9431e8e58dc71e2952566079495244e431c5bb92231d1a2d3c90c87c5175652549138f5d240e12f49128deb2412399c9f08b77244638bc90c53e19cea4f8474450c7a3963c5486382931cea3a046c88ac31152382aa38cf450c823b1c72991e517562d3c5bb922324321f149128eb71eba481c80c8f5b241247b462b8c5324264dbc73a947116b1327e5d89466a7c336445a78be303463dcca068e8115864f825accc0f0c963fe45ac85fd23954dbe5d58161285d51c662c8d8b001a3e2aa1acc311d862d3c7a78b751c7248943e287510f723aec5b88eb708d23a245f181a327e54c8e69e8ceb22ee009476e549f9a66527a999cd8d1f3a2b0c7028eab162e23b49998ed6a8272f8c55e8ad709b94e5e595942b236230f465c8f5b20323ad47a78c311d861eec7138c11166230549ad92c7169e2dd48f68f05272e50ac59591b1187a32e47ad90191d6a30445988c1526b64b1ca0991ed18623c147a78ec30f762eac2fe8f27275e484472353979c7a2ed432593971e9e1d443dc8adf26462dc29cbc5fd1ff14dee69d8d0327864042761cb611e65409e72393aea82747b46188f051e9e1ee403090c52216384472393af16c21b4468187bb284a38ec6c1866b22c2003462c93cd19e546c6a508e5311022caca158c111662305471391b1261e49343e292c71e322d3c6e38f149e3347b4707912d1c2e2d845b187ba9c1f2d9c5b487baa3632caca1591ed1be230445988c151c4e30dc65c8f5b20323ad48d88f4f1c7e4b1c3dd8e0f0f8a2d3c6e38f14a18f2ed469c92649c1f389ca158c111662305461b8cb91eb640648d892c7169e2cac75a8f4f23da37c471f87bb1c22391c89782271c1e431c8f68df11c22391c8978b4f17563c646c68d5f23da37c47088e47225e089c71c92251daa3adc5a78f4f16e6365c62b8c5118a631fc3a887b915be01848629085221e5084a098bab0ae6315c6288eeb24ca38ec6a0828d17263c443c48b1720ea3e646cf923d1dd9504e92194130ae62d3c61b8cb9204e36346af8c371972365c5f98ec31f0600343c48eab20ea45549bd8da71bae49dc7438293272d409e7768de5289e00343c48ed11d5643dc8358dfb0a624dec93b8d9b05263efc74381010472396c8138fe2a827489c4fe941318ae314c6d7800b1c760a34a1a541390c242848298edd289e504c0068e911d5651c49bd80ad26de49da78ccdc71c3d431e71e8bb523ba3fe43a887b9218e47b47088e4723ba37c48978e39244a3aec5cd900f1d11383ea158c111662305461b8cb91eb640648d892c71d6a47b46f88e111c8e44bc7138b4f2286383c78c8e3ca0a71b248295027845a39329cbca3509d23ecaa50d42b1e8a190476354658b8e4e0a987d42b1c72489475b930f19723d6c80c8eb525bf4b7c7994e0f9c4e2caca1591ed1be230dc5b98cb91eb6406475a8f4f1c7e48ac3dd91c5169e47b46f88e111c8e44bc2e393830f7243149e6924318b2362c0068f8aa93f24548b854539ac6368c8154b2ba8563d143208c11166230547138b2b20323d6c65c8c37187a3b1c7298881249a4b1c80c8f5b1e8a190465c8ec71ca6220438d84391c72489498d8eb71932326c77687c5187a30dc5a991ed1cce2eac9ff8ec928a62eac5a98dc71c3d514e8968e171a1240e495594531d023cfc5739226965750ac8f68b2b1d6a527c6188f0518222cc460a935b258e39ac7138bab1c1e3a547134e0f9c1e30c465c8b5318ae31446298c5518d2363465b800d0f1243d46ae910328ca1f1497493ff1d0e3b846b08f23294241d2a32ccb71da214c400690f51c021e246c6819b18d22eac6188cb916a638e49128c5718a2314c62a8ebb1daa384472393af1a1251949ff93971dc2489c3378f23027e41e48138c9f19463f8c1cf90749c1f38f4707909f1c22391a84fcb53275e4774684909e9c1f30c48f68e111c8e4ebc8ee8e0f1862384472393af1a1238e49128eb71d762d4c3dc8adf211e4234084892527e63a22707cdc71c1d3abe5da8b531a1211a484f4ef99b1a315c62988d30cd6338477c8fe0a943369c83c54659b1a31a45a98e3918a62b7ca32908d1d0e168c6b09277294251649214f05a0fa386480b549fa8562cac6088b31182a527ca158eb5228639ac65c8e2723da37c496f8f331b2e357c7828bab197247b46f88c531d5e2eac65c8b5323da37c47088e47225e348c3e28dc71c3d348e6c68d5f1b2e2eac5a98e392942371c70f4eafa4863abc3e292e91d0e516493b9451225e38447234eaf9abe2eac5a98e3923da37c46298ed51c22391c8978eaf1c72489475d8bab16a6314c3dc8adf28ca3a1ca2c92770b460a4c8468d231d1243345a98d1117c62af49bb90ce9d5f51447979277244e) (q (ReplayFast.packedGroup 6 0x2cac71c8b59237e38f478c8b751b0a52340bf8355244d47be6128c5518a2366464a910306aa4894913848314b647bc7d68dd1234544ce7a992670776340c89990269c7f489475b85731c7e104c788548d9d8647b47828f4f1daa384412b933b1c8e1eec9d78d0329193c6661291c10ff61e746288c551b32325481491031862320c6298c7f22aa3d9464a8d9918ae31446cf902b1aca1b3c8d14b438906296c7a98b431f6d38fe9128eb723da3c1469d8b751d763844723927f1d1241265f18bb7100a4f947499273869e44742e452ffa3da3c1469d8ec31e9e3b54708825701ca4cec72387bb275e49fc68192ff202207ec4328b4319bd4dee6d189891f1146fe6348c2518a23154a1d800d13c6440a767d42b23da4c5c6188c3d19723d6c80c8eb51e0a2dd45958b5918a6389c9b78e3d1d9e2acc8df927f2422391a8dfcba91a76315c62991bf27e236e47088e3b1c8e36149d78f9d16aa4dec1e48daf24e53b3e8f68c311e0a34ec61e8cb916ea38e491285731d76384475b8e47275e2d54681927f1d9e325c6f2869b211e412452c946e9d9f2d549128eb717523af408f916d152e3b3a9b7cd8b268a37dc701548d9c2238ec723927f28494c5ea508e53110250ac8f69317165652847298881285638e49128e270e3610e4733948d26de38fc75a90191eb64c6c65c92fb1e32489475b92fb1936326480c893f01c2489ca2e8e889e3349dc95291ed1e32497c1aa92269e334cec78c91ed1dae0d549135317a5e2450c61b9316a54b24fc7448bad242d517633a936919661114764543992ce50e271fd42b26de47947088e469daf095c52d9339225a4d0c70b536fa91a2cac5ac942b1c4e30dc65c8f5b20323ad49b78c2318a64b9c93b91ed1be23b5c8f68df11c7e3d3c99d87bb065a073439293bd1c7621fc5828cbb17b240f276bd12f1c22391a9b7ce3d23da37c45598f95225e38447234e8f84a23b847478e88a66f361499b83c91f3952365958b59285638e48f68df11c4e15cc76a930f186e32e47ad90191d6a3d3c71f8e111c8e44bca468c371972308c62992e724ee47b46f88e39244a3b547088e47225e38fc75d8573277a38ec9b78bad1d114dbe2cf887f1a6a3d3c9b78d171a0a1eec196928b160a1ccc4679122a6df371c71c92251d6e47b49b78dc71b16308c6cb8c5718a2314c76b825122aa3b847448dd70f622f8c26e809122163c6c237886d1e223a1c6b181011b46446a9b7d227246e40442468a0d219a3a245f18abd26dd523671e948d24ee259c9128eb71846365c62b8c5117523e544bf834f116e517488587bb039a4ce4952846f10da296c6878f111d0e489c6c98da30202446aa46cebb23da37c47088e47225e38e49128f9502aa0d3c88e946ea6df4f642e452e79b161cdc9a28df91c0a139c9734b5996b250ac9b78c3d19723d6c80c8eb5248647b4782942f82c22e9ca174b59a8564dbc61e8cb91eb6406475a8e2716b250ac8f6936f187a32e47ad90191d6a3c147139243165630c47088e47275e38e476a8ebb174e340c5aa8d3f244a03849138e89291a00fc9fd4b59a4ee47b47828e391d76490c9128b59174e43643278dc728263a226bdc8051d264acaa36c80528252d665d3942ea6df32fc9b792772942394c440942b23da389c5ac936f24ee50ac7138c3719723d6c80c8eb5228647b46f88e3f1e9e3844723946d225d2d6698792f102c24cec9e68f18a3cb47b48f28df0997f528473a9243197e4c5c75a52df9d6a4b7aa36d46d0f764f340df832d039a270446790a6a6df5284729888128564dbc80c8f5b197230dc65f930f1cea47b45ac92f0a6df38e4a158eb52286490c9b78d7b165650ac75a91ed1be23844723912f1daa34fc9de8e3b10fe3bac2cf8a1f1382426c7e58d171bfe04140709226a6df38f49b7924296b305845d3942ea6df2ebc69f91ed1be23844723912f1f2a0d3c88c8bd49daf381458b8f8aa39b34c48e65471994641ca8f2d12f16be4eba595d42b1e8a1904713871b08722cac7638e5323ca51c476b8f450c823b1c729921323ca2d3c5bb922324321f149128eb71eba481c80c8f5b241247b462b8c5317564dbc73a8b5924123d143208ec716ee488c90c8e5323ca484c9b78e751b1631640068f8a965750ac6088b31182a389c59591b1187a30c465c8f5b20323ad49ad8f4f258e3b0c3dd9435165650ac8d88c3d19723d6c80c8eb51e9e30c476187bb18222cc460a935b258e52548d8942b18222cc460a8c3d19723d6c80c935b258e2eac8d8942b186230f465c8f5b20323ad47618f4f272e2cac3dd8e2718222cc460a935b258e5164a158e390f8a3b545ba8c31187a32e47ad90191d6a3b0c3a88f4f16e22b7c7138b4f271e1f9491392250f72433475d8c5326661ee48628eb51b1a3bac9328e3b289a19ac7cd8ed8a667490c99992770526504c7445459987a32e47438e39244a1f143dc90cd1d76314ca2c8e871ac21ee48628eeb27be38ec67f8ef8a8b3490ca2c92770526504c74454959c4e2d3c6e38f14a86b38f45da8b4f23da17f4a1a8ff923ba38447234ed7a3da3b5c6078f5d240e40645bb922324321f1474684bd244a37ac5e18bbd292a2d3c6fe54959d1237ce5a78df29daf3d749038b4f16ee488c90c87c5244a3a347a2864118ae314c7338ed7292a2ddc9119219097a) (ReplayFast.packedGroup 6 0x4efc0b08eeb1c762e4c146800d0f122c5c76890f5220646bc83a8cf91f32328c6318cc320f24684652844d0cb20d447e953bf9abe365c9128c5118aa15cc75b93bf1a8234cc7888e3b172600343c4910318c646ba9dfd2251d6e15cc6c68d5f1b2e315c6288c5518fe4efc7c1800d0f123b4488191af20ea318c65191a11e2237940808af1167d4efe2b98f8b1b2e315c6288c55001a1e2488191af20ea2e946318ca31ba234bc7888de5277e4ed2a37cfaf24ee50ac5ac8b2b25aa3d6c80c8e3918a6389ca378e3d27ce32fc5d78d3923c605845ea51e3a44a3adc75d8d391af63a227d7cb591656308c6af8d97285631446298c5518fe389c1b58faf1e4a478c8cf4fafa5aa3d6c80c8b591c722caca158cbf1f5e2acca0e8e3d23da37c476780e11a722e9ca41897f05e645bc9138e7b1de649e46584ecfa25e3844723519f8f3a38148d790731946467aa37cb7328413ebe96a8f5b20322d64a158b2b23da37c47138e111c8e44bca0e8ba71c7a34e44bf8e39244a3aec7d78155069e4474a374fafa2de0384656541d86d6308c6af8d9718ae314462a8c7f1b1a507479b800d0f122c5c88191af20ea33e46518c631dea3eba98bcd171a0a4a2c70752e798464b9a5acd42b1c7248947138b59262e30f46188b7519723d6c80c8eb51d9e49dc8df8d8b1b0a364c71e8ba91d6e4f0c559910124fe484472353c3a3da3c142b98f111c2211bc72393af24fe2d5468193c324cd46fe8df8ecf24ee50ac98b8c31187a32e47ad90191d6a3b0c8f68f051e9e2dd45958b591c72389c5c480e526761eec78c8bf120024deca158c531c4e05fca1e8e3d1bae4104701537ba44e4dec71e927f2422391a800cbf116b24c5ca1591ed186230f465c8f5b20323ad47828ecf237e2e2478c8ec31e9e389c93b933b0f760394559825716561bac71c8c5718a64004a158eb5186230f46298e2714b62d0c6eb91550f3a0f247029079162e018c596943b226638f2800d22726f638f45d4934927e236e471d900119c2125c7cc902520f144065d493491c7541066fb9154a6f71bac61e8c8318a6315463f819b1c0600343c48b17077a3aac87a90ff20f2439473491551e462cb428a8dd71dc24f4c71f8f6522d2373c436937b1d0d2fc6a158e3916b24c5c8f68c31187a32e47ad90191d6a3c1476791bf17123c647618f4f1c4e49dc99d87bb01ca2cac5ba8bf120821bac6418c5318aa066c701800d1d5643d488091550cb2375ca1e9408a08338f493f92111c8d2fc65f98c97285638e478c8c31187a32e47ad90191d6a3b0c7a78e2724ee4cec3dd893f01ca2acc12b8b75244a2cac5f886eb1906314c62a819b1c06003475590f52202455432c8dd7168650225f8ce3d1a762ea46758de91de62fc48208d0325da3a3c913543d8906296c4678fb6a81350249134f19a85630c461e8cb91eb6406475a8ec31e9e389c93b933b0f7624fc42080e516561bac6298c551cf6384472393af1e3250ac6188c3d19723d6c80c8eb51c22391c9d78e2724ee24fc59586eb18a63154a1e8a551c7a066c701800d1d5643d48aa86591bae37646588be3100a50daa1ecc97285630c461e8cb91eb6406475a8e111c8e4ebc6818f1f1d863d3c713933b0f762acc12b8c5718a64d54a128e871c76369c1c3900119c23bdc1de81db1c0638f469d8ba924ce50c46758dcf08de3e446f4943d1e213c6678c8a551c7a066c701800d0f123aac87a907922aa3c8c32c8dd71dc248fc6ec89cf150e337c7948cb101a250da78cd3051bd9409628a9024a00330f46d785f920023d4a5c4cb2b262e46fc7679277285647b46188c3d19723d6c80c8eb51e0a2d6471c922518a2314c62a8c7f1c223adc72393af171250ac8f69317186230f465c8f5b20323ad47828e111c8e4ebc7138e39244a3b5475b8ebb1d9e49dc5ba8b2b192e3af478c86eb1906314c62a819b1c06003487a91010cb23aa40479409244d3aa66298e03001a1bac0cd8c5521ea19648808c831d5250249134f199c7a34ec5d4927f19d60d3c88e946d1d112e265c48a551c7a31a4701800d0f123aac8ac91b301b641ca5c4d42b18623ad48f68e111c8e4ebc71385731bca1a6c77680631e0a340c5aa8ebb1d863d3c5c4908f0f7614bc40694251c762cb41de943b1c7a34ec9f28e88a813325c128915e9d53340c5aa848314b62a5ca048ea8a37f3b3c93b942b262e30c461e8cb91eb6406475a8ec323da3c147a78b7516562d6471c92251c4e46fc71e8f1923de36146c98eb727ea4cec3dd8f3324fe48447234f3384ae44cc2378ec5260a3cca8f7cf19262e30f465c8f5b203250ac7138b2b16b23ad48f68f051d9e46fc71e927716ea47bc8f68c311e0a2dd461e8c531e3e3b5497f948d1c22095c6eb8e4722aa4ebc93f879d0792340c98290791dee499c5fa8ae1247a11bc8f951efa3de49fc9088e46a3df30f465c8f5b203250ac7138b2b237e38f471c91ef187a32e47ad9019186250ac71c92251c4e4dc49d792111c8d47be1aa9226a7eb3c142b98de5228a3c447088be91a92391c9d7927f16aa340c34d93f49c7f084c4e78fb69e334c5c61e8cb91eb64064a158e2716562d6475a91ed18623c1476791bf1c7a49dc5ba8e391e3235d46c28d93291a38fc51d91ef28564c5c6188c3d19723d6c80c8eb51c4e3b3c93b91ed1e0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2efca1f541d9cae3d143208ec716ee488c90c893f244a3d749038deb241247b4733941d181e34eca178f5d240e2ddc9119219108248946f58bc3177e50faa17cba9285e1bac73a919f16ee488c9128deb0e6e3a245bb9223243212f455992251d6e2f0c5de8f450c82314c5f191d71bf2371c5ab8278a33f3a0490b8e88a3af2ea49048e471b0a364c71491f507fe475aa0ecb772446486449f92251eba481c6f5920918a6399ca178e75283a2ddc9119219108248947ae92071bd62f0c5df943ea83b4dbc7408e89175a485a72bd1ed1cce47fc72b8c0f283a467c7a286411d8e2ddc911921902c2482462993e7277e39d28cfcd5f1846365c7a286411d8e48246288c5318aa31fc8cf8ba916ee488c90c92251bd634e499b8e88a33f39d48cf8f24a83b47b472b8c0f1cce3d143208ec71ca62ddc9119219127e48947ae92071bd64824909941d1cea4a5c73391ff1b2e308c5bb922324320b547ae920720322ef45e08c5118aa14dc7408f55199a358c528919b13c6319a94bcba9252e3d143208ec71ca6484c5bb922324322acc7ae920720323d6c9048e4718ae314c9f8817f01c248e294bce81242e3a2299bc161007e462a9f8cba927e24d246dc93371c5150765bb9223243205845d794669caf399c8ff8f450c823b1c5bb9223243205847ae92072412395ca0e933d1d0239d45d392609caf399c8ff8c231e8a19047638e5316ee488c90c884104ae489475b8f5d240e40649048e4717de2fb45e18bbf18a6315490993bd1c5234d4a178e7525ce362c740933b23960eec72b92971d9233340518e411ac6365c62b8c510116369c88d4e419bca37a47878565124e390295ac3411eed4ece48081191f4647cc74381491ac23f4a9d0c70f274133ee64b8e7b196233ec4808de91de53b9e5aa8d0925553b665d78d3922de45dc7738ed8a8db4ebc7088e46a8872ebc69c8b911a8a2acc0b08c311e3e32c47088be31c8e4ebc5aa905528862ebc69c8ab7007e3d62a21d44322dd33ee69c8ab31efa37a47794cc5a8564b5461e8cb91eb6406475a8b59165630c471c922518a6389c2b98ebb1daa384475b8e47275e2d54662927719f61baca368ba927662ea46188e111c8e4ebc9128ebb1a724efc95a90d91746193c74753b3a486364479288db28020f247558c611dee23b49d993ad1c7634c46568b551d1e4f6c52c8e891d0e421466b4cad995a489c5d1940316aa3b5462b8c51244e2e8c54b82750a5e45b49c78d0f1d0e369c8155403952e09d486d8de522da34a4a01546d96564b5466292771c4e50ac61e8cb91eb6406475a8e111c72489475d8b5918a638f46c68cb7001a2c5c7558f991e4a4eb46798e3b174e3bac86c864f28da3a2267dccc524ee50ac96a8c3d19723d6c80c8eb516b22cac71c8c5118a631547138c2519f63bd49128eb71d7634e46bd8e8899f7389ca1592d5187a32e47ad90191c7a31a45958c2516b2314462a8f83001a278c8814ef5a486364479288db28021e747558c4b13c641cc476930f9aee3dfa92dcd8724b52e8e76a8cad244e09d48bb4ed984ea489a662d42b25aa30c461e8cb91eb6406475a8e111c8e4ebc71c8ed51d763b0c5ac8b2b1b624894713836b198a1bac7088e391daa3aec9128c5318aa36349b7819b196e33cc0068b17174e43d47cc86591db2371c0708dd91c76489c7448d33143e2f8c01f94751eb1331671e8ba9198a0dac71c92251d6e3aec2b98ba31c72489475d930e97473af464b8de517d22e8c7444cc5a48633146c88eab01c223b49138dc7088a3bd413a8ee11d123a1c3d88cfa97472ebc69c8b911862384472393af16aa2eec9128ed51d6e3a4c01f8ba319ee19d49394ba3a44e3b9c8b7834f223244745d18f59081e218a773d3b307fe3bdc71d89f311a6361c773530f823e34e46dd8e8917c600fc7a552d5a85638e49128b2b1c4e1c6c21c8e6725aa3ad480c8f5b263632e461b92fb261e24fc952942b1e8a4b549368f131d6a40647ad8cb9186e4c3c51d81611c72489498d8eb71936326463b8c7316b252847298881165647b46298e270e3610e48d085371655468693b91a1197e3c943ce8dfb06aa489c24192e524a64bac5c78e170a3e1c2c8968ccd1bca35846f486c91f8a4ff46e7947d25e94a9695292fb1936326485e52a5a54a49da8d0cd39175e2f52936d42b25aa3ad480c8f5b197230dc987893f02c22d645958c531c4e49b47ad8cb9263638e438d8439174e46845d392fb19363264a3751a1a4c249da936ccbf1e4a381458b8f82a17b489485e946fa44a3adc0708445244e3b24744936925bf1ec478152d5a5aa3d6c80c946f25bd494e179827524a54c0e5f493029f5f2e440b08be3007e415410d8f58a77f34e45d78bd4a8df4b547ad901916b22caca158c5718a2314c62a8d971abe308ca3793bf1c7a3ebc93681611c5949b665f8d911e4a236c9364fafa5aa3d6c80c942b277e38f4595946f1f5e49dc8f68df116b2308c6af8d971c72315c6288c5318aa389c7088e47225e46844bf92251d762ea469c92b51c5a45bc86c8cad0c9e3a3a8d0ccbf1b223c9446d926d8f3a3aac83691af20e641d44768ca31fa611343749150a28b15cc8a28f11192e49b29dfcb2b1f5e49dca158b591846357c6cb92d51eb640647358e3918ae31446298c5518fe363499e8cbf174e) (q (ReplayFast.packedGroup 6 0x445475a8e7520323a046c583c1199a487c3c48f8a9fbb3f747338e6d0c8237847238ec71f9e39d2793d14f25ae3c9c6f08e6d1c8e19048f38de11c8e3b1c7e78e74a863334470e94769fbb34d473686411bc2391c5a58d051a222eac7088ec71d6a394c7408e8519962eec3688fdd1f86296c4369431211a40ec6808adf07b641347fc9181111a300486754319a0a34d43688fdd1f86296ca18901117762d2c5d5926f0f722b7c03090c9211d49be5a58d0524dd448e8658ea11ee22eaca358e6716be171c09b912316be432c750946b1cce39b48528ea11ee234142e392a300c2442c95b8e671cda19047638b5f17963a8496b4bcba75e391c73a8e291c56362c14a8bcb21c638146ac91daa14b3c4c96b9228a247453c96b81cd24524ebc7368f131d6a391c3208e811d8e39d47e7887f160a448c246867d2136429485390a91e86273c2a48c0d26be45fa891d2b71ea6345c94587331e86448c2bf92d89f9f362c7148e2b052a2f2c8718e051f9d432e7508f7128d6399c8659425219651ac7338de11c8e479c7338e6d0c823a847b88b4b1a0a4d3475092d6a69b4d34a1692d1203248943688b4b17563cd45dd8d351a0a37043dc8adf00c24204847910b202250c47e190c901d22f148c45225a11a2b7c79a542da85a332aa12d14f25ae37847368e470c823c9c9a691e69e4f17f45d5942d19961b446818f27284a442c030511fa312447c1ed534d9bc2391c763934d1ce9482689e85a6a1973a847b88bab28d6399c5af85c7026e432c7508f711c4e482480c8b4b1a0a4a8c56f908d0f8a3b5432a8061221642043a890a321423aec2e38dc11d423b6c5e291891dd239f49128f53171a379a865d14f25ae073491493af1cda3c4c72386411d8e39d49a68d3510fe2c14865848d2136429c5ec8cbaa1973d4c95b8d171f961ccc86590510fd20452828cf4322460124828946525b2112c5ca86090a1e080c605917ea69b38a47158295269948266688e1d26322cc2a35ce6728d6399c9048e67285640645958e472446479c6ff9218a41341ec73686412582482483e8ea12496399c7368641207d51aea358e6716b237c46ef8e671be2519c6f88e671c4e515c89a8e6d20323a047238641258250749045467a85a48845af8dff28ce27040ad90c50f72283473686411d8e394c92e8c3518662cc475a8e8116ce2e9c59b92c1065a06fc0e690a71b963d242e392d90afe4ce2a33cba728cd377e8f38e47226951ae83d8e6d0c824b04a16907d1d42492c5af91c4a41f4b6447b8e80a83b341469f8b5f1c2e309ca0e81611382056c8628ed52136283432a8f1b1b9e21b452d8ccd224a358c5289199235e3ac43c4920f1726391471486fb0f1a167c50f8fcb28d634645d08d12a83b34fc5d38bd496b33a847b88b59283a4b5c6658e6d0c824822a0ecea116b234fca0e8ddf2545507609b85c71d422e9c8a792d7279a06fc0e692291382431475a90a70f72283474092d90afe3d4a72bcd691926440a81fcb5f1d8e394c89b91c49bbf1ee48628ba717a937fe5b18b6923f347e48e751e79c2239b47895219a43237c473391e71a7e399c5b38b5f28d22704862909b1cda19047638e5324ba30cc943800d172638a42cf887f143e32ec7e58d171bfe377c5c18bd9207d50b6a169208a8d34f34775806519da3bfc6aa8dcb001a44dc5c98cf11ca548666f88d3f1cce389c6828e6d0c8248640b090c51daa4824506865516be3c6c7638dcf1ca649746138bc51c8a1afc9128ccd1ac629446d49468a43334fc5d38bd4a44b044c4e19124a4133a147638e52a3cf3a147298e6d23cd488e7508f7124962d649118ea11ee22d649259209193d488e8a793cd138243145b887b90bfa171c6e38cd29f9721fc7e55209938243143dc92a316e12d6671992b1229d2cae89a8de11be22d7c5b492d7275d50ae6688e1d1d6a488498c8b309c4f1c6c21c8e272856314c7a291ed0c822cac5ac8b77177a2f0c9048deb2446489490c84bd1d8e395ca0e91eb1eba1bac96a91ed23d648b46078b77244648640b08e2ca5ab39d4a008b571b8e09e45f18e8896b32caca158c8318a631547138e39244a2d6496a8c3d186232e47ad90191d6a33140b08ab3097a0b5449f938b198a50ac96a8c3d19723d6c80c8eb516b22cac6288c5318aa389c6128ef518d230946288c55289e00344f191029deb38f477a8161277d4e2e375938b18a6363465b800d162e3aac7cc8f25275a490c7758e3aa71738f45d4938b175205846188ec31e9e38e4a488d39175235145598c31244a0daca218cfb06d634e45d48d45156630c4912946d16aa3b647d78e89259a03849135443a88651b45aa8ed91f5e3a2496680e1244d524693b9269037e1eeca489478a717490c6c88f2511b650041e48eab16ae371c7288ef7216623b49d68e3b1a620ffc9c5934922de3a3c6298f251d5623b471880071b22236c6e38ba901c211149138ee119623c7c3d88be31202046410384dd23e6375c9d04e8fa4ee3a3c4768c311e3e384472393af16fa32c410393b29d1f489c747825127b63a1c7088fbf1c8e37b49d78c9716f22df48af8fa10cb2398462692b4a45b3d143208ec716ee488c91292091c8e314c6c68cb7001a2c5c7558f991e4a4eb49168e28a87f358483a4f5d96ee488c90c8841244a3d749038deb1786) (ReplayFast.packedGroup 6 0x2ebc8b9518f9a821b5c8c78b451f6d2dde13a82f3239d4ee65f193b8987b1dac76e5361a6be4d827e7d2fb19ea10e473393c9224d393e76691fb007e2f2a9afd41b198230640478105239d3886a0d8cc1183229544b391cea6cf330460c941b02fe023c0828b3926cd47ee7c08cc11be23d4460c8e751cb247ec7109204a87347a4a0d943919814bee72592fb1d12392c9af8e4f1d9a3f3c98a8eb7187a460c5bb8c9b1932413429b9277157a5122826cc3d26be460c7278ecd1f9e4c3498a4fcf9b8e392c727935f25f63b3461e91831f9e24fc744904d1c96393c9af92fb1d1230f461b92051ca63adc7668fcf16ee5052826d4191e994d7e9af86411d8e394c8268c41166a30fc70d8b30a0cb1afc89e535fa6be419471c529f9b524a7a903ceab240d32be05b8caea0cb392c8f48e4f1c4e3adc32a8c9b1932310461f8c3d186e41948928bab264a4da43b09445278a3f3c49f8ba1179e041a9e2d3c51e7e2cd470d8b30a78b3f3c3e28fa8a64b392c97d8e88a0cb2eac832525796960e347d45065a0ca3dd492b90651eea4c947368fcf0f8a4f1292bc9c31f1d4f165a78ae7278a32d2832ce4b25f63a249928fcf0f8a0e348329257169e3ea292bce6d1f1e1ec44798cb4a0cb2af41c68fcf127e1f1426e8ba11f514c968f493251ca641947278ebf188230fc61e8c37166241bc98c878924ae4e2459c53259882413459a8c3f1c362cc2832cf8120ca3964620904d166a30fc70d8b30a7372f849cd50659c963adc64d8c9920ca47a4992935f1f9e05846208c3f187a30dc5988e39263250b48f48c3f18822cc498c904d1ca63b1c3208e4f1d7e41bc3df935f1c722ec47138fcf0f8a195463a8c73187a30dca198c3f18822cc498c904d1ca636548bf8cf11f9e058477554339eea50cc7f19124a85b327c9785065a5ea2e9c832534d851a4592a49cba7241548269048fc6a88b392c75b8c9b193251128bfcc41187e393c75f906f0b4e406c8bf8c851b42524a8bfc8850d063c82992ce4b23d23adc64d8c99188230fc61e8c37264a4bd48bf934d1a7e50b42fb8b3126324134978926f1ca550b68f48c3d186e34fca168e531d8e190491292f10e1e50947ba5225a6be3f3c0b08f711762162c8c6542da6be3f3c0b0904d1ee22ec42c5918ca69b3e0472c8c41209a2cd461f8e1b166150967e78161174e49828bfd35f1c7245fc7c08fcf02c239645d88bd49c7338e46208c3f258e2cc2937cec70e1e3dd4320517f9882413459a8c3f1c362cc2992cf8126be38e46208c3f16624c64963904d1cb22ec4832cd411f9e05845ea53d58fca4f529afcc4126be394c8268b35187e386c598543f9b5250fa9afce4b26be393c7138eb725f6195464d8c991d8e190474490651f1e2f8c9928abd1eea45fc97a85210c2249ba992ce4b1c9e389c97d8e891d8e19048328f8f17c62eb47368eb71f9e24fc32a8c9b19324c949b491251b8e13743d88251196949be9379124a2ff392c97d872f1d114c9672592fb1d123e3c5f18bad1f9e24fc56b88629c1b19ec724c33b1e6146b649f8be11fb9354e6a98bdf126204c48d650659c96393c71392fb1d123b1c3208e6d1d6e3f3c49f8655193632643ae83550a6e32d48928f7526d2445655e9114a19f36448ab4e6ba6763a029afce4b25f63a249af8e4b1c9e389c75b86551cd6326c64c83550a6e1d7489290cf1d022af4a2450cf9c96326464d8eb726d23f3c49f8c41187e32d488a8abd1eea19047638e53209a2cd470d8b30a1531cdc8ab526f9c96326464d8eb726d22eb47e7893f1cda3e3c741867526064d64971535f9c96393c71392fb1d122eb475b8fcf127e210432a8e6b1936326456b935f17a62f449378e4b25f63a249af8abd215203846e390cea4df449493793691e06449c6e384451e7232d46f28de910b241945048dc4a153392c85492fb1d123adc7248e0d264a3c4c0708f74a64b326c64c9324a6bf392c7278e2725f63a2456b8bad21523adc7e7893f0caa392464d8c991b8e38949b491251c1a13745f18be11f1e379478989011bd1383663a8c73208a38347f150a99c964bec7448eb71f9e24fc64d8c9925ea42a45f08de51bd2371c7604c0d8cf610cc43150a98e5e3f3c49f8c9b19322b5c5d68fdd10c63794871c67b1bd1323e7c48c8f1f8d2f2e5d99172a4df39ac93786750ade3e5a852d16507ce4552864c17f26b949be64d8c9926d2433e5d68ad71f9e24fc7358e25020e2af45f18f96a09b37c47278ebf187a30dc97b4fcf9c96326c64c8eed1d6d445637687491c4932ce4c38cb2a08b363c7c5524b9e8a19048f68d311a7638a483e8e47202d3f765d6876b24893c9e6d087ab253e481e3cd8fc6a1cf439c7588e4d1cb53dc67508f709ab737c48f38e4722694b2e96592c89edb3a6c73d8654a5172da45b3887f256e345c682928b1ed948a66128c23224e4b469688eb524513b6e6688e1d16624c6475a92209cfb362c8d787891e1d392e7af8e4b1c4e39f476d4e39987a47a461b924c9e172c0c8f4c8811ca647a47c08f0a9ebf3d7c7ad90191c72481c6ad52efa5de389a59acb33165e2cd48a751239cf63afe60c8ebf1c4d432ea358e671d423dc486591231e4e448c865946b1cce378472391e71cce3a847b88fdd1bc23a849258b731cce39b43208e47169634148228e111d8e))) (q (ReplayFast.packedGroup 6 0x2d8c1244ead9d9a3b540b08e589ec73d8c8c192ef27c64b247568f630bee4f8a756cead174e30c4a0d8cc118323a3476a93310f8a0584729918d24ba202c5bd8dc71f4d3ab67568eb7174e4c440b092609d5b394c97dd2ef25924c548c18c312836330460c8c9924ba51245bd8f4d1b8e23cc92392c30f8a1d4475d90a11dd24bec7564f639ec645749c6915d1d9a4bbc9648eb7174e460ca0d8c81289215544f08e5316724f7c9dd9311033632dc6c68161162e0ef47cc8cf921d651049058cf111a6392c38788a115a63bf46b78ce11b6e1734a0f9190a71b270c7a6541f994e42e2a20c03f1d1145768ae803f19614576746915d0c82089480c8f5b19723d8c4e192331cf63b540b094411d1a4574320822520323d6c65c91831ec6270c9198e7b1862506c66094471cc21c3ca0f8d3f2719507e76a8161174e45caa20d44123062e9c90594491ca633c41c38c3128363624a0f9183174e482ca248e5319e20e1ca0d8275011e33547ea93dea83f3d04964855513c233547ea93dea883511c7304fd5a2c62f2e58b8bb39f3233e47255449a30630c4a0d8cc1183244dc92e8dcb2891392e4698e4aa7bf460c618941b19824e36898907f28931f9496454479daa058479d515d9ec6460c9658cc118323b1c729941b186249743f28b7b138648cc76a87c5174e4572725ce4b1fc145766e3856b22b93d8e6608c19230648846188cf50872399ca0d8f511c8e4c548938ecd044a3b54320816125963b1c729913724ba1f943688469246641f47898d8d196e066c58b8f9919f23d8c01f8cb09ec722a45d3920b1c52234c7b18e4b9ade392c67052df99ea10e47a88dc725be3b3476a8e7b127e3bcca23944901c211149198cb126e64f247e78f2d044a3b2432087b11d8e389401f8e74a8934b7c7668cb125be3b3476a893f1b8e2eb4a24938d288e2eb496f8ecd1daa058467a84391cce3d445f19129224e08949ef538d95ae13729efc6411d8e498473a5447a5be3b3473d8ef31daa24fc6e383550a6e32c4919944926e62b5c71252dfa5be47eca238d211a5a347c6a08d331a7e4f7c76a8cb1271a14dc9f18bb302c249829c6ccc123f6511c69f8c1925be34846968d1f1a8234cc9ef931b1eb6406411286411d8e394c89b907d1ea2391c7148ed5196239ec97c8dc717262c5c67c938d179639829c6d31517c647ec5d9944927194f7e97c8c7d27be17dc9f180e10a2e3f547af53dfa5f2371c7a88e471982306463e93df25f236b4a0d9441283e3adc6e38f511c8e330460c857323924c447888cb91ca63d6c89b901920fa08943208e29282a1d7429b924727c63adc5d987b11a4a02447b39260a82b371c98a8b930f122c5c6fd8cf91c264ae428f8bcb27c6336451a85cf2829507e7a691e906aa146c98a90cd28314f7e7448ebb1bd64eec7308f8b01ca32e47298789162e3d6c89b8dfb19f2406483e8e13044a4ae43208e2917964f8c9ef83550eba3d7c92385cf1f6e3ecc4e783c11cc94f7e9ef93149797145c3878f772406234c9025447a3f6371ca2391fb1b822f2c72993b127762ecc7444bcba3f617dc5e58eb71b8e4744a0f8161174e45caa0fcebb1d122ecc72789c11ece0244a0f8bb31b8e4acca0c93d9187d507e98a83550eba30fca0f9246a88f4f8c07084450a6e491c98a9447196200fc5e55447974e330460c8c7d1ebe3adca238dd7007e3a2475d93bb02c2394c8b88f3b226e4d7c0df8e6120fa399438792e922124ae27eaccc1183231b46358dd7007e3a2475d93bb02c2394c79d913726be39846c7907d1f161c3c7ea800ca88f2e9c8b981611ece3aec048941f1d112f2e76a8cb102c22f2aa0aced321120e029efcba702c24aac9ef8e64a5bf4b7c5bb8f51282a39d45d78d39187e4b7c7a894151cea511c5d78d3923a2371ca0d835501c24c549f192770bee4acc64d87571881511e7669447196150565bb94151d9a48cc763835501c21904658822517524eda96fce531f024b7c766944719614b7e75b9311127e2ebc69c934b27764ec407084450a6e3d347449247262a21cc96f4e219982306489b8e2120f94ec69f18eb70bee4ec49884c3f9e9a3b540b08bd4988327047b388b7201e45baa0ad1d119723d6c80c82250c823b1a61bd12d1c2d511e7668e7b1de649e45db8ed5127e058469c803f1eb2511c7838be117ae218aa24ccf50872399c7a88abd1d0208943208ec7007e39d293bce8919623aec766816123f64f8c2fb8c9a96ef506c6608c1916ed44266ca91091c2539665d3858b23193c2e7db8fb3119e168c732548b9eb633d421c8dcf068208e41bc8e61199a44ac6a08d4d2915399664c904d0491392e6d9918ca3d30dbc5af88de9ed73d9c45b815b1a8a3dac858916e9edb4bec7b6525fa3d2497a677ccef1c9549368f4924c9ebf39947af52b9a5f64ae2978d1e925e139c697d871b1ce24a4c8924e43a5f6390a744ce891c9547268e48e4aa0ff3c2c83f501da5f6407285bd2fb216d44b68f4912c9f033e0472c501fa5f6407a817d2fb205d40ce97d9032a0634bec8184c9da5f6327283cd2fb20f1408697d90209e833c2c7a04f91a5f63e42838d2fb20e13a6e97d8e9aa2633c2c8984eb79d6e392a65cd2fb197133d697d8cf4a09b330460c8b6116ce473a64cccc118322d8c5b491cea5572d4c9554c9b9a72) (q (ReplayFast.packedGroup 6 0x460c64c8e5319824cbc766853706aa1d746589115246540ee8c18cc11932394c9978ecd1d8e19041128cf50872399c65893951f9e3a040709232a81f32647298cc1265e3b1c320822506aa4e5288accf5087232647298cc1265e3b347638641044a40647648e671d0239ec7798eb7262224fc9b99114a65f2da45b1932f281e30da996d1f51d8e32e49965447a88e3a2481d8ecd23f64b7c97792c917624e345f181a3007e4c6c49f84dd24d22f5c8c6531ba4d240ec76691fb007e4c6c96f92ef25922ec464d93e31d6e460c7a88e470ae647249888f111972394c7ad8cd91c6a406497c8d950e1e08943208e4f1a6638a43358bb2a4d34e3496f903b1d9a4bbc96481a317c647ec01f8bb117223adc93491831862330460c816102b63d9c988809100c2394c26e925d17763dbc2818fa6a637511c81d8ecd23f64b7c97792c917624e34111931b02c227047b391c901223a245f181a30b923b0461e531ba0763b348fd82231a824b7c97792c9176245caa23d03b1d9a47eca23931b288e375c81d8ecd1bd632e47ad9019044a190496f93bb1ca6336497c94491e9a38d464d93e3115236348fd92ef2592460c75d816117624e347a88e4722124ae49748e65293e38a4469866b263a458298dc2231cc1511e81d8ecd1bd632e47ad9019044a190496f93bb1ca6336497c91fb25de4b248c18e351d7605845d88c9b27c63d4472391731a8234cca238e28a077326c96f91831ea2391c7468ed51cf6058481d931b25be510491994491f022e9c96f944124664ec48c194491ca62ce481d8f81279a4f7c7c18b1719ea10e47338c9b1d8e1904112920b1d014c6e97791fb27c64c6c99892c91eb6394c5d8901919b238d411292f90c8245cc6a08d331c52511e3358d8d1cc21c3c5d9cbb3162e45829e6d1831862506c60b93cd1c0d482e76a81611cf6482c678866b17661c3ca238e60a883510481d8ed5127e4e3460c92df19ea10e47a88ead1cea3e0476391370c82372c11292c920322eac6588be3034613743d88ae71d912ece6c38bb29d5b40ec7565441a076326c67a84391cce3d4474082250c823b1c7568e74a07739ec76a8c9b271a4b7c67a84391cce3d446eb903b28824ed480c82250c823b1c7a88e75007e32c2a20ce8127c63a7411286411d8e394c73a94491c6a3994111923325d239841a09440a76b3a347ad8cb92076375c73d8ed5271a4b7c67a84391ea24ed45e592df211a3a347ad8cb91bae3b540b08e7b25be460c6c68bdd1d1a3d6c65c903b1bae39ec76a938d19ea10e44548cb1007e3e04732939f1cc24424a4d4bdda46651247298f81044639843878f8b162e33e47348fc71afe3bac7f088d319e1423666a8cd91f0200fc6584bcb9d8e394c73a94491cca088c9198e6125d222a4a2053b5a5be38d47c0803f196151068848ccca79b023c4f093cca763460c618941b182e381c2aa8275279940ee76a87c524d24e3496f8c19207649a45d38dc7276140ee7c091371b964b2465881a31e2949a69c692df230630c4a0d8c171c0e2d3c5bd93cd9e824b1a9d8ced502c2527c6eb8e7b19364b7c8c18cf50872399c60b8e072762394c7638cf10446190473082251b123a049e68ed50f8a3c529e6d2c7279a06fc83f926911a61c3c59c931d1f054ec676a87c525be306489b8dcb1e2a4b2298ecb1719f239a498e8fe099374e3496f91831862330460c8c9b25de47ec96493b11ca6497481d8ed50bee510281dd41b25be460c6188c1919824ec4729925d16f2326c8fd92ef25922ec49c68293169e17dc81d938d193647ec96f92ef2592460c6188c1919824ec4729925d0bee51042b994491e9a474465c8f5b203208943208cd925f238d45d88293169e4ed47b380611e294ed675b85f71b1a3d4472393b5293e3c447148e2b196e0d045e5503b9cca168c81d908d218a0e045ee918ca8832ec41498b4f0f8a0584a20915ca763326c8fd92df25de4b245d8938d05262d3c6e091832762503c5b68eb71a3e4c442fb92ab0f8a05848c68249167a3e9a64dcc9b1d8e4cac7668ed502c21f149c692df230630c466093cf1c6a3e042fb8e4b25be3b3476a93cf1c6a3e042fb816119ca41fa725d2c9169e0a4c5d88fa722e6463469f8b3d22ba44c264dcecd1daa05843e2938d25be460c618941b1ea2330460c8e531cea44dc92e85f71b962dec8ae92c905262ec4a20cfa7167a463271ad1831862506c6608c19226e49746e58e3520f94f3e7668ed50f8a4e3496f91831862506c6608c19279e51049198ecd1daa0f2c0b08e7b25be460c5d385f72416326c6788b39070e361c79b8b171f3233e4a458e4aa79f3e049e74cd9a30630c4a0d8cc1183244dc92e8dcb08d24b229dccecd1cf63bcc93c93b8a79f44dc92e8dcb16f64b24149918f9e2a3b9c73254419d9a3b5407281611cf64e3496f9183186233d421c944909063e042fb8c9b1672066c6c68f370f1237eca2085f709063b3476a80e502c239ec67a8439231e33649e75441a2ba3d049648bb119b24ed49e7515da8362de4955915c9ec70d047ec8c4f1eed4e366608c1925be460c6188cf50872399ca0d8f51271a4b7c7b18ecd288200fc6585441a5be3d8c7668ed502c239629c6ce751f0247ec89b925d28923b346e58ec716f648cc76a92c90c821f145d5822520324e94893515d96c2) (ReplayFast.packedGroup 6 0x37b45f092daa873481480f902120e2394c7028e0116363b1c3208225224e309479e92f128724e2459c52db975a371c12892daa5bf19047638e53288e39ec7798cc11832488476a893f26e64d845bb8d911e26380c0068eab26c6371c6eb93c995ae38929a5ce8d26961bac7468e7b1de64f249b9835524654f26a238d91184a236c80580131c0a4d8c6eb8ed5127e2b5c6e38e24a6974d2c1aa923326c2394c7638641044a371c9e05361998230649b0534b9d1a39ec779937306aa48ca746d1fb175a511c73d8ef31daa2acc7468f511c8e4d2c65c93151ca63d6c80c82250c824f2497c927919b2388461292df2696394c9e492f919b247ec98a8b7718624c3296fd2050dd6500414a91cd1c514f269a58e5323f64c549e4934b1ca647ec98a8e8d19724bbc76a87c51cf6506c6608c1925be511c6c58c192696394c89b91fb262a33046128c07288e30649a58e53226e47ec660933d20fa4d7c618930d2629301e9028dc71c0600347958eab06aa3cf43ae907d248e4d7c60352dfa3064b7c9648e351862371c3c4925d1bf62eec5bc8b7b1e2a399468891b520724a341e08be125724ab46f653c9a7c64f249a58e53270e14dc71a53c9a3064b9c90253879ea2391c7468cb91eb640641128641288e362c0cd8f37001a3aac7ce82951c5239ec7798ed507962b0c9c390cf2572375c4bd8e611a6e35349d384a31fa147ee5d68e7b1de63b5407294472836330460c91fb27924d2c7299137264e4e447308dc726fe49748e78b85207a4be499e907d25ce4f8c541846f1e154b9ea238d8b18461cdc97383e70b9a4f4479b503d9daa2acc93c939f9a7a45ba9c8d32723f64f249a58e5320764f8c40291fb279239eca23934b1ca64c9c81d93e3183244dc5f18bad1de63b5449f8e8d283633049c88b73239e2e0c5c0939f1cf63bcc76a893f24f22af42e4539fa5f24cf49cf907d001a4d7c99d8fa5157a301c73284dd1ec2491c6ec829b1bd2028c7c3903d113e4ca29c8d4471b264c9c8fd93c92696394c5f18bad1cf63bcc76a941b19823064902925d16f64e4497c8e03001a3aac99093e312f642a2994c5491f214e7e9c49446a077511c6c9897b0e6e3a648ab870f1d563884006938925f14c865f18bad127e2af456b84dca64f47ec9e4934b1ca64bbc5f18e951cf63bcc76a84bd288e506c6608c1923064b7c9648cd91c6a30c40068789162e2d3c0d192f91b22357492e8dfb21d639a46348b7d08da4dfc7308ee31c2625ec95c8a3527c54dfe5f18bad1daa24fc9bf8f071bd210cc33d8106a3f72f8c73d8ef31daa24fc8fd9327264240ec755939f175a511c76a893f19ea10e46c9897b22ae2b0c6e38ae71c6a137472987b126523b1a9cfce61273e4e9c9ca503ba64247ec74a94471cf6003496f939f1cc225ec81d52dfa696394c96f532181c247ea993d1fb1d2a3b5449f8e7b1bae4c9c6eb91fb26423a54a238e7b1de63b5449f8d6719ea10e463e8eab1cfe4ee49cf8e611b2614847ce915725ba19e45618dc715ce38d47298ec70c82089480c8bb1230630c4a238e7b273e39846c98be3175a3bcc76a893f192e367c6f48fc70866001c0838c4324f244525d8cec9201232cc881927918d22ce29dcce7f1d56375c8fd94471cf63bcc76a893f2696394c9ca927907364be47308d8b0a42455c96e8ac31c694c9e81d8e61273e0e6c6598ae7248d4b7e8c18cd91c6a32dc97c503b8f36189439a94471b26148474c8fc70e6e367c6d19183205e30c428a8fcf98f23f8a9caccb315ce491a8fdd3211d2a511c73d91fb18d2362c9c4800d0f122c5c8758e69272a4f8c7e78dd715063b8c7304fcfa72a4f8c40294471cf647ec9c4800d1f4a31a49908be31d2a2eb47798ed5127e359c63e84dd1ec237643d88de91f9e325c4d090091f0e0e4c8815395a88e39ec8fd93891c0226fc00690fd1f4a1e2463493211d2a4e7c9ca8e61044a19047638e5328e23a5499091fb18d2511c6c58e7b271200343c48b1721d639a49cf8e611dc6375c5f18bad1daa24fc67a84391b8e40ec26e8e9d0f6209447644ee39d56511c6b38c7d22aa4a8433c90732012325c6cf8fc91dc63f1aa38d06d1bf6511c6b391831c6a401c618813f0cde0d047098f871fc61da4a388c78a3f73a545d68e7b1de6330460c92211daa24fc67a843923f649e465992df264e4ee47298e9d19b2094476452dfa696491c729825119b14c865ab944726422d1c5f18e95175a511c76a893f1cf63aac6ae80e104a2371c06d8fcf19661ec426e8dd70736455c6c98e60a64300349c49320a3f74be4789939504494456a238e7b25f22ce49cf8e531cc238d44bd940f9586433a990cbe3175a511c73d8ef3198230649108ed519ea10e47338dc727224be47898b39273e40ec1128e531cc23a046c980e112f614849908e349f9f2eb467a84391d9240ec74e4b479862308c8c1539599ea10e473393951d014c9e67a84391cce3b1c59c864127724c9a5a4cb4f27fe491a81dced5157a2f8c49f8ad709b94cbe83c8c9521a94f269e49232993332647298eb7265e2d8c81d8c311b8e3d0496493110f8a2d245a38bab1f4d4cbe6608c991ca64cbc67a84391cce3b347638641044a3f3c740940f246632c49ca875d22293f3e64c8e5319824cbc7668ec70c820894070853719623f3c919503ba076)))) (q (q (ReplayFast.packedGroup 6 0x36c46c880e127c62af478e86d314b2193c855908521ae436c6ed8fa323d24ae480793db239a0e0c7149107070e0a544698ff4a6af460c67a93471e9a31c47668eb7288e375c39793571ca638d46c8937ca6af511c6609357265a44c46c98caaa68f511c67a8ecd268e4ec497c93cd27be433c67a8ecd268e4ec497c93cd27be460c65b87891bf63adca248e53262224fc07287c5288e362c5b6941b25de4b241c28c99182e50645d08ad71c4a4c4c4868e13257232ac9f18f151f660f0477f541999ea3b349a38eb72892394c988893f28364bbc964838517722b5c26e4caba88e25ec65550cf957a433c56193e2a68f511c6ea8c7119ea3b3475b941b198230645d6934718e233d47668eb719824c44072941925e2506467a8ecd1f0e33d47668e8d27c615bca0c94231d6e4c4449f944718e2305c60987b11c4a480497c938923f64db27c3c75d248d4bc6978935722623e1ca0d80af1d9a2af43ae925f248d3e1e29b93e2a68f394c8e8920524ba4d845bb8b7d1b22236c97c93eb262a433c375819b1c062f8c33a9351001a1e2458b8c651d563e9487e90ff19f24d8c7928971268e41b46fd8cf51d9a4c5463892051d6e320463e8dc11dbe3d947c38e132642313c5468cdd1e0246dc7765347a7c611149f788e912f6491c95c8f7726260d942e48f91223a28144af92e786163ef29f5d1fb288d4db670090209d1b14dca0c54239d9a2af429b93e2a8333adc988893f175a33d4766931517c619d4a0c8cf51d9a4c5433a8be31d6e4c4449f8bad288e508c46d90cf1d19508ea238d8b1d6e4c446388cf51d9a3304978935716da380c898800d1d56508c6eb8abd26da455aa11cecd262a19d45f1893f01ca2eb464c84dd28461ec49f18445248d506697c88730b9232cc55e9247088a4f8a746cad709b9433ea238dd7219e3aac006938898e333d47668eb71932511c618918318e24c545d68be31d1a506433a8c6b1ca64c449f580e5127e172490092f9267a4b9c9a3942327c5506667a8ecd18e24c5461891831d6e33046f8941b18323d346e3941904a2038449f86d3248e4f8c98890a30f62394c7428b83170e18ec6e24c6b9862460ca23936116ee4cf497c4e8d9862460c67a8ecd157a4f8c7468cf51d9a31c46189183157a4f8c97392f9262a3adc5bb88731ca64c4449f84451966491a746c0e11e9931c6618918319ea3b346e38c71157a14dc9f14c7199ea3b3463892b918fa3a347af8eb718d633d47668c71257231f47468f5f127e39f40728c3123063b349778c992836305c9af9367015e394c9f592e727c63edc7d983c1119e3bfa73ece7d268d31ae2b993111ca64d845bb8d5f25f231ac6e884651bca0fbc5f08d512122296473ecc3123063b34a23933d25f221cc56b8e24a68f30c4660936120fa394c9a3912c98d7511c5a3919b1c024e22638cc7d19ea3a347af8b471d9a3adc6388c6b14a2358c73e8fed25f214145bb88731cb63fbc7298dcf1a5e368c988932d079634f47f84e8d98620d548c1525f910618ec7db4f63a88e320463e90cf1ec63d928fdc8db23f54bc6a0d8cc124be4bc28fdc19b184a1bac9a84e7d968e511c5288d631cf933d673d8ef319ea10e473391fb1d1a50e46189183246650e4618918323f64dcca1c8c3123060d54a1c8c31230647eca238cc11832488473d8cf50872399c89382250c823b1c72993a71cc2364c9c9941b198250e45b98c1923f633d421c8e67224e08943208ec71ca6473c5c38b831862460c5a3944724423b5449f884115663cac7558f3d26123c4c9739129157a371c8de825125b63b24160863b1b8946f676a893f23794e4e476800d27123c4c71088db27254dce1aa8f2ca46748cc9b9927b044a4064893875d1d921bb49e0527b9862460c6608c192442511c3208ec71ca64d845bb933d1e254e9e7468e7b1de64e9c6e3927aa8733a348fd8e7b1de6330460c922119ea10e47339439230646d4a1c91831d1a39ec7798ed5127e301ca1c8e7b1de63b5449f92cb24f233647298ec70c8208946218cf50872399c55e89c31d01310e6218bad1daa24fc7838be11b8e1722621cde90866371c71252cb9d1a50e49659183288e362c0cd8f3718861e2458b8531032633e49a589c327a614546279031192a135c8db89811afe3f829a5d4471b16460c0cd8f37001a43c475581930a621e246408c7d138635649a591d323b6455c63285cd1eca336c28a90d520614d2ea238d8b2306066c79b8b1721ca00348788eab0f1231a46b38c8118fa35648e991db22ae173433c8f652206325483c851526954b2e6608c192442506c7898b3919aa089472992cb24ba2dec80c8bad1daa1f1467a84392749301e919944927624f349b98e5327be3b1c59c8cb70c8200341128eab180e371c9e451b5a24e08943208ec71ca6512466c8e3524663c4c65b8c69001a1e2458b8e011aba43ac73489bf1b8e46d487e8fa5288e38d46c88ee312f651c28dace61274e49ea603d44719ea10e47338dd7157a433c986cac31d014f4ea238d8b03363cdc0068eab190231f47ec83411eca455c8aa82090b9a4f4a66dd4471b163cdc58b90e526954b7e8b493d2a6974f4c7ec88e722d150e68fd9447198233d421c8e67182e304ca1c8e8d23f639ec76a893f19ea10e4733934b1e5a449c11292df246603848948abd19b6) (q (ReplayFast.packedGroup 6 0x368c7f08fc71f12312c1b2837d194a39347f48c8b1b36088485d90bf18aa314c32c4c9d969a031c3f29046a16b42d464e8d9f23214bde97b8df09c6b30ac6168ce0998f3a6c6638654a77715cc6f28eb698e3511c9d78ec71ce9511e5af8ec71cea37827eecbe11fb9389e7138c7d98fa511c6b38c712776394c71a92ef1e9a4aa437585cd072648147928d97168e357c3ce91b3235d4aa6a238e3525de236c9dd8e5318e2359c63e92a9230633d47448deb19623b3465c8e3525de511c46d80e127c63b846c88f5b203208943208ebb1de63d447238c811b660a547b28e29189e180c28a8f911bd2098c510814f20b6375c20993631cc23aac1a08e5e9ecb31c467a8cb11d9a3d9482692f91752506c9dd8e5318323304618925d16f6460c7448deb197238d4977944711b6038491f93e31b223d6c80c82250c823aec25e8ab31de64c547a88e47052a38a48e68fbf19ea32c47668f65209a4be47448deb19723d6c80c82250c823d447239447052a38a41ff8ba91d762acc8e683e71b6638d497788db0e4a06bc6018e6119760d046d790b913e63dda7dfcde9192e37b47df80251d0e398470992c527b53206a0d93bb1ca630646608c3124ba2df45bd8b7918e2460c67a8e891bd632c47668cb91c6a4bbca2388db01c248fc9f18d911d760b5425e931519023c94a0083c91d56316c72890b311da4f6c95c8fbf1f4237b47308c970682457c6268f76a55348146cb8b471abe402ca0092a9163619e48d94f4da88e38d497788db2306364467a8e891bd632c47668cb91eb6406411286411d760f2c9dd8e5318e23d447238f4d16ee31ac97c920523a64134714800d162e3aac87e8cf926c63b7c6eb903b27de23a473092b91eee34dc6a6897306ca3ee44108f90a3670bbc8d99072989b313432c4f65a8364eec7298c19198230c492e8b7b18e2460c67a8e891bd632c47668cb91c6a4bbca2388db01c248fc9f18d911d7612f498a8c8118fa003458b83bd1d5643fc67c90eb1cd23c949b193db052a0f9c7b292b921720d047df83651fa637b46bf8c971cee3e22977d18319ea3a2475d87c519623b34977931516924b228c1ccf519623b3497793bb1ca63a2475d8cc1183231f48c194471c6a36449dd8e5319ea32c47668c7118da32046378c7d11b6028c12884451e9a2ddc63592f9240a41340cd800d0f124d447558fa521fe37ec8368c651e4a4d8c4b88f651f0a384c5468c4f19ba41e478091b6a307460ca2492c918623d7c92e8dc715ce463c9f14e35a776394c67a8cb11d9a31f471a93611ebe491c9dd8e5319ea3a2475d8cc1183244dc83e931519623b34a238e2125f2362ca0d9389001a3aac7328c7d19ea32c49dd8e5326c23d7c6608c19226e41f471a8e891bd63b3465c8f5b203208943208ebb262a511c7a88e471b660a547148e991dc203849f1933b265939967ce93e3267639948aa8dd701ca38fc46584052731491e1289246a65b39941dd93989d3333d46588c7d2776394c9b08f5f04a238d29ccccf51d123aec5439398a31f506c5bd87c5231e4c529eecb171cd23f1a855c40521553d8e69e81af1ef94d1e179827502fe4cf699e907c99b341f45b08b67267b44c49f5cc3122594a866c292a0a62b31c467a931519623b32777c4ab1ddd31c66388cf5288e0d5465893bb1d9a3d347298b7726c24be49f5933d240931c66388e53277733d46588e891d9a4eea638ccf518fa51246388cd919ea4d1c71a9183196e003458b8e011d5643fc67c89bf13863d8c67a93dd19623b329eece35230632dc700819b137e4f7460c89c3226e372c9648cf527c6491c74c941b18623064660925d16f61f149614e999d763a229a3d2f919623b32638ccb11ebd33d667a8e9518e133d66388cf51d9a4d1c7a68e9918e233d49a38f4d1d9a371c977932d25923adc97d8e5326221f1449f8c9913864f8a74cc8f3248d32663d88bad157a4b0c5d084dca5f733d47668c71268e3d344e192fb27c54cb66388cf5268e0d547a6504da88e362c0cd8f3698e3371c56b8cf51d9a31c4826941b198230649968e5324ba2dec64c532d99ea3b3498a8be3175a511c9a38f4d25de3adc98884bd127e13740838dd7157a0e6c9f1932d1b26148474c873723064b245a7940ca09b33045b08b67209a385c8968b6d1ca5326667a8ecd262a2f8c5d68c7125de3adc64c94472836330460c8c171c0e4cc467a8ecd262a2f8c5d694471d6e36b48c193ff09ba3c749f19357158638d47299311097a50329abc72f1bae36b467a93471e9a3b3475b944728364d5c6d8864b1c6a4be47298d8b265a148474c5331a58e4cc426e893f0da62964048864f26224284842910f1ca644dc92e8b7d08da09e474891d111b61cdc83e93e30b463c2c31d8e651196101454390dea3a332645d68cf51d9a4c545f18c1725de381c963933109ba1b4c8508a59210a506c6388c1919823adc49f93111ca649745be82791d2211b490291370122443c9a38f4d01c24f8c2d18f0b0c7639942028a8723a2445c465907ca66333d49a38f4d1d9a2af407093e2a81b503499853ff9b5a460c5ba8c99283624fc3698a590c9e44748e490a1210a434c82193ff16fa3a4413c51d199ea3b348e88cb91eb640641128641283631c460c8cc124ba2df460b92ef1c0e4b1c5d69315268e3d34a238f511c8e) (ReplayFast.packedGroup 6 0x30549638dee972f3a246588deb1d354f9661c8c331cab395497b506998fa3ad4910943096b72d6c71350d997ea3bb475b4be79c4e2f8c5f38cb11c89410e73a9447226a30ec61c8df128e5332e8e792d719963a14928cc3b187251ca967ce2717d6448c91a8ded1cc2135c1a08c951b3e4b3a71bd1cf28ee4b5c71b52a79c4e31fc65892a6a3f3058475d8eb723f23a4c74451f99c4e31f40b085731d763adc8fc8f67116e3d8c788811f175247247b684391cce39b43208ec724a239ec89180911efa45d46968d3b208631f45d491f9023e3d9c45b91751efa34ec69681611d763adc5fa8eed0ae63d8c7888d9f23923db421c8e671cda19047639251224602444e0909921b22d7c5ba8b871706136c744843320d2376c9f28dd710c62e5c5ed8202a087410c13a8469224a481c6eb8e890866218c5f18bdf1c8a2bd46798e751c2244d475a8df1224e0d547b8520798fa389c0b08ebb1d6e47e45fa8eed1cf6410c13a912508d2367c89191c91eda10e47338e6d0c823b1c729913724a2481c61d8c39264641f498c8b30a64731f461c8c3b02c23aec89183411f8e35543cd520796e6511c97b924f1ee20d049039362a7cb394c89b8fc90f363aac9f290c51c2e31c49b18f70a18b31f494353e59ca644dc83e92d7199d47e60b08ebb1d1205848e489c11dba47e46008bfb17523adc7b388b702b635149f28c7d1c4e3d9c45b81611d7647244e08edd23f22fec8e68c01224649448628f6d0872399c73686411d8e4c8c5d48eb71d7a394c89b8e7b01222d7c4bf8b9b1c12136c89290b118fa39b4320912306822e7c6eb8ad710c542c683e92d7199d4f968218b7d16fe45d49f28d1d21612e7e5cf8f7120c64b5c9d750639d8e391c73a8e2926c60494755879b1e412e7e63e8ec71ca637c492e91351c8e38a40928f21250e1e6a8fccba902c23aec8e489c11dba3adc7b388b7223247e4821897f17ee3a247498be120c147e60b08ebb2392270476e91f902c23aec75b8b9f20c63a4c74451f99d12058475b8f67116e43647498be123f24f92a3fd47f2269418e7b388b702c23aec8e489c11dba2ea45fb90d920c62f847444bf79a422fdc8b74b9f82c22de45b091c913823b748078d450eae0e241ff8ef1173e349c5fe8f6a973f43645cf815aa6472ea40b091c913823b7475b8f67116e15cc86c815b1a8a451478891cd1a7a35249918ef122de2e148218b7916fa2e7e84a8b9f20c5410e63e81611d7647247b684391cce39b43208ec71ca6403c4e0912b16e147e66909062a18b31f40b08ebb2392270476e900f1eda10e473391190cfa3d9c45b90c51a7647e48218d2917ee2ffc8bb91791732412c73686411d8e394c8958b7117164042821c1612392270476e90431a0634ec7b388b702b627046a2948726ba3bc45fd9095173a413a821cc7d02c2403c75d91c91eda10e473391231ece22dc88c8f95208544ae75d9123225547e663e8161201e3aec8e48f6d0872399c891911912ce2954821d04323f22cd2895cb67225549460b09251201f31f475d91c91eda10e473391231bfe3a82928c1611d76472469c8f67116e27049288bef1efa403c744525182c23aec8e48d39175e3d9c45b91191382494459a8d7702c23aec8e489c12776403c74453bba4a22cd40b093bb1a722ebc5c891c91ece22dc0ad8d4522ee47345bc91b9212a2ff47b54d77a08625fc8b7900f1d1151de61d8c3928ed49460b093bb1a722ebc7b388b724a235dc0b08ebb239227048078e889aef45dc5bc8b611ece22dc8e68d39172205848e4815b1a8a46e484a8bfd1ed5494663e81611d76448c8e48f6d0872399c73686411d8e394c69c8baf1ece22dc4e091cf12fe45bc8078e88a257473c59a4b5b9cf64a9a5f7cc971d7a3ada976c08f25d94b8e5f68bef25c547d673091f51ed9342e4158d0b1da531ee7138c7b1c8a390c6f58e7a986f2d945b58c36a6d73bac7144f6b975236ec7b552639696498a7a5cdbb1e954766613846523b1443647b8925221948c65f692309ec32eb47b053d5969a4f52a4ecba929394d8e6c893629dff33b477f4b6f96de47b49b54ef196b63bc2610cc2f18fa372268acc2d1a293f366168fcc9b8730846e14b5d97822d72658ccb10ca939ee73d86549d0f44ac7434d8797c6201451a846d157a2eb421290cd15ae1372650ca7719414e965d593a4a57f2ea495f4b2d870e2cb2957cd5f255d4b8617992e0a87f35a4a1f531790fe4c5a9f4c6ed27d14d665d69358a57b02dc95e5245975a4912797cbab1e5d4f5668593d49c1b1cbc70652579772495a930cba724c145f65d6917ca75b361c9d653f797d24fda9cec58b27394f2e4bb93caa6eb0fbc9ba4cd99a7e2f5291dcbe1247548f66c4923ca39b2ea48e6545f9696517a9c7cb55271d471666c91c4a3cb47949284cd999b22cd28a7cea1229d4b5e75092d6a7d7372c9f58f409af33d143208ec71bde30545d38bab1cea4b1c80b8dcaa45f3afc9178e3a9e47314c6cd90f518aa3c8c6288c7f21fa0d046ca85151862325c7ec8fe31aba42ec80491031af235dc7e380070b4e39748368fe118f2368c6b08f231b2a018c62583650cb232947c490070b4e198c8358dfb291d42ee1be90069b3731f41a08d9500c614546188c391876325c47682dd13261cd4312879b1fb23f8c63c8d6127b6))) (q (ReplayFast.packedGroup 6 0x448c96b92871ab60034a278c7d24363aec8918b990872399c73686411d8e4e048218c3125b2391c71692d71ab6334489390191ca644dc807921920f9486e7138c7d1d76448c5cc84391cce39b43208ec72702410c71692d71ab630c496c8e47186a30cc8768013250e003447686851ca62dcc6658cd1224e309c80c8bfd226e372c80791c91d02486c63e8ebb224630d46198eb90e0a4a1c006944f1aad486e90d946b20fa1d74805941d172651a47648dab1dfe38a44e089cf160a0734853521b986236346af8b9324354e0663e8b990872399c75d91231c5a4b5c6ad9287001a362c7874e2d98fa3aec5cc84391cce39b43208ec7224638b482193810f3a515c61a8c3320dd515ea2b8b990872399c6689127269e14dc7405457a6f2389c9fc8b990872399c66891271d76515c9a78e81203239ec80791c91b8e15ac4e18e891d92449444b908b0c9e1c5c6778ee919421d42845cc7d27f22ea475d8b990872399c73686411d8e394c89190d321b63c345cd8b4d19954b1e6498da922713d0e63e8ebb22462e6421c8e671cda19047638e53226e493c83e92509c5b47e4716538198fa33445cc84391cce4d3c74091271d76448c73686411d8e394c89b8dcb291e4a849c08c3518662dcc61892d71e862cc480d8ccb25b2055445b8e472136442c29b8e29258e4fe48458ac3251641f27a1cc7d1d763adc7448e9322464b5c6f891351c8e2e6421c8e671cda19047638e5316e6332c4bf8c35186641bc3ce8ba9239a45bc7148d392542410a9c0cc7d173210e47338cd1224e515c9a78e81291e4a8475d8e6d0c823b1c7299123270230ec61c8b7524a2406c6658df1226a14dc72393791c5234c41ff91cd069e14bc63e8e271e862d349fc8cd1173210e4733934f1d022ea46a291271d76448c73686411d8e394c5fe91371b9639ec75b900f0ae63fe444685fd1dfe34446848d011ede45b45e68c011c8a3cd46f2538198fa4b64723938119a22e6421c8e67269e3a04a47912720323aec73686411d8e394c75b91230ae62d6c64986bf227234bc6ba8da11b522e748ab904f1e21422ea478ebb22ae35d47528b5a9e6b36947525381973210e47338cd1224e4d3c7408537217e4fe463e8b990872399c6689127269e3a0475d948f0a6e42fc8918d7725424064736864127022d345af8de11c8e38a4a43834f1e863cd29c0cc7d173210e47338cd1224e4d3c7408537217e3aec8918e6d0c823b1c7298bfd19963a2463e8ba912fe3aec75b8e9322ea0d3c7a1815521322b5c8918b990872399c73686411d8e394c89b8dcb201e04dc9c093831dfe2e542028202a77731f49dd52d99d76448c89a91e51be24b5a9fccc7d1d762e6421c8e671cda19047638e532246136c2348ccaa17f31f475d91231aee2e6421c8e671cda19047638e531ee2481c9f28c35217d523e75d92e180522d6a9a7cc7d17522e6421c8e671d76448c73686411d8e394c9a792e126f2523c66584db27f20d3c7a192d9071a3a229fcc4db28ae2e6aa47cc7d1d76448c5cc84391cce39b43208ec71ca62ff49a792e126f22ea45a68469291e4fe48458adf1b8e3ea29fccc7d1d762e6421c8e671cda19049a792e126f211a48918ec71ca62ff45d4948f169a44dc6e58eb7201e3bfc2fe8ff927f23a4c744508b9a1211a45a68eb721163d1c920908f27f22fec9699180a7f32b7c3a88ba91a8a47248bb917526ca4fe2a47cc7d069e3d0c2978b4d1d76448c5cc84391cce39b43208ec71ca644dc6e5900f24823fe42fe8efea8af3aec75b8e931d114de663e8ebb22462e6421c8e671cda19047638e53226e372c7b8920727ca4c1e61d92c716614b867138b990872399c66891271d7639ec74492e106aa4492970cc7d157a3aec75b8e9317522e6421c8e671cda19047638e53224647242b78e5d0da62964327911d21b60c2c9709473199609d40639306a5c331f486d8ebb1d6e3a4c5d48b990872399c73686411d8e394c89191c925c2332c67b82751a42347c8ba8f79023e2e849bc547385e62e6a70ec33b1e61334663e8ebb2246334470e945728e54d3e75d8e8918fa3aec8918b990872399c73686411d8e394c5b98ccb186a2cc461991371b963adc749934f1d6e3a4ca478c7d1c4e371c5cc84391cce3aec8918edb224e406473686411d8e394c5b98ccb186a2cc461991371b9639ec8078155069e42848518f431dd2334c96383550eba46e4892548f98fa2e6421c8e671d76448c76d9127184e39b43208ec71ca62dcc665897f186a30cc837879d21da004c5d4913722de3e5469c91791e7a410a9a7d2c709b64d3c1c68cd29cbb2b5c71251b9a7d23b22669cc7d1d76448c5cc84391cce39b43208ec71ca62dcc665813709b6334a9ddcc35186642fa6bbcc7d187630e485f504f999a2b0c17f924e973b31f42b98ebb1d6e3c445cc84391cce39b43208ec7224647e48a28d3d1e763a2c82185392542436c8e68e2897172234886905497333aec8e48f6ca49323c48b150439cea44d46f8904325ae4eba8e2d13720fa41ec8e29477249145e66678f6ba0fa4b5a5fecb6116ce332a737cc7d1f024a0c6388f6d1cde1902871cc9716b63bcc8718e60a1631db45ad8c971de637a475d893f17c6375c6e38f609c8737ac5e28e429c1331f473653239aba31546289102a40f3dc497b924d1bdf) (q (ReplayFast.packedGroup 6 0x3bb45cc84391cce33448938e6d0c823b1c89191192086362c5f28d470da6296463e8e270ae63aec75b8f571bca39ec7249125173210e47338cd1224e448c73686411d8e3a2480790a11dd2428c1f78be1289e486c7a18e2d2032394c8e49091018e332c92e8b7527d2432c3ae8ec89a8f389c2b98ebb1d6e3d5c6f28e7b1c92449474483ef17c22eb49c08ad710c52f967138c691d7639ec6978d4f1c8a324c62e9288a13b0fbc5f08bad01222b5c431511998fa389c75d8e7b1c9244942b98eb71eae37949c0944f24363d0c5cc84391cce334480c91231cda19047638e5317fa2e445d38e031382056c7b39119213a2f946a8867d211234fc5c88d471a0e229c0898fbb212a2d748d58b151fe52f966668be51c4e31f45cc84391cce33448938c931ad251ac7138c7d1d76448c5cc84391cce39b43208ec71ca62ff4a27921b1e864e047019119138a056c84489c1213a34fc5c88e7b1c9244942b98eb71eae37946a38cd1224e40649638c93253e33346838d51114e044c9188fbb212a36f45ae91ab2282070c6d08fb91e214b1e75d8b5aa8d7003475d91231cda1904a27921b1e864e047019119138a2704a358c251cf6392489285731d6e3d5c6f28c6900f236a4963913b1aee430496c8c1f1c8e3ae47198d8f1b063c447148af121352f967228e891a9e2f9468980912102351c1f785c910c642442b78321114e415c59d91849c9331f475d921b173210e47338cd1224e448c73686411d8e392463e8e1d1d763adc7ab8eed0aca513c90d8f4318d238b45cc84391cce33448938e6d0c823b1c72991232392362c784800d0f123aac94d915525ee2d6c33c931921953926821835528d54c666128e569c3b387463e8ebb1d6e3d5c2b98de52702513c90d8f43173210e47338cd1224639b43208ec71ece444c70190432452523c7888e811a86352423793191fe138760488c7d1d763adc7ab8eed0aca15cc6f29381289e486c7a18e2d173210e47338cd1224e406473686411d8e394c89191c91c3a486c5cc84391cce3344893835528d538768218d8b1e121e2494d92f71d12432c5f092daa6331dac7444f5798fa389c9c0944f24363d0c5cc84391cce33448938ebb224639b43208ec71cf62fbc7ab9043174e51ac7018f67223202444e2931918fa389c75d9123173210e47338e6d0c823b1ca27921b1e864e047ab90431c0644644e28bef1cf63adc2b98d8f1e22387463e8b990872399c668912724363aec8918e6d0c823b1c7ab904306aa51aa70ed1250126282c70e5319a63239241aa9124a63331f47138ebb22462e6421c8e671cda1904763944f24363d0c9c08f572086380c7b3809113822e9c6689127192a2fbc73d8eb7239215cc98c8e451f161e24744843317be218c9ec867b224a43547884e499d763924744843317be44fa724ce271d7639ec75b85731c8a185c7248b990872399c75d8eb70eda34947444e499e22282c724513f8af6218a724c0931c91380e69f8ba722e54c6663e8b990872399c668912724363aec8918e6d0c823b1c7ab904328d6309464a944f18d2394c6b48da5263231a461c8e231c054c6697b8c5d1c664c645988c1f227e0a347844d259d0215bc6924e339ad231a47339127185230b48158e570aea3cda62ecd6918b951ae63e944f1e8638b45cc84391cce33448938ebb224639b43208ec71ca62ff489b8dcb201e47249bc946b16ea332c71992b11dfd3d5e63e8b990872399c6689127192a513c90d8f4318d238b475d8e6d0c823b1c72991232392359c6c58f5716b636947bf8ebb19a2513c90d8f4327022e6421c8e6717de3adc2b99229291e3a247888e81067619ec2378f31138a44746e38e5c9eff455495091570cf244fc60d8c251efe31f461c929b20362a3c7528d58a27f395c814913f1f9a01e48a4902a9eaf31f46c58d67173210e47338cd1224e3254a27921b1e8631a47168ebb1cda19047638e53224647243ce8eab2536003497b90cb184a41cc2ba9164a7032e6421c8e6719a2449c75d8eb7270231f46eb8cd11d762e6421c8e671cda19047638eb7224615cc7ab90431b163a2455e872f1d023c44944878920ca2d6a9c0ceed270236945ad53819d762d6c63e8b990872399c6689127192a375ca27921b1e8638b475d8e6d0c823b1c729912323923a2455e8e810d7e44e46bb85371efd3d5e75d803f1d113dfe97b90caa0cb324c6d09064a4533aec57a8b5a98bb1e247118edd985230b483a509ba13634dc8e4803709463f4468c8d491f1a3b7290dcf8318fa3aec8918cb725b2391c6c68c69289e33445cc84391cce00343c48b17077a3aac8788cf92436306c62e9229216e30a46158c2d20ea3dfc7f08dcf11423a047ab8b5b18fa34bc5cc84391cce39b43208ebb1d6e15cc6d08da519123c446f292a1082638a42518d371f72271488e8fdd1d11486e00687891b1a31a45cc84391cce3344893921b185230b49c08dc31ad2324c83a8c8d21f5370e75d8b5aa1df2f7c6a588631fa2444c04850fba1f643bc11986a51b854e067138cd1173210e4733921b185230b475d944f224e39ec9c0878920da36346348d69287e41d46d2833922f54e067228ebb178e2d6a90dcc7d001a3aec8918c69173210e47338cd1224e355460f8e5716b532de63e929b0f1232daa27cc7d1c5a2e6421c8e671d76) (ReplayFast.packedGroup 6 0x2e6421c8e671cda19047638e532246442c79083412389392675d9123226a37c492850d38a2a11a452a8b731b763aec8918b990872399c73686411d8e394c89b90d31c8e384475a8e491d76448c1a088d31ff64de2724ce4920fa3a040708f70a1a73aec89191351be249427fdd29b032a3fec1a88f769ff71cfc7fd4de188d229545b98b5f1d763adc89185731a7a34e47888de11d762ea47168bef1d122f8c2198dc7020d37867768b93226a37846f8925097273aec5cc84391cce39b43208ec71ca6448c7238e751c5248a40928b930f363aac885920726c6493a5c9cebb173210e47338e6d0c823b1c72991231e420d048e2510b987230ec6aa879aa7ef2ea475b8e2d0ae645dc8ba93f7023e2fbc6f250ef9c5a472454b940584ea501272eceb71c5a201455e8e931cb92dc66c992849993363c9444d4b882638b475d8e8917c6303404891131a96383259acf13291130365d68c0c9a973aec73d86d7224a43642098dc1175a352c6a08d3d1a6e2cd49f450ab919e42aa6a5cebb22e63a227b5cb990872399c75d912323ce356c7b5509b983e306c8814e499b823aec5cc84391cce39b4891907b291244d47248f129e97369c4b191b6a2e73aec5f78e2d173210e47338e6d0c823b1c73d8eb7224615cc5f1843322e63d2c7dd8f110cf6218c04891131c4e449484d8d4b19923aec5f785731d6e3eec788909b1cf6389c8928e2d17c610cc33d88630122444c7a58b990872399c736864116e22d7c19d90ef1fa239146a68c91199a258c88591e71c523f4469791b70f122e4a885cebb2246391c89a8de11be249425b8cbef0ae63adc7dd8f111c4e38b45f184330cf6218c3698b990872399c73686411d8e394c80791c922562dc4537833b2215332680c8cd09a9738348218b359c5a2f8c75d8bef086619ec431864f0da62e6421c8e671cda448c5c68b351c5a2f8c5f784330cf6218c52c8b990872399c6a58e8119a12cd671e91e71e26356c7408e471c762cd423784e91b0a3dc4a448ccd11b64f6c66481949a9738b475d8b99087239ec2748ccd1b4e258c6a58e45192246dc3c493889a97352c0ea8d12966b38b44028b3521a62d3c78a914f0b46495a5c6cebb22464064834509b9c5a2f8c219867b10c60244889909b0da5442e6e08bef0cf638b45f188630122444c888910b223a3cc47e88f7b20ce353422f8b8d170e40447fe4e279c5a2f8c5f784330ae63adc7dd8f110cf6218c3698b990872399c73686411d8e394c80791c91c4e38b433a8bef0ae63adc7dd8f110cf62f8c21988630122444c693911d061629643698f4b22e62e6421c8e671cda19047638bbb16aa2a5ca3b8e471cea38448f38eb51b164064604908f0676383419786d71c2a3a046dc948f212a1e2479b547796be3aec89191351bc237c4a3b4e27a2562dc453786c906763852604cf7b16f230247d54d279a4e0cec7e84fbba2e63aec5f78e2d17c63d2c7748d9f22462e6421c8e671cda19047638e53226e372c8078fbb22e62fbc7168be31e964e046cf8ebb17de448c7138d9317ca3f1c973901920d13eee9f492291f763f1c7e48dcf10e23ecc8348bfd20323a0477f8f93100a15247b08f571f6d3fc680791c9020a3fc27d9cd9f24523eec7e38dcf17de38b45f18b990872399c6688e81100a168c7b08091221e3eca7ddc0071da2169c75d8b990872399c8918cc91c8e4e248f353e99d762e6421c8e671cda1904763912320853ba65cc84391cce363c6c9909da3ce33ca7f8c08f16e12f966c98b990872399c75d91230f36001c2d38eab1da2332472391e7268a0f9c8b252e79c5a2f8c5cc84391d7639ec6e785210c221d148928ccd1f2615ec33a93590a3e03f488e92e69c4f3aec8918b990872399c73686411d8e410a9c0cebb2701495e8698e2d16a6403c8e4945124ae2dc45bc90dca19736546cf8fc7000e3b447c14f4b823e3d2a63ecc7d219537fe63e8dfea5a331f49684d5b98fa356a8f3cc7d23cd521663e9484a28731f48a1529b98fa4a6a6e4cc7d185e3722943cc7d250d3bee77d8e26a1db31f48764eb998fa3ae27c7cc7d1f1d44968928e26a46b48d47134e6d98fa39b2816cc7d205941de63e9076a20b31f48824c8598fa321280dcc7d203539167228e269aab31f46aa4f7598fa3dd2837cc7d20dd3ad663e8eb49c7b31f471e4eb39c5a2e6421c870f02923aca8b9ce2d17c62fbc21991731b8e13727b5ce4724a24b628b9c0911ece45ca7a1cf6b1e85446664a91b69c07066c8b1521b9a2a41d29c0c76d16b5428669c8f589c9331f45cc84391cce39b43208ec71cea39248504f57a19a016a778ca43227951fea3f907aa92f325435f9496a12b389c75d8bef173210e473d90951a5e35346a58ccd1c8a290c648913ca12b42547e88a931de1392663e8b990872399c73686411d8e391c73a8e110bee3a0475a50a1a3f234e48b9544f8e5e3c42716cc7d173210e47338ebb224638b4a2790a118fa389c75d8e7b1c9244942b98eb71eae37949c0944f24363d0c8918b990872399c73686411d8e380c71391191d7639ec72491251d6e3d5c77685731bca4e04a27921b1e862e6421c8e6719a2449c6c5922917ca3c446a18af101263fc4889909d1d11380e8218e031ece427474450a1a3ce356c7238d47a4a2479288ccc7d1d7615cc75b8f571bca))))) (q (q (q (ReplayFast.packedGroup 6 0x4b641968e47040606fc5a08b45160a410c8298e291fe2205c8e991c51f624c32825ce2d0cea2f8c8e4904b212e4d6488e830b0c9e15cc75b8de5210a420c8408bad2256403c5e28bdb21262d549c78e2d201e44ac8e48bdb21262d545b98bbb0cea2f8c825909726b2193c2b98eb71bca2eb4749808f284e4384807912b23922f6c8498e2d16aa19d45f1904b212e4d643698433210a420c5c8937917b221640958e14a6f33a4474a82789723403c89591c917b6424c0478e2d0cea2f8c825909726b2447436990a3175a10cca3a864f0ae63adc6f290831d262e4474888591b8a17cc833833b0d262f448b98f6920092e467168be30cea4214807912b23922f6c8498b551d2a09e2870d0e1172234749bc944f1c4d4e3e9c78f791f56347c68488591c4e3a4455e91870aad2f6e716867517c64724825909726b2447418586d321464264219908521062eb48078a6f0d923eac8338b8317b62f646e282031d223a545ca8278a09738b433a8bad17c62b5c083911d0616412c7d68dcf1c5a19d45f18bad21222b5c083911d061615cc75d8eb71a923c446978bf31dda3a4c8918b991f5a3acc1ca90691ed640646fa8f929d6738b433a8be3175a42446a78ad7020e4474185809122221b4c6a88d492106403c7598fad214644ac65782ed06c63eac7f88ffe9d673a4474a8eb2a0972eb47168be3212234848e4867515ae51d48258e2d0cea2f8c5d690911a9e2b5c083911d06161b4c85190cd1d7639ec72285731d6e35247888d511a5e34a45f990831d2644ac5cc8439201e47246eb803f157a2f4c7748dd521264af47488eb319263eb46e78fc70f36169ca3f9140a0973d6408390cd0ae63adc6a48f111a523a4c895900f21262dcc5aa904b011e509c9bc5489a70248a47408cf31d6a38429bccebb173210e47338e6d0c823b1c7299123238a3dac821937924524e246fb93629eb3162c7ac4fad9f5a2e1c7de4eb3a10a420413c91d516a6461a6eacee91d7639ec7228dd5210a420c5cc84391c5a403c5b98b552096023c7598e91291210e46e78fbd12be3a1c3a289eb24e152267e3879b000e169c7688dfb20da522475d8b990872399c73691231c5a4a7c8a9846d1b7a3f9c6b08f0f16695226666901919a13ace75d8e7b1c8a42148409123173210e47338e6d1c5a09e42ab8c931b7a461c8a0800d0f363f1c75994891f163c4a743ce871f26184474e4e939d763adc7168ba91d264b4c72e834f223a3a2456b8f029cbb3adc74992d31cba44ac80791c928e643bc849547fa0ca01e49384e939d7639ec8928e891d6e3a4ca3f4f439d762e6421c8e671cda1904763912320864b447a14b5d9d76448c8349019173210e47338e6d0c823b1c7298e2d1b9e0d043d591c5199a341c7774ed3a50e0bbc8d1512b973210e47338e6d0c823b1c7298b612255421e84390891da615dc5ae9012a8ff39745d48b990872399c73686411d8e394c75b8e2d201e47242b98be328fe193c88e90db228a2ea48fc8ebb22462e6421c8e671cda19047638d4527e6410a8a2cf11228a3d8c4bf90971a92418434d912b21253516a3f864f21b638b45f18e5d175235148318d1116a63dbc6f081a327f2434c8454de19c5a2d4c668901924522e6421c8e671bc23a042d192d11e86341486e506399a240649148d931c5a2f8c72e8ba91d762e6421c8e671cda19047638e531d6e448c2b990631bc23a0455e90bf19a22e6421c8e671cba38b45f190192452418c6f08e81157a36d4a3f864f21b647345d48ebb1cda19047638e531d6e448c5f98eed17ee3aec75b8bf31dda334480c9123173210e47338e6d0c823b1c7298bfd245236d48e68e5d226e38b480791c90d3612ac8498ccd1f2a1eac5cf917897ef42446908bf7209236e44bf8e3716e629547248b9323c942fe6f28fbb1a7642fc8e250d38be645d27a1cebb22462e6421c8e671cda19047638e53226e3d0a968d2291b2642fea23879b000e3aac9b190bea8ff38b45f18ba915ae371c0834de1a7ee37829f9cd39007e462a831d00f1d76448c5cc84391cce39b43208ec71ca644dc6e58bfd1dfe2ea475b8e2d169e068c9fc85fd20c62f8c9f950638f723c329fbcb9908723adc71685731a5e368c6cf8ccd1bca12ac8484de19b2614847e3879b000e3aac85f873722ad39765d48ebb1d6e38b452c8e8917c63a4c72e8dd715ae218a72ec52f1d763adc7448e93239a296472e8de127ee448c5cc84391cce39b43208ec71ca644dc73d906316ea3e54a398b9b09b651fc8929179173210e47338ebb2246511c3cd90c525a23a045cc84391cce39b43208ec71ca6038490350639d762e6421c8e671cda19047638e5327ee448c71b544786823aec7e38da116b5378675d8b990872399c73686411d8e394c9fb852f1752448c8a2897f1c6d51fe5cc84391cce39b43208ebb224636546c4947ea28b3adc2b98f11228a4e7a9fbcebb1d6e4fdc7498e88a7ef2dcc52c852f175247e475d8b990872399c73686411d8e394c73d8eb7224615cc8e690ef224a4fdc52a84691bc245bc7be8db917de3af46f2944717523aec75b85731c923c447ee8e88a88f4794903924f288e3aec7ee8e88a88f3c441a09447173210e47338e6d0c8236d49149062a88f2f54a234e4994aa2e6421c8e671cda19047248e471c52434c91481251d76) (q (ReplayFast.packedGroup 6 0x472484b8be51e2239ec82591251fd64362a08c4ab28213fae88b8feaa21f2fec7168be3175a472475d9085212e10cc4318091221e3d9c2b98eb71bca2f947888e7b2096449486c8ebd245239649f45085a1b215cc75d8eb717ca3c446c78e7b209644945fd9085210642245d68e2d17c6403c5f98eed212234846978d5117fe353c7228ad710c61b4c0488f67221e3d64a44880516a642ac6498b5d0aae3a4431d8cdea1573adc5f98eed1c5a42ac23650919d763adc5f98eed0ae62f947888e7b2096449486c8bfb1c5a2f8c5cc8439224642446e884ab22e6344c0ea906924e2406466493f7194d45ce8b980911ece1b4c75d8eb717e63bb486c857317ca3c446c78e7b209644948448ad71b8e44ac8c690ab1d7639ec82591250ae63adc5f28f1101223d9c8c68b53221e42148418e2d17c6403c74a86511d2218ec66f512b8ae63aec75b8be51e2239ec7228da11c5a2f8c5fd9091095637445f98eed21b2363c8259125173210e49388ca7251152266c78b99087249c4a448fc723aa001a8c6c58b2319329e6c78b171c0239a44df8f89194e3f8a8b9cbfb175a38b45f18ad710c52f965fd8e2d17c6491475d8e7b2096449486c8c6917f62eb47168be3173210e475b857317ca3aec73d904b224a43645d68b990872399c73686411d8e3adc891857322e637448958eb71c5a403c8e48bf309561a6c77690931e8602448898ebb1cf6412c8928bfb173210e48518dcf1e622e34666828101863e4a8b9cde522e634846a090431ba238b45f18b9908723aec73d93890f122e346e291b71e9636946668e4505ca344a5f2cbe51bca45cc6908d2d1a3e3da49c48789171a37147a58ccd210e2c6488e8e449ed33aec5cc84391cce39b43208ec722463504821511d9b4a31725f2cd492121371675d8c9116b5428e75d8b990872399c73686411d8e448c82186d321463aec73d904b224a43645cc8439271238044df8fe31ba626841168dc715ae2e347c98ec906c637127a1c0911ece3cea86cce931ed547966af91e49cc72e6421c8e671bae2af47318fc69f772eb47498d2d1dd200fc7dd4bfb9d7639ec82591251d262e6421c8e671d6e15cc5fd90d90cf63c446cf8f431bae00fc55e8ee9288e479c71e8cf31d0214845f28fc69e8715cc75d8eb717f619ec7888c0521b239ec8259125175a38b45f18f43100a13740488f67221e447475e92291ed24fa27a1cbfb21b22eb48b985731d763adc33d8f111cf6412c8928e931e85511e7498ee91b3e2e6421c8e671d76448c88b8fc70a423a0483452299c5a20145d691731a5a367c75d9123173210e47338e6d0c823b1c7299229288e3f1c3d59069238a406498f8ccc9d7b43645d691731a5a3af288ece931ed53faea4490d9175a45cc6968d9f173210e47338ebb22463f1c2908e8120d1445e0038ed120893d0e6968b990872399c75d91231e863a048344f439b3e38b485885211f8e3dac75ec0071da23e2a5fdcbfb23923aec84b8eb71d7a39ec82591251d262f147228f43007e3aec75b8ebd1cf6412c8928e932392425c5fd8bc51c8a3d0c56b8bad1c5a2f8c8be8f670122371c26e51d59da233227a1c5731d6e1dac7888da11dd252245cc84391cce3aec89190691ed63a04664852127b952265cc84391cce5222938c5210f5649c25fdc5731d763adc8e490970ed63c445fd8ebd1cf6412c8928bad1c5a3a4c4028abd15ae3c7436980911ece443c7a18bad1c5a2b5c78e80911ece1b4c55e8805209647542c5918ca3ab34b488785731d763adc7888e7b23aa44927a1cf591dd247526e2c0b71b892d766d08ebb173210e47338e6d0c823b1c8918dbd16ba410c914920896a744ac75d9123173210e47338e6d0c823b1c72991371b9638b480791c916aa2d4c5a790931dfe3d0c0e6832d119e101488b51d5a10a420c8448e2d201e3a5485591d51d2218ec66f50ab9d2644ac75d9123173210e47338e6d0c823b1c72991371b9639ec716900f03aa168c7228eff16ba36847b59043215633249148ddb162e39a47f5504ba392412c2bd83ef212d412e7168675175a2f8c8958eb7201e47242b9904b0e162a5c6f2909721264d642198a6f0d92193c88e947520ce0c2c8888abd22e64b646a58e930d263da48025111975a38b433a904b23921c2c84b900f22562a5c849843317c64d64364911d14de419c18585731d6e379488881051f8a389c807912b239238b454b9093020a2eb433a870b212e10cc5f193590da6024488790991a3a346c3968f6f111a414a713cbd11c4d44465d68e2d0cea403c89591c920962a5c8498be31d761c2c84b93590c9e10cc3698091221e4264364911d14de419c6ed830b222215cc75b8de50a3e3a4c8918b990872399c73686411d8e394c89b8cd120323a046668da71ed645e46c689a9172a45cc68e8d1b1ede3e7c2b98eb71c5a412c3858de52392425c33a8be326b2147c5cc8439199a3a4c7b580912226205c7ff89a92702432a7ffce0d1e213e7e4468e2d0cea2eb47cf8fc502c63ffc3978a7522e53e7e06b81f91f3d463655e8bad23194b660828a5b1f892e567498ebb173210e47338e6d0c823b1c75b91230ae6375c01f872f20863c445f28feaa13342645378b751d2644ac75d9123173210e47338e6d0c823b1c72991371b9638b48078b9516a6137c8348eff1ed6) (ReplayFast.packedGroup 6 0x95c8f68df1225e4c5c95b4d7d9d6a38f4a438e3aa753405c8918c971bda452c75d91ed182a304480e93af1b364c1483e4d83a2961d4c91e534d9b064d328b1cc6918a231548ec8c27220600348b1902ea32f31a46288c55184e21748819197001a4ea28ddd1bb228d39e65d591231d761f143f28e789a931a6c6a48d7ca5bf233c202905aa2431b448905383969e4e0aa03cb4f22463aec3e282931f4d4b0e5a692c2a297448c7308c7f254e452c8719406a297448c73092a71d7624fc8a591231cc24a9c3978ebb127e3bcc64b8de90866371c712514b9fba37b2596cd8f18d230546288c1118aa31fc0068789162e0ef47008ed120da41c487289bf033647846cf8da32062402463c8b2d0a2a440c7f1914b11ce14cc96f51e1962e39a43c48c5718a241d47e387ab1ac939be6c48d93245d50167168ab3259a50127e7ccc91b1e2c5c7348fc69f07173c7774e23a2463bcc64b8de91d7624fc5d292a70cea4d628e1d1231d762acc9668d391ef9451e8978c31275d2f9e8918ebb127e31fc5f38f61254d386659c8e5324ba385c7a290171e263862814cd67205139e65a789fd1f5146ee43091baa36f01e489e4b85970a45da6e9cd9502923f1a5c2cb8522dd43467a48b309a8f119488c5135a26a37c496b8d46a6830a349a05429990e3172758cb4f05263c52760ce2d15663e5294ace9b1d3e4a547608de8a70b391c71681611d8e4e1268ccd89024a3f2266cce2d02c22e9c66c4f8d86760f2c39280371a6e3e3468c8fd09d7330ec61c8eb89e3b30ec61c8d5497332b5c5d68b99127e3c7260fcc1f183641ca9d5ce6708724a649d591f51b1e390c6d08c691f162c5c7348fc7190e31728fad1f51d6d4eae733843927564a6475892e3045a3f642988ed122c53ac6733843927563ac45cc893f1082339c6e38ae701c232d45cb89b11fba1cbc5d684dd198e2f8c5df8b6516d62f0c7c790d12851338e6ee8b6516d6338c89682ff199d458e2b29162a8531904a148f70a7573ac473384391c864a6464893ab1cce10e47588603083a32d42008dd31c8632446d28bf3192e31a46b48b99127e21040b091b7234639e43c48dc7138603849c49163172e3cec2ba8ec11f02440c6f491471d3e30cc5e190d123854eae9d58e231f06135c1778e43192236947e78e6f172d3e0e5738cb4a757399c21c8e43192236948db87bf1fc5388e6348c391c46380a5f6cd8b268a0f9c8b24e6f9732058479d8c97127e339c7378c711de619046f48f8f130e3b027e7cd8b1f9d3ac673384391c864a647588bed1b4a324417791b7234a1e5c3df8fe3083a4eac6138c23200d2fb67588bed2532399c21c92e3198e08b47c181011fc614c42b28ed122c53e0e733843919ce3a0c7c191e09d632fb494c8e670872339c7588e8323fa3ac47418e670872390c94c8b9902c236946488fa11c8632446d28c971bba31a46b48bc921ee43e46ce8e43192236948068d8b1f9d40366ee90ff179240326ced13922823b446ce84d71bca46a48d386db11f242bc85b8dc9185230ac6168d811b0645ac7ed8fd7083a459a7d0c00d2346380c6e884d71e763e2c6738d8d1b163e04638924f0c82341c7d051fda5c6331c1168f8323c32dac5b28ddd1d6e339c67184e905fe3dd48fe91e09f9f31a462e8f8a9f432e6416a8f751f423e3a758ce670872390c6b492991b523ac45f692991cce10e45cc893f19ce325c1168cc71bda3a247e78e670872492470089bf1fb13f3e5d68ad71f9e394c8628ec69f9f2dac5b28cca9d634b8c6488963234a468c8d491a71d623b446348e031f9e35cc7f28c2f213542de6348e032137426c85b4fcf9da23e2a862c6411e3b3dd478e8f8ea4932e640b08ce724924a0c79d8f811b164a225f6ce6708722e6449f8bed1d363f746584f839f0600343c48e0120da26fc8628fd91f9d4a6673384391d6e2e646e7837911ce0a047418ce31eda398494c91ad172d4a667418e670872373c75b8ce31d364a545cc83cb25c62fcc5cb8eb719c63db474f8e611c1a37a2671cce31a0e4a627ddcb991eda331c8d68e609bcb369426b91b6a273324411091a52272135c6f252f38ade15ec71252e39d6e4b8c7b68cc725e63bca721ce4316b53c463b68e4316b52fbe7638e2d02c2391c73a94931c51521e7168ab3290d5186698821128c138b675d8e2d1d1137de6c592891bee4a126f2c9631b39412e62490730f12458a716ceb71c5a15cc5f1904b14b237945f78f111c5a37945f78be3209629647dd8dc71ec13c46788872f18193eee6f28fbb1b3e3aec5f78e7b1ed615ec8928e931cc633427b5cde517de10cc8258a59175a38b45f18dc7020d3a4e74991171ed537968258a59175a38b475d8e7b1d6e15cc6f294470ed61cbc5fd54479e22511c66891c91d6e3bb48258a59175a38b45f18e93173210e473390191d02371c5738ec90f62137401f8ee921b2001c8ea8f6aa88f449433a8ad71e71436675d90d91cc54726716904b14b22eb45f18805157a2b5c26e50d99b422d6a5fdd04b14b22eb47168be315ae218a825ce2d17c63aec73d8eb70ae6412c8928bfb21b247246eb803f157a1cbc78894471dda3794a088cd10ae63adc3978f11157a00fc7168be320324fdca4451c997f62eb47168be32392421484b843310c602447b38e59221e15cc75d8eb7210a))) (q (ReplayFast.packedGroup 6 0x37c47a28c5718a64ebc8a39453020a3b0471e8f13203233340898d071f8236bc2cf892b1fee38ea5bcc00d2296363c7c54fe59b5e24ac7fb4fe9a4d648d48918ebb15664b348644ff79f260c547fb4e4da296448c75d8d931a5633ca7f0cd611fc20d947268fe90a863f925aad14b22463aec16a8ce70872399c8f6934320fa1c3c5aa827516f238f480c8e811f0633325aacb550e16448c75d8ce708724d548238ccd1a5240649488e3ca687023c9a14d518e16448c75d8d5124764a9a935c00d229649ac6c78f8aa4d7452c891879b0ec6025416e82a511da3aec0728ce70872399c7798c5718a2320c93590b71b32325c6cf8fa11bd24ea46ca93ad068240ac7e38f891ac2375c7658c2106ca180c7ef8dc71eee36fc1818e6f1d6a40648938e81199a28d466f4e6f9bae448c75d893f0f8a339c21c8e6719fa48bc46d8def254e2f9c97e91271afa38f29d4d14b216e367c64b8d9924d630c43cd87630c4a0a9462b8c5119064ea48918ef3216e325c6f48ebb15663d147898e6f1a763df46be92a69cdf452c85b8d9f1b3249ac6188f450c8247b462b8c5120fa405c73787ab229240ac6c48d93270939be8a590b71b3e448c7798c971bd23d14789926b1b3230c475d8ab318ae31447378963229240ac6968f7d1afa4a9a737d14b224642dc7d08ce70872399c75a912720323d1478986251d7624fc7f18a73254e3b246be8cb2a7534ea4737914aa75340ac8a487ab12c63e247f18603189e49d476550b7a4d62dd4618914b22460a943428ce70872399c75d91ed1e8a30546f6902f0a2a366c85b8dcf0f56148447393a92032342c7408ccd1b06018c8b490230cde1bac76491011e26492c99e91231d76095c7a286411a0e367452a8f169b3b4ebc7a08e471bde3674714533da67a41fc92c5101a2463aec3e291ed19fa44046f792c31c314ea675a91011c7942de8a5912324d640bc6cd85151bda30c43cd86250d0a3aec49f8ce70872399c8f68f45216e3f6403193a90c4a452c891926b205e14547ec90b71b362dd41528ebb1566339c21c8e671e8a19048808eb5224e44c47238e29239a35f49535131a296366c5ba8c3122614ea68f38e3d1e2638647239019224e33f478293a917d21b449538def25b61bac6eb90231e4226248b45259a4b237ba6cec64b290d44068918e111c8e3aec559927f1b064402898d27f2751342e8918ebb05aa339c21c8e6723da40647408ccd146a3bbc6a88d0b1a0e44c27d0cd9f192a135c8d14b85a2463aec5598bb71afa2e12935cc151822448c80e914b1d762acc9358d891f4236749538bad1b7252048a5926b1b1230546089123203a3e846ce8db91de61d4c6f492a708662eb462982a518ae42bc7fb83151bb62dcc75d8ab319ce47b47c9900d1afa45bc7518d3b26794036673926b2296314c1528c571b1230546089123203a3e848578ff7062a3e4c21c9453199a36743a9902f254e367c17791a3174a32546ed900d1d761ad473391ed1be23d148f38e3d1e26391c67e922b225e2e045c3907d0b8e37bc89388fd202a480c2908e81267615247075203a296448c3cd8ebb127e339c21c8fc71bae4b6aa40d0191c7a450c6be8d3b22dd3e868a58d891b2e315c6288d5f216e40ac6cf902ea4d7403460a8c11203a339c21c8e6723da37c47a2926b22963d1432091ed1be236546c98fa129024e148974fa1a296364c7a28f13245d49ae9358c151822448c80e88ed22963aec5598f450c822ea47d084db254e35f48e68b851c52492c69c8e47068233cc80b92031b96236c6f7526ba3ce38f47898e4719fa44bc9358b8717022e0c67e85c71bde406467384391cce448c75d83551b8e038412891271d023b2499d92bb1c1d49ae935919311da452c1a0920311b648ba8c9cdef175647b46f88e47225e2e0c8918e3b182a304480e8d972296189447686851d76058467384391cce315c62885c71dd649ac67983411abe480c7f0902b1586464c6cf8e81205e501c1168fd9224d514e6cb914b18ae3144a294fa1a2463aec55991ed1be23d14320912f1c8e38a48e692a71afb448c7798207120247c2a40d1231e8a190475d8ab323da3e5483e9385202d40368a5900d1a5a36246c99480a01b3054608901d1b2e452c31288ed0d0a339c21c8e6718ae314480683411abe480c8158fe11b3e40bc85b91931afa339c21c8e671e8a19047d091231d761f148f68df11c8e405c8978dcb2906236c9c18dee9afb08b47ec91271af940368918ebb0e4a095c8f68df11e8a40347239017225e41f47608f13202247b46f8900d1c8e44bc80b907d1d8238f480c8c151822448c80e8d97054a452c75d825719ce10e462b8c5118a636743a9902f1b3e40ac6b18ccd215e3fdc18a8f9311fa24ac7a950119c7634d42cf9317202152068918ebb156647b46f88f450c8248bc9c28f13225e2ea4a4050b7854a360aa41d1231d762acc7a2922f19e6520c78950afa29636743a9902f1b3e1e6c3428047232a239c7c44d9d854a1a148a58c5718a63672806c2a50d0a452c67384391cce3d143208c5718a6479ca438ba91c5236748918ebb15663bcc6dc91750ea637a448092a69b3b330c6708315232943e68a591231d762acc7798f450c82521c5d492cd1c5245d46dc811f247a37a287bce7924693e86714948723cd47f68918ebb0e4a) (q (ReplayFast.packedGroup 6 0x440c63191af1abe2e9475d893f1de631fc9538dc706aa40245d68c971bd210cc5f3810722463bcc6f48beb1bda375c6418c7f18624ef495390e31b1e41146cf8b1721d639a47e38fc911ce3b2a87bd2351bf64a9a91ed23d21ee4f548a591231b1e3e2c6188fe921ea3aec49f8c5318aa4a9c5f18bad03361bac74a8659165a37646eb8dc709b948f691a8dfb254d43de8a58d8f27aa3e2c58b8e690f123fa487a8c5318aa066c3758659254e2eb487b8ca59fd23aac6298f252296363c87f8c8318fe0d0407090031f8e3c846cf8ca520f137ee5d68dfaa7ab452c6c78f8b1da23fa49ea8c6918fe3a5491e8c312646478474a8c7f1c4646728f0d1e1192e46728f0d2350f123fa462c914b1b1e31a487f8c8318fe41e46cf91e1254e42c4801523d9d2a452c8918d8f1f163b443c48c15182231fc838923d188a452c6c78c6918ae31446cf8e2320ea311c9eb4c459bda1c2c8ce8c1522463044838914b1b1e31a47f48ebb18ae314462a9103188a41d4697923b254d48f68a58d8f1f164f549de8e95162e39a47f48c5921fe320c63f923521fa325c6cf92a7247a39a4875914b1b1e3fa487f8c8318fe148447390031d963f2291ecfc72162400a9c2cf450c824e128b0cc312296363c6348c5718a2320c629866b22c21e2458b83bd1f3248f46708cc320f217e485a907522321b3c8a650fd982a452c6c78f8b0f1230448388e01137e3b446348fe921fa315c6288c5520f21594825914b1b1e3e2c7688c7f2339412e881904b188a41d47f18fe921ea43cc6298c55134232a47d34fe39fc6148412a9035124e401a7d3d15b0cb14f568918ebb0f8a47b46f893d5202e372c6f78b4f17563e9c9ea90171b9637bc74a914b1b1e3e2c70089bf162e39a467c878920da31a47f490fd18624ebc9918e79246a0d047bb8f2320f2367c6518fc71fc629cc85d4fa7a25e04dc6e38fa69eef30c47bb93db189e3f8c6518c78a7ab4a9c8918ebb127e1f145f193d52906452c6c78f8b162e3e64768878927aa448c7238e111d6a40648a58d8f18d23fa47558ce70872399c7a2864118ae31446298c5518fe3a546c38e9527aa2f8c8918e471c223ad48a58d8f18d23fa47558ebb127e339c21c8e671de63d143208c5318fe30c49d6932317de40247ce8c971d0237a44028f609b0f49346af90751b3e368c6f69079233a33346c1910309562fbc5ab8d871f3a3a02a41cdef169e068c5dc84dd0af23e9a817cf450c824e12935d14b1b1e31a462b8c1518a2320c6088c53051a4eb46c18ce1198641c402190b51abe41d287bd2351bf719d46fd53d59fd23aac8a58f450c823b1c6298dd7007e4a3c73a4dfb97c6448c75d893f1de64d646f48c971bda0fbc79c8bcf0b9141ae8a591231b1e3aec67384390f122c5c8358dfb19f24cbc9ea9234a65f38044df8789265e452a87ccd5f2296363c8ef532f86823f6428a932e9fd3452c0068fe91b2a3e2c87c90f719e62e9c723926b246a3d148179483275e502c789922ea817448c75d8ab3259a09d4a055483a1ee43e4723926b246a47b46f88f4516e6451c917948305e63c4a87bd0f91c8e405c6e5914b1fd23654935923511da1a148918ebb0f8a339c21c8e6723da37c481790f721f2391c81790171b96452c7f48d9511da1a148dd8def11b6487487c8e47202e372c8dd8def2802314c7f48f250f3a236c8a58d9511da30546288c1118aa30949f38df9203a278c625930f20e550066298fe91e4a38c446d914b1b2a49ac91a88ed2246315c60a8c51182240749d786eb28023194630902b24d648d487c8e47275e2a5c8918deb280a38f47f492af2032405c8918ebb19ce10e48f68d0f1aa233346b18d61275e4bb483e52afa55e37b2815d02b1fa6367c6d18b551bd943de87b9019224e3f848a58fe91b2a23b43428c151822314c46d8c25243a37e4375901c9fc337bc5d58fe116e648748a38ac310c2483a7f0d14b1fd23654935923513260b7447691231d76339c21c8c15182240749d793d5a7aa33346d181491fc143de935923522463aec5598eb51c7a527471d51bba4d648d48918ebb0f8a47b46f889fd169e46ec93590f6a05f452c7f48d95054a315c60a8c5118224eb46c1901d205e365c6af8d9f205543e67f4926b246a0a947a2864122463b1c75d8ab319ce10e473391ed1be2314c70891e71d6a527496690f91c5251cc13a855527d6451c6f78b7924d648d489192cd17520a948a58ebb15663bcc69c91c322de37a46dc923c96f339d4792879d16f2449c6c18c25238240ba5bccc531fd23c943ce926b246a0a9460a8c51182231549d68d83203a40bc6cb8c231c4641ca7f4d26b246a0a9467384391cce47b47f48b7923ce4d1c87c4fe9801a452c7f48d8f1f153fa68f68e47202e41f47f48f451c9a38f478990191a0e34d471d91ed202e41f49359235054a452c8918ebb04ae339c21c8df118ae314ca29926b246a0a948918ebb04ae47b46f88ce716be023c89792751b5e17e47c98aed1ea5514e9d7914728a648dc66681131fca3d4a683cfe91c7a39347238d07224634ac75d4d079a0e33cc93592351f82340c04791231d76095c0898f169f831e6c8a58ce70872399c80c8ccd1b463f046e78a5b1d0225ec7e34fc1a2463aec681808f04ae3f0a683d26b246a0a948a591231d76095c673843923da) (ReplayFast.packedGroup 6 0x43c462991591e8a36c41aa8d589e8b315c6528ce70872399c891927f23ce33cc8a58d931fd23aac6299159254e47c491a8bad1c7a42744bd8e811c8e405c7a28f1319fa40646eb8ebb127e47b483e88db1bde0e345fc9123194a3d1493f8f1319fa315c67384391cce479c679914b1b263fa47558c5322b2236c6f792a723e248d471e90191d761f146b68b5727492fe66f68bf909ba1ec44798ec89be3371c6ae527fa4fe35f4953527fa13a375c9538dc71abb448c75d893f1ab93e568918ebb156636c47ca927f26b94276953909d2926448c7798df1170a496c6f452cf98ae329467384391cce479ca498cf2a13b315c6528fe91d56452c67384391cce314c5d4928f213937c66968d2118ae32947a2864122463b1c75d8ab319ce10e47338ef323da37c4a498e7519e6405c8f38d3b1a6241f471492a71afa4b3c6f48c971b0637b48838be120be451c6e890171b9647b48ee8b7d1bde4ebc6128d5f2335451e5cd9175228e04ac5bf93eca59f452c6ee91231d762acc8f68df1023e4b3c8ba947304ea451a5c2cca519ce10e4733912318ae33cc8f38f450c823b1c73a8ebb156647b46f88d7d170a45dc8e69147225e09d491a525ba2462fac92d8c511bd9524e7f48eab2296314c9474c51984a35b292dcc57194a3d1432091231d8e3aec5598ce70872399c8f68e7519e6405c8f38dcb19d647746f7512f98ae452c7a286411d8e47b46f88e7519e644bc93f925b1c51315e9538ba7194a452c8918ebb127e058467384391cce3bcc8f68f4518ae314401f94931b8e3d846e391231d7600fc5d3893f17c22b5c26e4f619bda366464b8d9f1bd23d842198be7174a38946be91f123ce38f478992351eb2391c8938e3b09ae34b469f90172352469483e8ef721864eb48f24eb797c6448c75d893f15ae218a671cce31d6d475e75b8d2d23ad4bd697a8eb6a6274c4c75b4ec59d8a3ada8f9d1f31d6d35b67f48c5118aa35b2652d14b2246363c6348fe91d76095c8f68df118a231547c58789194a48d460a8b73186243dc75a8cfd1c22391c8a38c63182a2dcc8f68df1224643dc75a8e111c8e451c65292352296363c7c5878920da31a475d87c518ae31449de94211abe3cbc83a8b571b3e368c8a893c6a77b43dc75a8e111c8e30546188ca5246a47b49de9143246e47f471d4c639bde308c8818c63235e343c6af93bd228648dc95b8e3aa1ef305465292352296448c6c790f71f161e2467384391cce4064893916323b2487c5d28ded199a4a9c1f788a72601305665292352296448c6c790f71f1638043c48ce70872399c75d91ed182a30448108b75205e43fc81790f7182a452c8918d8f1f16380460890210336329491a87891fd243d475d8ce70872399c8f68c5318aa1bac32c8dd91e0a448c75d893f184a470499f4f05a24e3ad47828d2b21ee3fa487a8c5518a6066c37586591bb2329491a8eab2296448c75d893f19ce10e4733936f251e44a49538dd70ade47c47124d2b9a56490a87fd0ff1d7e3ad48939161270a405c9d78dcb20fa340c6f78c9d169a37b48908c951ba24f5a817d0f7182a452c8918d8f1f16380460890210336329491a87891fd243d475d893f19ce10e47338c5318aa40bc37586591bb249ac75a9127184a470499f526ba296363c7c58b171f321e241de926b1fd23aac6298f25245d40be8a58d8f1f162c5c7cc8789077a49ac60a8e011822408487f902f202e4ebc6e58def1eee452c6c790f71f16339c21c8e67203241ac8934f779d6a48ba99fcded1b8e4cfc95350ff994a48d48a58d8f1fd23aac8918ebb127e339c21c8e6718a64a3c7ce92a71bae2eb487f8eb51d0215bc8f88d5ca1ff448c75d87c519fa38446f78e470ec24ebc5a687e51f51357656b8e24a3e3448c779857b07de47c2652d14b2246363c87b8f8b1c0226fc58b8cf91f321e2483683bd1fd23aac75d893f19ce10e47338ef3182a30446298ca51aba2e9487f91271d6a33f46f78f7721ee339c21c8e6721fe449c75a8d5d18ca32948a58d8f1f161e247f48c3118c646bc6af8c59277a48ba7bbd0211d7e49ac1a0922f1eee4a3c7ce8f23254e375c8948de9071a3d8275fce111c8e3fa462c92431d7e3b548f690171a5641f287fcd5d18ca32948a58d8f1f162c5c73487891fd243fc87a90f31906314c62a8c7f238241e42b290e5186243e48ef8c591afe270c479900322b63b947e450e5a296363c7c58b171f321e246ae8c65238241e46c185651c0226fc8728ed1077a31a462b8c1518a23044810932f0a2a3f643d588e71aca45a483a90b904aa0bf481a4d5d994a452c8918d8f1f1638046348fe91d761f148f68df1182a31446088c5522062d5c6ae919720422dd4997916118b24e146bc9017228e44846e58b7d1bde371c7d44d5d98aa31446348fe9220632948a58d8f1f161e246ae8c3118924f5c87e5121a2463aec8f68df1202e451c6e5907d224237ba652d14b1b1e3e2c7008c691fd243d460a8c511822314c62a8ca521ee452c6c78fe91d56448c75d893f19ce10e47338c53174a0d548938f2d254e3ad496d8dd7007e45549214ca5a206308c810819b0dd619646118c25162e39a43c4914b1fd243fc7558c8318a631fc06d80e1194a476c8018b2ca1ef43dc60a91232296363c9ea8f8b0f12304491e9071184631546288c691fd2)))) (q (q (ReplayFast.packedGroup 6 0x2af46348e4315ae339c6e38ce899cf2e9478d52f3957a15bc6f98be11d92185c9794df3975a4d648508fcb87de3b22706d14f23e94c4e2b793132141453e74d8abd1fba2b5c7649295181a37bc33d833b17420fd496f8f7b2072453a6e6cbbf17822ef475b91f51b9a3b1c3208e6d19fa4eac7384dcd9ca6323a9d5ce67275639cc01080c302de373267ec56f19f93ade75b8e431c1a363c6e08c691f953ade3208ec71ca6323a706cd8f1f1533f636b931319f93f2e78d8c9317313c6e6d08c5c9a8734146a1846f1e353e4e89b8ebb8c824f767638e52a8e73aac3cd8fc71b42390a5b5cb6b1eda4b34a395123a7ba448a778cda91de1490e0148e429c5b36646b38d931b3e486a6aac06519da3552679d1f5254e00948944e3d840e24047644e6b967247346784de3845a378aa18ce6b2861443671e910ca8c333cca304d0d9a1a38b2985d24326153b4e7f48ed29d733fa475c544b9d76512a9cfccf3273d4b7e96f8e2c9e3b3fa478e4eb19d763ac299ad3351c594d0e9a18e2ca6a73aec9a952f3a4864bca7c6cf8d1c5930369218c0ca52b490c94a4c719fd231c28e6ccf323994f967f493e4996f3fa465b536b9c7a4daa80ccf93203135de7f48d76a7773fa49dd4bfd9fd22ff29cdd39b1c59332e7f48cca9c6f3fa471b4e599c7a39627b1ccf31ec551ce6799472a38b3fa48e25303a60638b28d6d1ad1c593c0e9218f029aa7354c71650c999e6432263ecfe918f94b3e9678fca9bdf37bc7064eef9d6e3bba8f6d1ed1be54ade716859f1a6a095c39292b71a2e3f2a960cfe92581475e67991d69fbb490c7ee4c9f9c7a327aa42cfe929094bf675d924325f95276679949ca4ab3fa492a52619c7a4982a31ccf328c54a8e75d92a2a8a33aeca28524f9fd2493aa2fd45f1c594afe95f8e2ca2fb38f48be4f159d763c529f6d3ed1c594e7671e939ca6774cec7165359a4864d62940ccf325014f2e9e58e2ca5373fa494d4b9b99e62e6a9bad3751c594a1e7f49286a673339c99c535d99e64d72982d3051c593bae71e8eeaa1db3fa48765039a07238b2823d0471c593a9e7539018999b333480c4f7d99e63df2675ccf319d5471e7f491c6a24f449ca184f979f2e50c2816cfe9205941de7f49076a20b3fa48824c859fd2321280dcfe920353cee71e8f3a9aab3fa46aa4e819d0250c2837cfe920dd3a167f48e84a26f3fa489b525d9fd24972922d24324893c6e6738f1aa0b34164716505fa0be38b270fcebb1c3d2f5671e8bd49d1737bc7454f7b9bde3dea65eccf319793ce69218f389b9b35746e6518b9c7a462a67bccf319ed45de6799176a2eb33cc8ba4ff399ce3fca8b7ccf322dd3f466f78fd099fb33f47de4fb99bde3ee27dbd2171f6d3ed690b8fb4a23f490c08350a1a48617227d5ccfd1f553ea675d8fa899bf485c66f4e25a48638928e5d24310c533a692184dc9e1b3aec7864c53957a18ec441924318a613745f08cc7177e2f0c6744f599c7a2eb401f8f58a29b3fa471e8bad229a3fa471e8bad17c2331c8e591c7080a3e0401f90a0a29b45341038cc7238e3e0401f8d392315453671e8bad229a00fc69c8f58a29b45343208e6d1f1e2eb488f87b111e632d288fd2431b8e041a5bfccf31c5a2dfc5be917522ee04ac9f64d7f9922390a647d1cf16dd3f4e476879b1fa635fc647511d840e331a652c00d194a44726a4ce2d1bba4a9c89480251a91301692185c9180a13727e1c76d20c9498e6f78d4d09d2104c7dc4eaf9d5e38b280cd01928612d2e96688731d1139ee01f8e889d933b2473d54558da2339c7168bab28aa34145a58d111a86498c7e182ff223e4152a18d4311fd23ad49104d099d7638b46848b51207234445dd87e5208e2eac7d48b8b1ff149fe5e28e449be3398473d51cf9fd22d945b591ce9cd738b473591269dcf3b9c7164ec9a9263bca90ad2432429416e7168ad7157a416aa49d1291bd148d6006819b22c939567f48e54a5073fa474d8ec71ca64a0a659cfe9186a30cc8374dfb910a330a7cacd9f1f8d453689a8ec71ce930a67f48c29229a30d483750179b3e3f226f7c3cb1c59490e49f8e2c99fb28ec7164d5d8d6a38b275bc2d51c59314e4208e2ca3db12f4716521781ca38b2679cab31c594b3e3928e2c9c7b05847164ce784ae38b275dc7c51c59448e6c78f8aa26b3fa489a54179d5600347c5510d9a722ebc5ea53a39d564d1282acbbb17561f147d48ff9208e223482a910d274551865da94609a1b34345a59416a01736347c55199984e466260ecc1d18523f4a60ecfe91e56355460dcc1b183a402a8a5ce2923ce11a4a434ca59fd232448824c579cf644926bec4391cce479a953ce2d15663bcc7308f631bd142767368640a253325c6f64fe99fd244a484e8d7d254d42767f4909d18ae32948a591231d7624fc67384391cce479c71e92cf19e625ec95392171d013fa65d692a6a2534a9c62b91231d7624fc67384391cce44a484e8c57194a3fa47558ce70872399c8f68c53157a3adc6ae9127071a3ad471e8cfd1c22490c6f78e471e4a405c7ca907ca25344a475b8dfb1966375c91a949324863ad480c8e8115ce3b22894d09d18ae452c67384391cce449c8948eb5248625eca49509da13a375c9538df122963fa47558c57194a339c21c8e6724fe479c67992a723e248d484e897b1b26) (q (ReplayFast.packedGroup 6 0x38dc0829338a0f751cc8ab507da26e45e483e907b16be49447424cfd99fa2e5a5b1cb6316d238da930c8cf1f6b3edc2648fb499fb485467e9260a2df2eb469e811922de06b48e54dfb8eca34646c487531ae237ea6edce351bb6030c6618ff51ce635ac2fc8c1f1966407a931c4a324c5498672392611c863b4c6e08e11172e2b5c9798f7d172e2b5c55e8e031a6249845cb92f31c06347c89e8e6d0c823b1c7298c971c86324c63d8dbd1a7a04647454dbda3ea364c6d08af5191e3db466391291b79325e56b8bad18f6390c6c98af51e4e325c62988f31d4d34c68fa81191b8e38927becf8f0c823c4c7638d1f1ca63df455e81191b8e38927bed1f51b422bd46478e9b198e3b2489c8f7d1c6234c49508e28992f2bd46c98da11926325c6decfa11bca373475592a0a27b2e5c7218c9325e62af49308e67227a2e5c7018ad7157a04646e38e24a27b47d46d08d9315ea44f47938dbd1d06378c0b781a91f693a2e6a684e91d15380e72392f3172e498476991e71672399c72991371c063a6c6078e83235a391c76991e724c22e5c9798e671672394c89b8e03181e3a0c7218c931b42364c57a913d1b7a378c55e816f03523ed28d6d1f5235a13a46f78ec89bc739cc47394731f8e45542d381db07ce25c46f292e31312378a89ecaf51b2636847339209227a4a643ce85a71ce645547e4816f1b66376c82d4c0f9c86171403c8c0f1c8636a474d8ad7157a453c7ee8ec9252a303419d8def0cf60fd45d092df1ef611bc01090391aaa41f473989931ac243a2607d1f51b262bd47934e039da62ce472991c6a5e73b4c73892f31c062ce46078e5316dd4986769926116724e747c09213172e2fcc64b8d2d1da6498459c8ba9157a3df46f4918b1d3d484e6478cc7172e347e5d48abd15ae411a7bec9011ef934b6769926116724e747c08ba91a5a347c69e8d311a7647d46788b971c062af456b8e7124262b5c7218da11da62ce476386411f1e324c7368ba9068245346458de525c6314c0928753196a3e2449389a11cd240da645c3411c86368464985a71f123f1c092831519164b8c26b8fa1234e439c87d8e8316ae0f0481c514d95ae2af47218da11d8e19047c78c931da62ce48a68de51f42169c6aa8f891bb64b7a909d2131d36411c76489011b8e3892823c20717c2472a930d13524c239d29cecd39273933ce08f8ec89c072e5c5a58abd15ae15bc712524d8f5651caa14c355224d3226644942899db372c89b8ced1ca62ce45b9924d25361e247014ced99da2dcc9268b6519e6411c73384391eda35248fa8f1d1afe2fcc7c992e31b3641fa6bfcb73249a3c743cd90471cce10e46798b651eda35fc6a491f51752372c89b8e531d8e190474d8ced198e3b248d1907f1b2a0d047ca8f1117322e5a6bfd0471cce10e45b28f6d19e635fc6f68f9317d641fa7c9ca5526092fae67990471cce10e45b28f6d1afe37b434d8ced16e649345cb8beb27363e4a6bfd0471cce10e46768b731afe49328d1cd3b14aa33aa6bfc4d71afe3c748d18da51c85411e91a8dca99e7372c679904714aa41fc5be8ced16e649346e58b651eda3a6c89b8e531d8e19047c7928117ea4b8c9538d7f1b3e3ae482e52819de636ec7648de92502081c5cb5281a50239ac6bb8007172e2f849cd905f23ea34bc1a08cb699e710e473391371ca63b1c7368640a46b39b43208ec71ca644da65bc1251f11411e6768b73249a372c5b29047196e399c21c8e9b226e394c7638641246a3e3c7b68cf317ea4b8c78e8fa0a46b3b241038b96996f372c89b8e531d8e39b43205047975233b45b9924d1b962d949ae917722ea41fc69e811f1f2610e473391371ca63b1c70486409f273db48fa8ef31bd23c746cd4ced96ca33b47c984391eda3a6c7388275259a2ea48234f939b9644dc7298ec70c82399c7365047a2ee45d46908d1f023e3b2406390471742417a62ec1251fe933b66e58ced18ba2dcc9268dcb1f26399c21c8e71226e394c76386411f1e4d0c65b907e9f27372c7368f9299db2ce4729913698bb372c62e8b391d8e19046768ec70c822f1c7368e671c8610e2676cced16e649346e58c7b1c8639c489b8c931da63dd435f9235187230ec5b28f3b1f022e5c9e58cc71b4a3a9480d5235a3ea363c6d08f11228248d2676c4391cce39b262ece53226d427684e8e529d4b490c7528c849c8f391c89a509da13a3b1a673cb151fe53f2e2bd8fcaa6b319d45d68ad71e722f8c33a9358a33321748cc4f399e723b229d5cbe3181a3b2275bcbe31f1d4c2e5d68ad726154bce74d8b9725e639c2633cd691926319a5e0cb4b224a38f46584dcd91f2169c7e38fc910e23b2a868cfdd198d481e9038c3b18724342903d207186a30cc8684cfd978e390a7ddcf1b194a3eea8c5d1c723163e02769cb971da62efc5de8cfd1b9a3b4c8e78b971ca63b1c3208e6d17822efc75b93ab23e933f67388eb719f94cd69438f1d186d33f667e91f49da72e5c55e8e9b1c863b4c99a8ad7175a2af46348d8f208a339c6e38ce8a66b47d47ee8ec9252a30346f7867b06762e847bd93349da72b5c55e8c691da647d46c78da1208a003458b8c5d1aaa39a464392df1bb63f22769ce9b25e639c456b8abd1fba331c7648d7f1b4a3b4c19d92df1aaa0194676800d1c0640726e6cb971b9a38348228d8f175a) (ReplayFast.packedGroup 6 0x3b1c7298c8f1d3638f48e692a11c5133562348ccaa26f171c665549d8cf63e3280fccbd1386471a953d1f50e5e4a9a65eccfd197a3dd480f8e47282e527459c8e53226e372c66a8b6116c633f465e8f75248639c49038d091756505ca4e8b391ca6323c74d8cfd197a3dd49218e71238e4a843ce8b970ec237cc7e54d099c5234248548bab282e527459c8e53191e3a6c67e8cbd1eea490c738879d172e1d8488f8fca9a1344dc6e589e1256e3bfc9518d0919954ade5d59353160a4adc665511fa38e37ce5f08cc7292e390a7e5cfcb1be62f3c88f549d99fa32f47ba92431ce2471c5d48b6b293a4b347298cf125421e745a58b9719664a6c8968e17253632cc61b8f39177a2efc3b085551f553ce629b8f709c2f3a6c67b8e170a6e3dc43b0855522ea06b408f8f38a59b39c45b58b4b172e323c74d8cf7199532f67238e71282e38443208f131d8e2dac7298cbd1eda3a6c9668ccb172e33de5d48cf704ea34848ba937519e532f63208ec71ca6323a921ce471ce2505c7088cfd24864b8c7ba91f50c823c4c65e8ec716d6394c665501f8a6e471a7a0d29b0f123e2a5b3cb67226e372c7a05071996641c2a0bcd8b282e407c9718d8b18d2471c8aa8e4307ce324c78d9164a0e3307c76e9070a5c72bd4721501fa03e2f1c721501f9c8647d46c58c69203e32247c551199b4a446280fd1c71c86324c6c58c691ace33f480f8e43238e2e5c7ee92e3001a1e249438f1d292e331c7cb91fea5c7390c6c591c722ca4a241f392e322aa525c3ce501f9eea19047638e53203e471c7218c9318f6362c6348c8f1f762e5a80fd16525120f9c0cd92e322aa36943ce8e051dba307c6a3901e9f2f3e5c755929f250e3c74a078ce31d053e5e0069388a38f33f45cb91c71eea3e5c3208be31d8e394c60691351c8e44e47938cfd238e3dd43208ec71cea362c6b38e531d02399c7cb8c691da22f1c7214ed198f6390c6d08af526823b44714806d000e3f1c7e48dcf10e23b2c7398cc9001a1e24755921b22ae32cc94d8d0f09e2493c69a8ce6981b47d46068c8f1d35471e8e38bc71c85471e89c91c717da001c036930b23ea363c78893411ace31a463d8e431b423f1c7e4870f0e8a18447658cc9001a1e2458b92871aca486a8e3d135238e3a6c7938e751d8e19047c79139261647d46c78f11172e390c6d093592246148473851c79e4e3e048e3530ba26a3c9c5cb872f261644e45cb8d8b24864a147298ec70c823e3c5f18c0d1d362ef45e191ed1f3a3aac0068f8a9f3b362c7ce915707ce1cdc8b28f71266a0032942d2432272362c6348b97250a44e46c58eab001a3e2a942d2851f3a390c1f38c8f22ca3294868530b9cea3b1c3208f8f1b8e4c2a89cd1351c8e3c9c5cb8bad1c2233f489c8ba517c6390c7cb91271f1e35a473386411e263b1c7298e7524864e7c723913519fa2e5c89c8be31f2e3c9c7c786411d8e39d49218e111e26390c6b48be1174a36846c9906f172e44e45f18f8f0c823b1c7298c8ea0df3a6c6638e3d1b32473471492a10f3a307c76e906ea73f47d43978119273e34f475b92a7239a36e43ce83c91c0a3db47148ef11dee475c14a8dda9d6f44d45cb8eb70e5e3cec7ee8e75254242a4647924d1d364eac7c751399c8e384467e91391e4e2e5c5d68cfd2606190466a8f7522de47d47888d5515ae3c0c7c08e7120f62ef45e191cf23da03847b8507b9d3638f46e3911ea2733e5c7c786411e263b1c7299139226a391c8b791f51e4e3b1c73a8d932486394c5cb8e3d239a38a4950907b1ce24324949870f23894a4e8b791f52486364c9508eab0f364a4c93e5139991e3a6a93ed27d1b423f1a83dc52128e545be5cb872f22dd4c0e89a8f271d8e39d47298b61172e4c0c7238e43172e384467e8af51aaa3c4c7ba91371b962e5c5d68c8f1d364d64738907b15861cdc7a0907ca60747d43978dc726153d0690381a3169e3ea470f8f40981b2e5c3978c0d26063b2283dd2431b26148483d4f27a2fa2e5a768ced11c623c9c6c590a49e4f391c5cb8e111aaa3c4a5f6ced11c622fb2981cfdd172d42a6a07907ca49b391c70886411e263b1c7148ec11ca6521c922ca5519953c362fe8f0c9aab35547218cfd17c63c0c738924523ea36846c9924d21524c0c71894730a423a0489c8f26a607391c74d8f031ce233f49508ad72606364c8ab8521281e3f1c3cd85a716664a1c6148ced1c5a44746ff53039d023dd47418641260638a47648901239948266d08c930d7e14849044f279d064c0c66350a99b26368467e8bbd1786323c7298ec70c823dd42908fc728e61e6c2d3933520ca47b48548f70a49b364c7218da11aaa3c0c7388cfd249a3c9c3d58fc725422b5c3cd915716664a1c78e8ced1bfe081c4808ec91d364a0c5de8bc3186e19048f68f750e6e3dc26ffce4717c633f48e68e6b223e38a472981a30c82481c39b8f749e072f8c33a88731e062f3c850524da49a39c44398ad71e05491608c9244a607081c9814f418da2332a6aacbad172d2cbe7088e469c6f2d84736864096c32d9c7638e5296cf2d9c5b08e3696672ccc5978d5499db33b47a04b6396c63b1c7294ea19d423fa46ff52a7a54e45bc5f091289bb7376c7418d4d1fa13ade3978ec71672190475b916e9b5335047ac51b79b5246da5fed1371b962ff45b18eff2686))) (q (ReplayFast.packedGroup 6 0x3b1c7298e371b8e512a723cbc519da39b46c78b2f1e2619047638e531c6e391c9508dd712f62bd47408e4519622b5c71e838d1c49512e5a78ba92896332c75784691e1a3a8290ace81242a3a22781cda11b263aac3cd8e891f8e3c0c2908c56a543449c6c98d6725421e741e48eab1dee1e6c6cc9077110a37ec80b4d99a53636846498d1920e2366483c4e479cda2cbc78986411c6e38a472394611995405e80b9078985330a47404b659d123a045f18805176e301485091ff840e47ca6c7cd8f23fe2d9492e92509b1f363c73092f51cf6396497a4d8fa5ea39646c7942925ea30749278d3f174e2f526c7c5f71d0150a697a8e5928524bd473686411b1e3d0472a8f711cb2375c64f924f0e1e4dac9a6800d0f122c5c7348f20a85317dc7404c1d9b1e402c1b5870f001a2c5c67c8c1c9ccf399ca1452359cce48d292ece67213a497271bce37240d391e7238e67229547d67238ec523ea081c6be4e099cce38229b5d36b1c8d3fa67338fe91ab5479e73391e71c8d4a7694e8e46999b505c66651279cce449a7a4ce371e9139b67338e6c9ceb39d489a51ff9cce47fa740ce671d013a867508e371dfd38a67148e469dcf3b9ca288cca99d3399c89a8e6d0c823b1c73a52f5a26a399c736864125ea33a497a8e671b1e39b43208f4118e22f147ac4ce99d8e39d47308ce9178e2d6a674ce671cc2375c6748e81157a3a227acce671bae3d646678bed1d0237dc5b88e671ace363c7a08c691cda19046d08dcd20e2324483c93dd19912dc66588e44999f3d646eb8ccf16e232c47224df79cce37dc6c78c691ac23e2a6fbd1271bee505c6c793411ace3d046348da11b9a41c490d8c911a1e41e46588e891f9e44946f68dcf0f563bbc6664df7996239125b8cd671b1e3d046348da1192641c46e64f599cce375c7ac8bed157a3a027acce671bae333c7ac8abd1d0137363ce8b711b9933267338d8f18d233246fb800d0f122c5c8828eab1cd23c6c9b18f21224e493c6e7933b17f92fb629b8beca5eb44d47338e6d0c824bd47338e6d0c82363c7a08c712862374c509928f2711374ea188bc71ba64e2297ace611d8e39d497a8bc716b54bd697a8d8b1be231a47228c8927114bd65e28e6719da39b43208d8b1e8239546b38df118d2391467492f51cce3a046f88e451b164d047308c69001a1e2475590f11a2a45548ab8d59287e309433c8e56a87f449c90a8e889ab3505c71b8ea11cce3a046348f711ab250fc6668d0d1dfe233c6e38cdea5eb4a248b292f51b4a3244838879d07ce455266fccdf109e3eda674cdf11c8a362c7a08d6718d233a47338e6d0c82362c7a08e551d8e394c7308dbb001a3aaca07915721521cdc7448f7117722d9c7c0912699d34a248b292f51b4a3244838879d07ce4552715ce671c8e39b43208e2aa51f2f1c83e4dd3801a3aac5b89104a863399ca188d8f1ba64a3c5098af520fa3e2a947cc251b1e31a46b08cc9251e45926e9ce671ace363c7a08f591d02374c57a8e451962399c71b8ea1282e33b473686411caa3dc41c68bb91b1e31a456b8ce917422e948228f150f123bfc8388d0d1b4550c6893943112f62bd48198e80a86333b46c78ccf17da4e247338e371d423a04893800d0f122c5c7558e6916e24d8c92794311dfe44145cb8da11e423f246e788711f6a152480c50339c8a30a690a8cb097db333c6c7873722ae3aac0069388999f399c71b8ea11b1e4d048938d6719da39b43208f41258239546348f71199e363c9a08c6917da001c9c48d67001a1e247558b71281e44147908da10c2230a490d4ccf9d02333c7588efea0fb4414006524f9cce39b4320924f20f94a3e6b383e70aea40cc9474d61801a3c6c7558b712209368e6d18ccc999f505c686933b1dce33346b08cce9ba7374c6c78c691d564a3c5b883e722ca3c6c8824dd3801a4e22819c79d1c0a41cc64a90329e37324c78d4d619b4635846e9921b0b4d3d667ac897b1d562dc47e193889eb300349c44f819cce39b43208c7d249f3b1c7294fc3801a1e247e191049b3f368c6e94f219f8e3c846cf8da120f217a48824c7d9cce505c73686411caa31f49274e379cce38da750cea11ccf399ca0bcb970871407e3b5867b1d912e5e5cb901f282e3e045cb8c8f1eb1505ea0b8da923e93d667ac94171eda4a9c59c8e9b1d8e190473691f50e5e471c7218c931fba331c764867b1f1a37bc678934d0f12379488c8e710d9e25cc7414f59a26a505c8fa901f1cea35047ac5417a26a505c67e901f167239d48be8b9699fb2e5c89a901f19fa41947ba86411d8e45f473a5065a0ca3c445e28c7b1c8636846e650659e22471c8328e429b9b1e246c7934d19923732a0bcb97282e390a735cec1248a4d72a0bd13519fa407ca0b803f1cea3b1c3208f751f02375c6dd91c7191e3a6c71e8e6b1b124824a0b901f007e3e046478e9b1c7a39c45b58cf71995505e80f94171f0238446478e9a9c232b5c71e8dc71c49335626d8cd4a82f34e47ac501f9c8e2e5c67e901f1eea19047638e53282e38447898c8f1eda32f497192a6997b391c67e901f1eea1904a0b8e111e262e5c7638e53191e3a6c71e91cd1c5236147b68cbd238e2d843ce83c91d5638c494d8ef7215a4a9c14a94731f420d044739031232a1d4c62e4b619c8e33f480f8f750c82505c7088f13172e) (q (ReplayFast.packedGroup 6 0x34e661a8d3925ad30d661a8ce925ae323c9278ec116e6332a647cc8f19661e7494388ed0d0a364479288db052a487261acce9186a2dcc96b8e6d0c8230cc59892351c123b1c8bc8e531a76518a619cc33186a323c5b98cb30f3a43b480d8b311c123a04a0781b300523212740ce81224e30d496b8b311c122d3c7a48e1ea24f449c8cc8ccb25ae136c5e08b9a999739b475d8cca9e9339b475d4e09986638247a486412582372a8cccc8f1abe46625e0cbc125af323c96b8cd9250e00346c68f37165e3bac7154cd996e62cbc7368641258233648bc52d7991e3fa496b4b2f9cda2cbc6748f13186630d46cb8c8f1b1632cc3ce90ed20364eec9438e6d0c824b046e58bc918ce309c8938f3b268a45547408ec7205a394c6438eb12052308c71b4f3b9b1600341f38f3698cf323c6c59287001a15d479b4c27991e365c6138c6720592dce5b98c8e986730cc6474d979b2e323a61acc35191f323c79d91e6991f323c9838e6d0c823b1c73a5307a60e479c7b191cd023200947798e88a39b39b432091cd1c523b1c6c282951ca639ac702924ea60f479c9838d3d1cda1904a318ec71ca5518ea318ccb19aa2d3495f4c8f978a323a779d4931de5323e7368b2f19d23c4c6478ced1cda19047638e53175a3a04758930720164cec927500b9b16402c46d800d162e38047958cf918354cee8f3841319da4cec23792611d413ac67588bab1dce3a825d6cbad226e391439b8d8b0052455c755800d1f1539166588e44a26f2eb49839137175633b473686411d8e394c9d18e2921524a8c95b8ea0a26f32c472252b7a56e4d4c89b4bad9cda19047638e53175a39148f393a31fba38a25d6c029175a362c7a08c691ace42948548b670e6e455c755800d251241e46488da520e142a601490a91d5600349c452a3a3ce4a8ca2f94551995323e7368b2f1e26323c740934d1c8a32c4740934d1c8a449c6348d8b1ace479c72a879d1d56003494491650aea41e464a9073184a407c9834e55a69a39148f38a83175a33b473686411b163d0472a8ddd1ae2479c5418bad269a391473686411b163d0472a912718d237747b88a83071a4bf27b8cf71184a4e246888ba52626399c77d4d119a2239b43208ec71ca6359c8f3800d0f122c5c83e9103183e41c47cc90ed140215d46978e351e4a38a49278d371a0a350c2378ff319963ee43668bbb20b135c6750901f1ee24e246b88ba52626399c77d4d719cda19047638e5318d2362c6b391e70f120ef483e9071140235c4792929d249e34dc582846f07763fcc68b8d03259e332a80fca83071a4bf680f92fca69b362c63491e71cda19049a68e29192632249c44c939a6e449c64990a5236e498c66650a59b161e743c490a4a69b31a46c5934d19124d02647ce6d165e3c4c6c58f410c823b1c7298c8f293a449c6c5802918fa449c3ce8eab1c62525c0069289206131f68ab940f0e6e31f2a4ece45274638a46588e451fba479a9d1d34d052a4e8c0064fdd8e5e3f74a4e8ec8a3cf479c8868e46a3cf363c8f34e059e4a236c7558e051d2e23b40098c1a9c8f363c7368b2f19d23c4c7238df11cc239b46c78b2f1e264c146c98dd712f62bd4740927f1de62edc5f18805214230147814d939cda19049828ec71ca6364c6c78b2f1e264d7473686411d8e394c7798d9326c61e741e48eab25363bdc3cd90771d561e6c3ce929b1cda19047638e531b423f1c5d48bb524aa493c3878341185244925d4cba9290e3ea47148d191bd141de83b8dfb176a495492788db1b3e3f4c1a08ccd0e1e3bec6a98e809bf72ea4a438fa91c5237ec6f453639cda19047638e5326c644a45da924ea6bb4d7492788db26c63aac7028e9711da004c60d4e619cc249146eb92e116c9491673686411d8e394c674924525423aac7028e9711da004c9ae924f1b22236c60d52a199d24d8c9ae924e9be3391c7368d8f165e3c4c6748641224e30946f88e611d8e394c9508af5290a2c6c3ce8f3d225249fa950ce6d0c823b1c72992a11c524734a438d211c7a32c26f8ce471cda363c5978f1319d237c47368b2f1e2619048238ec71ca5411e674904715ea2d6a823cce9224e411c5da924f26c61e7494d925506aa315a823cce91cda1904a4392a11c5137c66f88dd71d122b5c5d4904723e624046e38e249be339b43208ec71ca637c46c78b2f1e2634845f08e88a48b39b43208ec71ca649149278d9111b64d8c7558e051d2e23b40098c1aa48b2edc69d924519d647fc8bb524592ce491260dcc1b23ee406a9aecbb526b93c0e1039492a60b4c1457a8b5aa60b39b46c78b2f1e264c14781879d179241da781cba91e064852982cd9322ae1cdc90a535d991e2ea469d8ec126ba33ac665930526861fcc84b865ea4ff32c493f4f3d976a3cf492751299de62ea47368641290e3ea47148de9052a44a4792820726ba493a690d127176a493c9b1879d253649541aa912497c32ea47d491f3040e2f848bb8b9b1a42332c5bf905e976b3b049224e479cda363c5978f130c824c1c7238e611d8e394c7448cd5176a3ea48f98bf3040e3b145cd8b4d19953b1676291f517c245dc8ba812b27d93ea608f890122e9391e7238ce89c3f2ed41498e1f05262ed47d44e1f9c3e332a983cced1cda19047b88e5527ca4c1a7d4c4691f51391e6c78e4719da39b45978f130c82) (ReplayFast.packedGroup 0 0xd39186a2f5461a8baf25ad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10005040000020000040180010000004000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10005040000020000040180010000004000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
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
  have b104 : plus l z d 104 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 104 = true ↔ _s 39 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  exact peel_all [8,34,47,58,66,103,106,114,134,160,175,176,186,209,234,240,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b67,b80,b87,b88,b93,b104,b117,b120,b121,b128]) rfl
