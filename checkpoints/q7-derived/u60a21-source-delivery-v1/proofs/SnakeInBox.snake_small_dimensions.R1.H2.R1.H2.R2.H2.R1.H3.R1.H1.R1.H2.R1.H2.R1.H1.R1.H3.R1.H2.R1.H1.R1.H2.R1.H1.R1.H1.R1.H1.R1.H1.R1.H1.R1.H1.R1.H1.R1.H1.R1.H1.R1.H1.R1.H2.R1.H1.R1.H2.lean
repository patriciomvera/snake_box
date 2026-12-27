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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 125906229502117)) (leaf 136905372803273)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 85221748859011)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 70925010280481)) (leaf 69823350956063)) (.fork (leaf 53330676293663) (leaf 140202699579551)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 96210421899279)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 53330676293661) (leaf 58384705)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 55630449)) (leaf 136905372803301)) (.fork (leaf 4407711) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 70926889607277)) (leaf 86322065793051)) (.fork (.fork (leaf 4424177) (leaf 106115557138605)) (leaf 4211047))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 688339999733990172990103502854)) (leaf 1158785629363639204299945443412)) (.fork (leaf 69827109511271) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 56629748359175)) (leaf 46732801122309)) (.fork (.fork (leaf 136905641205941) (leaf 70926889590881)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 767577834835439091427274276902)) (leaf 452368769771)) (.fork (leaf 4210975) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 38521659407)) (leaf 455456154355)) (.fork (.fork (leaf 139105067245789) (leaf 68727732084829)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 673) (leaf 47830836387863)) (leaf 4530727)) (.fork (leaf 58022805) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4342045)) (leaf 4505993)) (.fork (.fork (leaf 100617059377319) (leaf 4276569)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 4456857) (leaf 46574649350)) (leaf 42336097181701)) (.fork (leaf 70927023611969) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4342021)) (leaf 4424165)) (.fork (.fork (leaf 4276601) (leaf 53762445)) (leaf 4260225))) (.fork (.fork (.fork (leaf 4563499) (leaf 66526963769429)) (leaf 4342043)) (.fork (leaf 4588027) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4522393)) (leaf 53332690001951)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 585)) (leaf 4342113))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 445120127705)) (leaf 136901614280857)) (.fork (leaf 4555201) (leaf 130306960662733))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 43354087511)) (leaf 56628003266567)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4522395)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4489629) (leaf 39058595863)) (leaf 1005271996146377638875499642902)) (.fork (leaf 56187573) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 42951385169)) (leaf 58186665)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4538845)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 57285435) (leaf 119311307448473)) (leaf 103915996995637)) (.fork (leaf 105015642808479) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 134702322327605)) (leaf 4227449)) (.fork (.fork (leaf 120407060602907) (leaf 693292363247137775041065943048)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 40266702889)) (leaf 629)) (.fork (leaf 464449839883) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 53385567)) (leaf 4440531)) (.fork (.fork (leaf 4440475) (leaf 33538661785629)) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 136903762043093)) (leaf 53332287332425)) (.fork (leaf 935920755438411884356153589818) (leaf 24740957921293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 54893079)) (leaf 68727329169461)) (.fork (.fork (leaf 42682916941) (leaf 5021876)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4473337)) (leaf 46843117578)) (.fork (leaf 1005271995260933923337441165334) (leaf 4522461)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 137997233135739)) (leaf 68725718556749)) (.fork (.fork (leaf 457201197817) (leaf 140200551833759)) (leaf 4276563))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4358445)) (leaf 841863303177095435342177665044)) (.fork (leaf 112711552868493) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 460154348287)) (leaf 35736342732817)) (.fork (.fork (leaf 47834058006599) (leaf 29139004465157)) (leaf 5218911))) (.fork (.fork (.fork (leaf 4325757) (leaf 4538765)) (leaf 931005867666333555936184696888)) (.fork (leaf 95117218521101) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 48934106603545)) (leaf 105015105675311)) (.fork (.fork (leaf 61029808365639) (leaf 95115071037483)) (leaf 4235779))) (.fork (.fork (.fork (leaf 4571585) (leaf 70927023808609)) (leaf 473980461859)) (.fork (leaf 37934560485379) (leaf 119311039013061))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 54628696190)) (leaf 665)) (.fork (.fork (leaf 70926889525313) (leaf 4571571)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 601) (leaf 30239321546759)) (leaf 4440573)) (.fork (leaf 131403384741935) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 48934106505287)) (leaf 54303183)) (.fork (.fork (leaf 21441483431939) (leaf 70927023824991)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 66524279136309)) (leaf 111610833232003)) (.fork (leaf 18143888236565) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 50467438656)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 107211712913411) (leaf 124806046703747)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4506097) (leaf 4588003)) (leaf 51944013910)) (.fork (leaf 136904298930329) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4211039)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 99509896388629) (leaf 458677773053)) (leaf 5021748))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 130306155323469)) (leaf 123709890928845)) (.fork (leaf 4424129) (leaf 51272843340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1134023806189564056888371396682)) (leaf 123710025162959)) (.fork (.fork (leaf 4587973) (leaf 4243781)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 990405230067978467210733617168)) (leaf 4325661)) (.fork (leaf 96214716899371) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 127008962797667)) (leaf 66528440279095)) (.fork (.fork (leaf 4391295) (leaf 132507057823917)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 54352341) (leaf 4325753)) (leaf 4456953)) (.fork (leaf 119307280507029) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 136905775325399)) (leaf 615)) (.fork (.fork (leaf 4243837) (leaf 4465183)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4358521) (leaf 136904835670185)) (leaf 673482905652376172523805573128)) (.fork (leaf 4391271) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 931005867666333557035696324664)) (leaf 35736342749201)) (.fork (.fork (leaf 140204578660475) (leaf 47832447000599)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 58219437)) (leaf 54122937)) (.fork (leaf 4325725) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 827006209981051255601953849358)) (leaf 139105067245805)) (.fork (.fork (leaf 44535523156041) (leaf 55040553)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4555263) (leaf 4506059)) (leaf 35737953542169)) (.fork (leaf 443643552467) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4391285)) (leaf 4407703)) (.fork (.fork (leaf 70927023349823) (leaf 66528305913909)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 4325659) (leaf 4211019)) (leaf 4571547)) (.fork (leaf 4473335) (leaf 437737251523))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 432904823479)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 643)) (leaf 57269049))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4440477)) (leaf 822024830477183337389646970892)) (.fork (leaf 4358441) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 648721082183211673325238550535)) (leaf 44535388905541)) (.fork (.fork (leaf 127008828317795) (leaf 4473333)) (leaf 4456919))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4424089)) (leaf 70926889394241)) (.fork (leaf 130) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 58384719)) (leaf 80823433846787)) (.fork (.fork (leaf 53565813) (leaf 53332287234073)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 139105067032699)) (leaf 4276521)) (.fork (leaf 122609976598687) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4555259)) (leaf 42336231399437)) (.fork (.fork (leaf 53795217) (leaf 931005867666333557036501762104)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4555237)) (leaf 47832446984199)) (.fork (leaf 861672762837928402911926845516) (leaf 132506252353743))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 54155709)) (leaf 66526426767385)) (.fork (.fork (leaf 4571573) (leaf 54843921)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 55450203) (leaf 4489645)) (leaf 66526426882133)) (.fork (leaf 110511187435657) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 16084238292916330507)) (leaf 70926620958785)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4555257)) (leaf 55777923))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 457335431929)) (leaf 4473301)) (.fork (leaf 1163737994057491022556762914902) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4260121)) (leaf 101716973658265)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 827006209981051255601953849414)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 452503003883) (leaf 95118293082253)) (leaf 58006419)) (.fork (leaf 4571549) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 693292364427837482149534138376)) (leaf 124801482793059)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 34637770743847)) (leaf 4522391))) (.fork (.fork (.fork (leaf 435992208065) (leaf 1084509830141125496230477217846)) (leaf 101717107974313)) (.fork (leaf 4506031) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 124808731320451)) (leaf 4309265)) (.fork (.fork (leaf 4325683) (leaf 69823216607263)) (leaf 4506085))) (.fork (.fork (.fork (leaf 53598585) (leaf 65427989127267)) (leaf 121510330736837)) (.fork (leaf 53332555767837) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 100615985504407)) (leaf 132505178546321)) (.fork (.fork (leaf 4473267) (leaf 4456903)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 53221707)) (leaf 599)) (.fork (leaf 56908557) (leaf 4260119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4505987)) (leaf 635)) (.fork (.fork (leaf 4440533) (leaf 125908377215173)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 4571533) (leaf 881482221023039860632889884708)) (leaf 136904298930377)) (.fork (leaf 53332690018391) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 29139004497941)) (leaf 29140078370853)) (.fork (.fork (leaf 96214716899367) (leaf 51129505521691)) (leaf 4276501))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4227369)) (leaf 1148876064014398190837610709072)) (.fork (leaf 16079734143533146123) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 48933972287513)) (leaf 24740152582149)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 57629541)) (leaf 114912455598217))) (.fork (.fork (.fork (leaf 4260137) (leaf 1163730740281207899548793618518)) (leaf 4473241)) (.fork (leaf 70927023825015) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 140200686117023)) (leaf 139103322218701)) (.fork (.fork (leaf 44) (leaf 86322065875085)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 122) (leaf 1242968575382764907675556167798)) (leaf 671)) (.fork (leaf 4506001) (leaf 87421577519247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 440556167885)) (leaf 473846227747)) (.fork (.fork (leaf 35738356211743) (leaf 1109271653573455062323789299776)) (leaf 4358451))) (.fork (.fork (.fork (leaf 4276485) (leaf 4473305)) (leaf 1084509830362490931464203714614)) (.fork (leaf 45636067449) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 119310501748873)) (leaf 4227353)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 437468783299)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4407727) (leaf 4243741)) (leaf 4596271)) (.fork (leaf 931005867408065628105368862776) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 30239992635415)) (leaf 72019286728707)) (.fork (.fork (leaf 4374801) (leaf 43433863536647)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4292893) (leaf 52642485)) (leaf 436126442177)) (.fork (leaf 4325697) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 53332555735117)) (leaf 124808194449539)) (.fork (.fork (leaf 99515801968661) (leaf 53975463)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4292973)) (leaf 4210991)) (.fork (leaf 4424105) (leaf 69825364353055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4211027)) (leaf 4538783)) (.fork (.fork (leaf 140202833862871) (leaf 53025075)) (leaf 4301323))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 26)) (leaf 4588001)) (.fork (leaf 641) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 72019286777859)) (leaf 52229017165851)) (.fork (.fork (leaf 647) (leaf 732911281978543932467369508872)) (leaf 58384727))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4342039)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4211023) (leaf 4505999))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 679)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 453979579121) (leaf 4374849)) (leaf 54335955))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 140204444672215)) (leaf 58383297)) (.fork (leaf 631) (leaf 56627600613383)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 70927023743041)) (leaf 4588031)) (.fork (.fork (leaf 99516339658901) (leaf 140204577906811)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4506083) (leaf 15971647750865510403)) (leaf 846815668756404478836625424406)) (.fork (leaf 48934106505241) (leaf 812149115899473287231209766920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 55810695)) (leaf 123710025212113)) (.fork (.fork (leaf 119307280507017) (leaf 99509359386645)) (leaf 4260129))) (.fork (.fork (.fork (leaf 52828443) (leaf 99517816152117)) (leaf 69827243532351)) (.fork (leaf 35737416622125) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 43433863553039)) (leaf 53331750395977)) (.fork (.fork (leaf 4210971) (leaf 56630151012359)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 4489713)) (leaf 56628003282983)) (.fork (leaf 4260169) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 116008879808643)) (leaf 54532587)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4268551)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 55237185)) (leaf 454248047345)) (.fork (leaf 4374813) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4440541)) (leaf 58384717)) (.fork (.fork (leaf 34636696870935) (leaf 871577492225609516479219892256)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 851768033450251791294591041560)) (leaf 4424093)) (.fork (leaf 46734143692805) (leaf 4440469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 3] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 683387635040034771392100712452)) (leaf 437603017411)) (.fork (.fork (leaf 55614063) (leaf 117110136348821)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4506029) (leaf 95110776053797)) (leaf 120407194820635)) (.fork (leaf 693292364427837485998026178580) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4309289)) (leaf 57645927)) (.fork (.fork (leaf 132506789404841) (leaf 56515293)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 72019286745091)) (leaf 58384743)) (.fork (leaf 136901614297269) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 62129722662957)) (leaf 139103053652125)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 120406926254107)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4489723) (leaf 45099130993)) (leaf 985462536780692576485103419406)) (.fork (leaf 56630687948871) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4456951)) (leaf 57088803)) (.fork (.fork (leaf 4522451) (leaf 55531042086981)) (leaf 4243715))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 140204578889967)) (leaf 53331750412365)) (.fork (leaf 138003407855771) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4440499)) (leaf 66527500755017)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 58384737)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 460020114175) (leaf 140203773255855)) (leaf 114912455172233)) (.fork (leaf 136905775308983) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 123709622395033)) (leaf 4456887)) (.fork (.fork (leaf 44535388905489) (leaf 4309255)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4309357) (leaf 14844950634499)) (leaf 30238650343447)) (.fork (leaf 96218744217647) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4538781)) (leaf 56631493189671)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 140202699514015)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4243717)) (leaf 851768033450251791294591041608)) (.fork (leaf 58384693) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 136904298930391)) (leaf 98416693764227)) (.fork (.fork (leaf 4243795) (leaf 103916265447477)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4342099) (leaf 673482905652448238364382052364)) (leaf 132506789159081)) (.fork (leaf 140204713140347) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 4243797)) (leaf 4391241)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 812149115899509319876720754696)) (leaf 4268551))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 119311441764563)) (leaf 58384685)) (.fork (leaf 439213826761) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4391293)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4587981) (leaf 53332287348761)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 43756789853) (leaf 42334217674757)) (leaf 61029942616163)) (.fork (leaf 101716972740661) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4571565)) (leaf 68726792233005)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 137997098901595)) (leaf 4325657))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 4522453)) (leaf 85214231765019)) (.fork (leaf 121509793800269) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 55974555)) (leaf 4260193)) (.fork (.fork (leaf 139103322218653) (leaf 58384767)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4571575)) (leaf 118209782210711)) (.fork (leaf 4506055) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 96210421866511)) (leaf 458812007165)) (.fork (.fork (leaf 4456959) (leaf 30239724216359)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 43891023967)) (leaf 443509318355)) (.fork (leaf 132507192107241) (leaf 4424073)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 945862961526514563876414799934)) (leaf 139100905971885)) (.fork (.fork (leaf 121510062301325) (leaf 130304812884013)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 43431850270727)) (leaf 55958169)) (.fork (leaf 4210951) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 688339999733882083300511727622)) (leaf 56531679)) (.fork (.fork (leaf 67626206978075) (leaf 4366867)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 124807791796355)) (leaf 4358525)) (.fork (leaf 4588017) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 135805324288227)) (leaf 54876693)) (.fork (.fork (leaf 57662313) (leaf 85218258296859)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 53926305) (leaf 1178586625400023222798062420060)) (leaf 103915996749877)) (.fork (leaf 59928820162629) (leaf 121510599237781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 99513654517813)) (leaf 135801968320663)) (.fork (.fork (leaf 96210421899303) (leaf 48934106112023)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 1109252612881106658073752371264)) (leaf 53332555767885)) (.fork (leaf 4235779) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 56695539)) (leaf 53778831)) (.fork (.fork (leaf 58203051) (leaf 99517815234611)) (leaf 4489627))) (.fork (.fork (.fork (leaf 56367819) (leaf 4538849)) (leaf 55056939)) (.fork (leaf 85214097530891) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 131404458745903)) (leaf 55401045)) (.fork (.fork (leaf 58384665) (leaf 69827109511223)) (leaf 4243739))) (.fork (.fork (.fork (leaf 54696447) (leaf 4522495)) (leaf 66527500640329)) (.fork (leaf 1158785629363652716749034520660) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 673482904471784551806394269704)) (leaf 40669405231)) (.fork (.fork (leaf 58384725) (leaf 138003542139035)) (leaf 681))) (.fork (.fork (.fork (leaf 58384741) (leaf 53331750395921)) (leaf 871577492225609516479488393296)) (.fork (leaf 55530505150469) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4538761)) (leaf 4391247)) (.fork (.fork (leaf 44964896879) (leaf 56875785)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 467537224469) (leaf 762606125262424593148619816980)) (leaf 43432789811215)) (.fork (leaf 4325729) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 66524816023605)) (leaf 4301323)) (.fork (.fork (leaf 461496689413) (leaf 110512261243017)) (leaf 4522419))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 107212249784323)) (leaf 99513654485013)) (.fork (leaf 132505178595533) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 69825498701903)) (leaf 58384647)) (.fork (.fork (leaf 56548065) (leaf 119311441272983)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 139103322218709)) (leaf 4210999)) (.fork (leaf 29138736029701) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 713101823203226734181090525200)) (leaf 70926889607285)) (.fork (.fork (leaf 464852542219) (leaf 980510172086854270676569718796)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4292891)) (leaf 4489727)) (.fork (leaf 4497955) (leaf 4555189))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 132506252353681)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 31339772813353) (leaf 121510330736797)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 4538837) (leaf 1049828770395719859609753681960)) (leaf 4260161)) (.fork (leaf 25840603750407) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 58384687)) (leaf 99509627953173)) (.fork (.fork (leaf 4522423) (leaf 54499815)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 121510330671253)) (leaf 95115071070253)) (.fork (leaf 53959077) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4292961)) (leaf 114912724033613)) (.fork (.fork (leaf 4473317) (leaf 47380054034)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 51809779796) (leaf 443375084243)) (leaf 4407799)) (.fork (leaf 135801968418967) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 140204578824415)) (leaf 66526426865737)) (.fork (.fork (leaf 50601672770) (leaf 4506065)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4342041)) (leaf 4440493)) (.fork (leaf 105015105871919) (leaf 901291679798411096616602468428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 4456855)) (leaf 35738356211759)) (.fork (.fork (leaf 136905372803241) (leaf 577)) (leaf 53582199))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 1238016210762704572061983604852)) (leaf 4587989)) (.fork (leaf 66526426865689) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 455858856691)) (leaf 70926621122649)) (.fork (.fork (leaf 123709622509781) (leaf 4473285)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 438945358537)) (leaf 53942691)) (.fork (leaf 128107132035209) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 128108474425541)) (leaf 4424161)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 58039191)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 470893077275) (leaf 85222151577731)) (leaf 47833655336967)) (.fork (leaf 4432411) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 42280214599)) (leaf 128104447402121)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 106115288703129)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 4571523) (leaf 822053844696854088489839919116)) (leaf 18144022437905)) (.fork (leaf 48856629288) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4407707)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 66527500754985) (leaf 134705544192197)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 451026428647)) (leaf 4292939)) (.fork (leaf 4211071) (leaf 47834057990151)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 54712833)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4276505) (leaf 87421711769627)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4587983) (leaf 58384671)) (leaf 1049843277800734667185996464168)) (.fork (leaf 458543538941) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 85218258280459)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4276503) (leaf 18144022454287)) (leaf 56351433))) (.fork (.fork (.fork (leaf 58384681) (leaf 56154801)) (leaf 140200686117039)) (.fork (leaf 52212482138) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53331750363153)) (leaf 4522397)) (.fork (.fork (leaf 95115071037453) (leaf 4489665)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 53332287348821)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4276533) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 11 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 139104933028021)) (leaf 4424149)) (.fork (.fork (leaf 4588021) (leaf 1247920940039705221737177874552)) (leaf 4227357))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 51132727140421)) (leaf 140202833862815)) (.fork (leaf 44535523123217) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 68725987057749)) (leaf 457066963705)) (.fork (.fork (leaf 444985893593) (leaf 4489631)) (leaf 4538755))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 87421577420827)) (leaf 56892171)) (.fork (leaf 58399683) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 53328528793617)) (leaf 4210967)) (.fork (.fork (leaf 54663675) (leaf 66524279119897)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 4243787) (leaf 57072417)) (leaf 39035280089091)) (.fork (leaf 123709085556881) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 70926620958809)) (leaf 134705812644067)) (.fork (.fork (leaf 137997233119323) (leaf 473711993635)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 450892194535) (leaf 461630923525)) (leaf 85218258313243)) (.fork (leaf 4555177) (leaf 1178595087880760525202285363292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 226)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 4227361) (leaf 86322064891931)) (leaf 4407803))) (.fork (.fork (.fork (leaf 455724622579) (leaf 95110776004621)) (leaf 114912724066449)) (.fork (leaf 128106594902153) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1158785629216065251710269030484)) (leaf 132507192058031)) (.fork (.fork (leaf 55528894341157) (leaf 7129)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 454113813233)) (leaf 4596271)) (.fork (leaf 583) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 136905775440055)) (leaf 35737416605737)) (.fork (.fork (leaf 623) (leaf 132506252353737)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 1257824460501553204927940493436)) (leaf 96214716899343)) (.fork (leaf 437334549187) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 132506789388489)) (leaf 56171187)) (.fork (.fork (leaf 53332689936415) (leaf 4473257)) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 40132468775) (leaf 44535522664463)) (leaf 57731273269289)) (.fork (leaf 85214231748619) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 66527500509225)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 139104664461493)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 441898509007)) (leaf 4555181)) (.fork (leaf 57105189) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 66527500738633)) (leaf 5014110)) (.fork (.fork (leaf 105014032031895) (leaf 1158785629363652716749034913876)) (leaf 55827081))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 70925010329693)) (leaf 653)) (.fork (leaf 123709622509721) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 65428391780451)) (leaf 80814775779332)) (.fork (.fork (leaf 123709622493337) (leaf 443777786579)) (leaf 4522389))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 50064736314)) (leaf 4309351)) (.fork (leaf 99509359501333) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 100617327796375)) (leaf 48934106603603)) (.fork (.fork (leaf 575) (leaf 136904835899561)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 53328528744465)) (leaf 4358453)) (.fork (leaf 30238247673863) (leaf 886434585716887172541300916262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 17044242358287)) (leaf 35737953558581)) (.fork (.fork (leaf 69827243728991) (leaf 65427854876743)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 54139323) (leaf 55531042054213)) (leaf 955748349207967563039883952259)) (.fork (leaf 4489725) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4292929)) (leaf 4506061)) (.fork (.fork (leaf 135804653068499) (leaf 4309321)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 123709085556937)) (leaf 4391251)) (.fork (leaf 132506789388457) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 26941189365801)) (leaf 4522421)) (.fork (.fork (leaf 4292909) (leaf 53332555702301)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 57730333745221)) (leaf 461765157637)) (.fork (leaf 4424133) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 123709085573325)) (leaf 52822711)) (.fork (.fork (leaf 4276565) (leaf 56924943)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4571561) (leaf 127005338443943)) (leaf 4505997)) (.fork (leaf 101716973494325) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 29140078338053)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 4489613) (leaf 46734412161093)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 708149458509379421723259224078)) (leaf 639)) (.fork (leaf 69823216672815) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 53614971)) (leaf 54494462076)) (.fork (.fork (leaf 106115691372719) (leaf 112713163448397)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 61029808201775)) (leaf 52231030431771)) (.fork (leaf 62127843385361) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 123709890863261)) (leaf 134705007239381)) (.fork (.fork (leaf 7194383321030331514884) (leaf 70925010329633)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 35736342749209)) (leaf 53330676293649)) (.fork (leaf 114908697059465) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1025081454921766890906921844766)) (leaf 57731273482279)) (.fork (.fork (leaf 48051224604) (leaf 30239724199943)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 48453926946) (leaf 16084304263614980227)) (leaf 1163737994057491022557568221270)) (.fork (leaf 58384761) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1247918824308831417896466317432)) (leaf 4243763)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 35736342732825)) (leaf 58384669))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 841863304062557166928214507588)) (leaf 114908697059469)) (.fork (leaf 31339638497305) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 95118829920301)) (leaf 4587977)) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 123709085573321)) (leaf 172))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 43435608825863)) (leaf 4325755)) (.fork (leaf 99517816021045) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 34638307647519)) (leaf 132507192074449)) (.fork (.fork (leaf 42334217707533) (leaf 125909316690019)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4588005) (leaf 76424849481731)) (leaf 105015105904687)) (.fork (leaf 4489693) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 85214097530899)) (leaf 123710025179351)) (.fork (.fork (leaf 14844279480323) (leaf 841863304062557166928214392852)) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 4538769) (leaf 48933166964805)) (leaf 139105067180253)) (.fork (leaf 4432411) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4473271)) (leaf 4440461)) (.fork (.fork (leaf 136901614280873) (leaf 4563499)) (leaf 4456945))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 861672761804897222335639683100)) (leaf 693292364427837485998026178568)) (.fork (leaf 128107132035271) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 1084492905179650891422031331382)) (leaf 99517413531813)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 633)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 67626072694811)) (leaf 134705544077493)) (.fork (leaf 53331750035473) (leaf 95110776053773))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 452637237995)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 130307497500845) (leaf 4555261)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 53332690001999)) (leaf 866625127531766708720460546126)) (.fork (leaf 120406926319643) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 92919001391241)) (leaf 98)) (.fork (.fork (leaf 140203907735727) (leaf 657)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4538779) (leaf 62126769446957)) (leaf 96218475782191)) (.fork (leaf 55073325) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 47782756376)) (leaf 121509793341517)) (.fork (.fork (leaf 17043571204103) (leaf 4440501)) (leaf 54680061))) (.fork (.fork (.fork (leaf 4424189) (leaf 51133264076869)) (leaf 45631544647683)) (.fork (leaf 53823291506) (leaf 4325687)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 132506252353741)) (leaf 4407731)) (.fork (.fork (leaf 4473239) (leaf 4260113)) (leaf 55024167))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4440571)) (leaf 250)) (.fork (leaf 655) (leaf 734096635537178628))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1208304440340565946931072008296)) (leaf 434515632827)) (.fork (.fork (leaf 51407077454) (leaf 464584073995)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 35738356146207)) (leaf 445254361817)) (.fork (leaf 118208171548823) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 478275953455)) (leaf 4309253)) (.fork (.fork (leaf 70926889607261) (leaf 4456849)) (leaf 4522493))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 96211495673871)) (leaf 140204444672231)) (.fork (leaf 121506572230797) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 51132995575837)) (leaf 52883652708)) (.fork (.fork (leaf 4424109) (leaf 72018481422339)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4227425) (leaf 466060649233)) (leaf 439079592649)) (.fork (leaf 124805644050563) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4407683)) (leaf 645)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 4571567)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 127008827564131)) (leaf 1109271653573455062324326301760)) (.fork (leaf 53332287348809) (leaf 4571551))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 467671458581)) (leaf 4309317)) (.fork (.fork (leaf 123709085573265) (leaf 4456841)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4227393) (leaf 131403384938543)) (leaf 123709622509769)) (.fork (leaf 130303739076653) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 4374811)) (leaf 55253571)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4243805)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4424185) (leaf 2163392811492445440261135065858036871672676356)) (leaf 56138415)) (.fork (leaf 4243835) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4473299)) (leaf 132507057627309)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 1010224360840251973481320742936)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4358523)) (leaf 4522491)) (.fork (leaf 123709890896077) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4358503)) (leaf 464718308107)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 1262776220732490710621275799678)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4407775) (leaf 625)) (leaf 4555235)) (.fork (leaf 4522457) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4465183)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 53205321) (leaf 836910939368709853920291733522)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 42145980485) (leaf 53286355050)) (leaf 48933703852103)) (.fork (leaf 68727597867061) (leaf 4587993)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 101717107974297)) (leaf 45501833335)) (.fork (leaf 53008689) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 649)) (leaf 455590388467)) (.fork (leaf 48933703852101) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d9e5b38c8e99b3323c16a8c8c99af13046474cd581c6323a669ca71191d334638b8c8e999f0d4c6474ccd914a323a665c74b0401332637c85830bbe1fe4149896b02e623f44c8849b010d331e64c8144998b222c1794cad87a61592642cc850be20cba655c3b317c62f7c655881514e6182c5848ca10e6a32b42984cc1994a327c2c5890714c2033c3058a951915330e4bf87150b3632fc30884ad198632146248cb306d612fc19783c50be20b0c0a581911981330e1908415065d33063698cb6997f312432c8cb8997b0ad44088c39187a259265dc659189632e642f8cb7972a107a659cc8115762eec5dc82a3035e1d746434cb5993e2d0c5a08b3b196a2d0459d8cab05ae2ff46008cb30d5532d65398bff180a0b5c3558773019d32ce582877304fe32c65308caf8c162a52656c9c508dd32ae64f83b3019e20543b9860b0d562a546038c9384fe2c1651a8b0515fe2c044d085310132139a582cc7f12aa043442c809913422c142984ca9994a327c654858b14c2182c48380cf19162a5413f8099192614c459a8c0105ad324e382858b14c2182c0678907192532a664f8ca5120e162c0678b39167e329e16b8bfd0d5532963828c9f8472328e468827f146a32846518b01160a327a651cca305fe1f74468837b04fe29cc04c8bdb0a61328e08684e712aa31fc57f89a099432c0c5838c9f98fe268464ec85912a9326e19084150959326625183b3024e1ff4559862f01d628640828946992f128c6048c0315aa00dc34686ab166a0b5a64ac46f0a61324e3558c8b180e2a54298827f01313246140806e991b28c46464c8f8d9232363fd84869917322c59a8b3d05ae2ffc5394c8b8d562ff460282d7166e29ca644c497176e2022643c49718d22022642ca4b190727a4640cabb073531fe3a5862898fb1d8c2d74c7b91e616ba63cc1b30b5d31de4f685ae98eb17dc2d74c73844216ba638c4190b5d31be13285ae98db16bc17481e498d716bc49c81e498d316bc1ee81e498cf187c35b4c65849e1ada631c7a90d6d318621f86b698bf018c35b4c5d95521ada62dc8c310753166515883a98af212c41d4c5589b620ea629c101107531463c4883a989f20ec35684ce989b20ec16c84ce989720ec07384ce989320ec53b84ce988f20ec45484ce988b16bc0fe80f2988716bc1f680f2988316bc00b80f2987f16bc57180f2987b20ec42283d8987720ec26a83d8987320ec07d83d8986f20ec4a183d8986b290435b4c33882e1ada618c6b700760b92617c6b715060b92616c6b70e460b92615c6b706be0b92614c6b7116e0b92613c6b70f7e0b92612c3d9016e20ea611c3d9149220ea610c3d90dd220ea60fc3d9063e20ea60ec18f01e5306e32b80f298330a1c0794c178fca03ca60ac3ef01e5304e00d80f298232b940794c0f897a03ca606c0f314da24d2605c0f3069e24d2604c0f30a5a24d2603c0f3133624d2602c0f30c4224d2601c0f304a224d2600c0f3088224d25ffc0f300ca24d25fec0f3155624d25fdc0f3109a0f625fcc0f309ba0f625fbc0f302060f625fac0f312960f625f9c7710d6d2fc61d886b697df241435b4bed87b216240794beb87b207040794be987b228040794be787b21a2c0794be587b2054c0004be387b2264c0004be187b218640004bdf87b209240004bdd87b21e940004bdb87b210e40004bd98a1a07925ebc22703c92f5601e81e497a72a240f24bd18e4e07925e7c36503c92f3604081e4979728840f24bc98d7607925e3c2ef03c92f1642081e49787134c0f24bc183ca2bd42d74bbf83ca1e442d74bbd87a207925ddc1e505b616ba5dcc1e514fa16ba5dbc1e5116216ba5dac47d05c92ece05282e4976321b41724baf88ba133a5d6c085099d2eae51384ce97530bc42674ba7908e133a5d2c4d7099d2e8e07e84ce974325142674b9f8b7a133a5cec1d5099d2e6e35484ce9733133c4cf883a972f133c313883a972b133c242883a972707940a68934972307944c78934971f07943098934971b0794121893497172b441724b89939e0b925c3c65f05c92e163f482e4970711ec1724b818dae0b925bfc30d05c92df643382e496f70b9403e86b696f31ae41724b7785ca0bac35b4b7585ca03d435b4b7385ca24ec35b4b7185ca16cc35b4b6f85ca07ac35b4b6d85ca2bc435b4b6b85ca1e3c35b4b6985ca24b435b4b67894a0b925b2c59712692d8e0e6893496c31a7449a4b5f859a24d25aec82712692d6e25a893496b3036c49a4b5794d624d25aac71112692d4e552893496a31cfc49a4b4f871224d25a6c9350fde03ca5a5c935014603ca5a4c935147603ca5a3c6db12692d1649a886b01e52d0e49a811b01e52d0649a85db01e52cfe49a83fb01e52cf649a802901e52cee49a8ac301e52ce649a83a301e52cde49a88f701e52cd649a857d01e52cce49a852f00012cc649a815d00012cbe49a899d00012cb649a862500012cae17283710d6d2ca60bd82e4964f26f41724b258c960b92591c27705c92c863e882e4963f11941724b1d8002023c49a4b1b80021b1449a4b1980020bdc49a4b178ab6000258ac19300012c4e144800096230fc40004b0f803e0002586c00112ee0f62585c21d00012c2600088b507b12c1e00089ad07b12c16000863907b12c0e000845507b12c06000807b07b12bfe0008a1f07b1) (ReplayFast.packedGroup 6 0x932747c89d147d3a3663b865a9cc32e547304e8b8ff20472744c2cf0cb53a1e191800917793a164ad859a9d0330d47404e83918a223a740cd7b124539fe73384ad0c2225fa65bcc4b1bf632da73ecd8b15ed39ee2ca81f09cf315344244e77997e166a710ce2105e539d66ce87fe9ce719ac438826e9c5f38bc4bf4e71928e213c2d14e6f817e125c64086ea9cdb1f4c6a04e6b9976166a734c505101223bc2484e678aea0a8c1908415065d393e2768e4f0cb1392e6d4865909da0f1438a84bf0b360dac4ad8e4b0fcd39966c78e509beb17046fa4df383b637ca642cc850039330614d8cc09c47388c1694dfb9bf61b4a643c575190d398e5328adb065d3986624841f12fe0cbc0898adb0fce29943d04e5f81de000c29087929cbb0bcc72dc5ff0f9d39661e985f89caf354436e89331cab2384729c521000539466ca876b17a60842727c32f12fe393620a8e2e9c9731ac24b832f12fe19e43d0850515b62992710c4431c41392647e849a9c8f159c4384e4581ba390e0b083da9c8336247024e3f89c619c41184e3d87a61c4a71dc505190f124433c88ef190d38e66c187a69a432f9c6904da99b520cba71bcda9065d38d618c87729c0f381c1974e338ace13ea70ac7671c2938c63d087e69c5f12b43084dcb99820a6c559862f1b9603aa6e4cdc9143138b66ac897a992b34ac64a4e2b9b721e52714c31902c601c433a4e2782c601c44f04c8f9aee323a712ca6f155932365eb8bd9191f11ac3ec8c8f029e3232711cae7190b0c1c6fdc1911bf632141614e218cd604ec27d8e1f8ece203270ec4a307660c64706ce0d0ce9386e3b384431c3319ac27d4e179972247c0204e158562021a641c415190602fa709c5950e8538465438d3f0e49383e41888aa9c1b01c44a38163109e168c2614e0b8986058c0384e0987ee0652703cc6b092e326e4bf8c8119361842702cbfb187a310c0f64e038226284a700ca191bff1ff4075862f156537f642f859a9bf7052c4bf4df9832a0fdc1e44df7843e30ca6fac6af1be729e412d8751091233026f8cda30a061ff4559862f01d6286408287cf045a17fc32484df109e0f3c2d18831098622ac0b1844d00e206a433a8a47063200dc3b984a314c205143058c8b138a32845398a9504fe37041794def92d623f26f6c59503cd2e9655a8ba50c6137ae6ba858d19fe18c26f4cdb90f05379e1e9898c9bcb14840a44de39a5607826f0c1610265377e14b8ddd928e07cc427892a9bab375457f89a109ce32a428187fd156618bc0758a19020a251a6edcbbf08b137666968c4b18920f243c1834b14d2227c2f98d1b17ce2fac6194dd7834a2d5c14a4dd598fe25540868ca90a061ff4559862f01d6286408289469ba732945394dd19a4e07fa6e7c7fd128e2acc082862f143203aa6e6c60b102a0b5a6e5ca191b9304144a34db79b6e2bea6e3cdbf131937165c38d6d08e20a526e1c3e102c2268a64acd51126532865848c951941322e1d98735085a182c53088150ee6322a6decd7b1b7937065ef8b049b7f0f4c57d4dbd834e248a6ddca0f07c136e643f82249b6f0f4c0094db595f60f4c5754cab97c62f7c5398b09167a32842988cab08de322c4e287731b661cd2658cb35166e1aac5398773196136ce530860a994b2a5413f4cc18bd233044b981c31949330666081d704fe36c65ee8b049973196465c4daf892e0cbc6408dad864210526d5cda5101136a61518321082a12b4308897e9b4f141433c84969b4b2aec3ae4c81990206ba641cc830171368e4838ca4993f033c64f4ca39316328a6d0c74b13bd367e37183149b3b21d427f4d9b824225b26ccc5e50425365e20480329b2b2b3c3b64d93875e240a6c8c5870379363e4ff86889b1b0ad44084d8b893e032a6c4ca590df9361e19a88909b0b145c09f4d83884a012a6c0ca8f0e5935fe1ba88ca9afb15440bf4d7b937e19326bcc27b0fad35de23480949aeb04244a84d738b8a07ea6b8cae10ef535be1dd89109adb282c34b4d6b858e20826b4c58f1919359e0e48c8c9acb281c6464d638d2232326b0c2c11919357e40d8c8c9abb1d2c31f4d5b8e9609b26accc8d09061ada6abcc8d015a1ada61acc35191935562f08c8c9aa7083c6464d51880a32326a7c02f191935365658c8c9a971da46464d49875a32326a3c8ff191935162c28c8c9a8706ec6464d4185f2323269fcc8d10a2323a69ecc8d0b86323a69dcc8d03f2323a69ccc8d07ce323a69bcc8d15ba323a69acc8d0ef2323a699cc8d076e323a698cc8d121a323a697cc8d0b22323a696cc8d10021ada695cc8d091e1ada694c74b0119349e5168c8c9a4b1b046464d2385ea3232690c74b15a5347e3a586089a3b1d2c2154d1b8e96149c1ec4d198f3a323a68bc431191d34560298c8e9a272a646474d118e6e323a687c37f191d3436647803505c92e2e5c58c8e9a17323c3b782e49a13296c6474d078dfe323a682c337191d340e4498c8e9a0314646474cff8282323a67ec989191d33ee3028c8e99f308cc6474cf7884e323a67acc8d0efa323a679cc8d077a323a678c913191d33be6478593191933b66478a0d191933ae64782c9191933a664788231919339e64684b3191d339664780d71919338e647870b1919338664783471919337e6478aa31919337664782bb05c9336e647881705c9)) (q (ReplayFast.packedGroup 6 0x3a4e74984909e27355c6018c6f0c760d2c1e4897f17ca32bc3e780470df2160c2ef80ab0e8a3c3c1b58351142639842828c810dd60c84726859b14de2ab43fc896b11fa030c11689bb123e01047898f1d1b22192424883d517fa3b7c6548dc104fe2f8c5ef8dd117ca030c11686491b8209fc5f18bdf0aea369450e8809128e213c2d184c302c6075c0388e1d1be219d4355831919562a5428f8cb09ba319e424b8bb71012251c477884f04c62a042d184c302c6075c03885031c3a37c433a87fd028a1aac18c8ab31dc632ac3178a9501d6147c4958dd11af63c6c50a8d4d0df6353c41781f3017e043c2ce809f1dcd37464a38d0d10920c046e8871916fe192442787fd156618bc075892b00de3bfc6808cf7105e07cc1508ec49ba30c045c3896f089132c63638cb11e3635346a7882f017e043c04f840699631b1c5f28caf018608b44dd88490602361c0184f1b9af61a9a78ecf1d0bb22b0478d4f1d892e19e46d2880913e20e8478dc849017e353c3534f139e262f9465787cf008e1be42c185df01561d146018f0f06d60d444bf8c810642393448f80410b3629bc55687f912d623f4061822d1376284c73086eb18de18ec1a583c91aae3c6c5f28caf045a26ec73085051aae369433c84970bb22b0442480bf1a9e1a9a78dc80913e20e8405f88491a9e1a9a789cbe5195e1f3c02386f90b06177c055874518063c3c1b5835112fe32041908e4d123e01042cd8a6f155a1fe44b588fd01860eac1498a131cc2141463788b9141e073c31d834b08361c1c2e68f111e263c6c5f2822d0c9239842828d5718062ff45a48dc104fe2f8c5ef8bb7092e251c33c884f0aea168c50e84c302c6075c0388e1d1be219d40a286ab06323b8c3638cab1e2a2a5438c851f17de07fc78e8cb11ba2303a78ecd2302e620bc0878117080d3c6e4048da51e2e19e45da84969e3330f461b81731a4e358c2a04f17892230f461b8da511de19e43cb84971a1a376c67a8d1702e6349c2a04f1590b6278c0184f1397ca32bc3e780470df2160c2ef80ab0e8a300c787836b06a225fc64083211c9a247c020859b14de2ab43fc896b11fa030c11686490526284c730850518de18ec1a5841b0b9a355c5fe8b491b8230f461b8be317be1c2446a8523092e05cc33c8e111a4e15d46d28d8f143a20244a381d71c3a37c40a286ab1dc61b1c566885b03fe2fbc38c4f11987630dc3e48bf318c208f2787cbfd17ca2ee424b8caf0f9e011c37c85830bbe02ac3a28bbb128e20247878da5142619e42828e609e1f300c6008bff11460d44556836b0ff22d040eb896b0d5623f40618df09e1b30ec61c8f0b9b0a17aa6e5cd8b187a30dc0a88d63117536de6ba8d2b1ada36dc4944c9997ba2c1413f8be114e62a546108c991b96147c1e58c95105d3c2636183ce9e0f2ddc5b8816b00f2336c5d28ce7199536a65dd8bb91b51327e64f82d69c6f35c41484ef19a16048c5bf82589dc3367c2b88ba10ea9324e09383b3094605146068c8b192532e65f282f3197204ec5dc8bbb101a3b8465d8ef11012369471b4ee19dc21d9a782cc21183e082c6a985aa9be704146f94e059b1224f47024f039692092a780c7f71a7228fa77fc7fd156618bc0758a19020a19244dd884f1092168c67f8e269dfb2a543284efb949a1f045bc4ef9934a14e41918493051a229c12c806f16b22d445a34ef78c6a14e277ac5390c6a229a779c8c509013bc67568cba9ddf228c5564cb5996a251c70081269ddb1fe44b54eeb96ce0972641cc83065d3ba63a582369bdf030c3fc8dee9dcf143c67386f29d8b35d47624ee596722cfc65381270ffa2acc31780eb143204144a34ee3809e15540c28ca1085a29ca65fc65909da0f14070825303460c4401686871302222c40682f30ece32fc770c4fb0b3619ac38a84429dbf0434273895513422bfc63f4da99b523b767568daa99732f946258cb705e60f1409d880d0ece13ec33584430e2a12fc2cd836b1c0e32e276dc7e30889321e2ff8274996714145c68b9117722eec6598c870dd60b8c05f8d1303d13b662d18e0b9c1619d276bc96f1d79329e1d98a61102a1dcc6534ba59aea2d9c5d24ed59aea2d9c1158d0704b939361978e4d197d3b4e61a8d7b124536b66598dad065d3b461168648995f37540eb4c8b981a302c6048c030766322c65889c505ae328440a8caf14e53b3e03a8ce911d132266368c6b19030a8c6408da519113b366b6813d10b6238a700c1051c013b2e6fa89469d9314841f24ec796421b3c4714db79b6e24ca762c8cf19293b0e035891d0cb532465c58d7b16fe340c27c8c909d83132469d8a1a9d7b35ec6858ebc9d7f221435e81349d7b255c680862a9d7735c409a4eb99ada2e0430081a49d6f26ec4244eb585461baa759cc350d4d3ac60d48a469d5f35ec61a89229c370f4c4984cc586d6388c12981a3062200b43438981198a20346618e1a9d5b31a464dc49719360cba755c4450fc60d526f3cde712613aa60d38e809d4f37940064da38a06368c3554ea5995a2baa751c63505cd381e4bf86111c0e12b2713c4c31c4e0f2a741cd771d053a86406813a9d3f276474ec3f7018d381e6368e069d3734944c886dc9c0f381c5db8809065e369474cc41505460c8274bcd1715ed3a4e2ba8e929d2b14142488e938cf223bc6444e919b06) (q (ReplayFast.packedGroup 6 0x3ffe4508f029ffb186c7814ffb8c6e3c0a7fcc9d3168d3fde0cc8b469feb15845a34ff380b223627f8c45311b13fbe4308cca9fdb01e46654feb8ba63cd27f4c2031e693f9e27a8f349fcb258c79a4fe382da31ba7f0c36118dd3f7e29f8c6e9fbb25246284fdb88ce35027ecc97918653f5e21a8fac9fab2a6c7d64fd380ae3eb27e8c1cf181d3f3e3518c0e9f9b28446074fcb8d36346a7e4c8fd01853f1e09383b29f8b128c0a24cc19566330264ec55519393f0e4e28c9d88de32726f0cd8b1bc13ca66ba8f289e2b365478a4e8f9ae23a3a76ccd131db13afe6b88ebe9d8f35b47634dd79ada375a74dcd711d353a5e6c58e969f8336342fa4fbf9b1600127decd9b08653eee6b88a509f73363c1654fb79ada24a27daccd910593ece6c7855c9f63363c32e4faf9b1e27327d6cb4b11ad3eae6b688e29aef35dc4c24fa99aee180a7d3cd7111093e966cf85709f47362c2a04fa19aae07fa7cfcd9f106d3e766c588ba9f37362c0b74f999b160d8a7cbcd950e9d3e566b884809f2735c40544f919b1a25927c7cd8d07f13e366c685d69f1736341034f899b0210ea7c3cd710db93e166cf8ab89f072e643e34f81984a034a7bfcd7703013df66cf86b29ef7367c0774f799b1e1a627bbcd9515993dd66b881349ee735c41964f719b2a08427b7cd950bc53db66ca84069ed7362c0f44f699b3e0e527b3cd9f0ea93d966c080a69ec7360423f4f619b0228f27afcd81051d3d7667a890a9eb736142554f599b2a1daa7abcd9500613d566b682949ea7361c2d24f519b02199a7a7cd810fe93d365cb89249e9735b44ee4f499696245a7a3cd6d0ad13d166b6866c9e8735b40d24f419782220a79fcd850d1d3cf66c28a049e77361415f4f399b0a206279bcd2d01153cd65e08abe9c53342c7144f33987e36444e14f1b986a3c6a778cd7b1de13c0e5c58f029967362c6594eeb9aea3baa740cd4d1d013ace6bd8eb2991b35dc6464c959aea3252708cd8b1c213b066cf8ec09e0335c47804d2997ea34a2665ccdb1995376e6868dda9d9f367c7674ee79ae23b9a798cd8b126e33bc2d84dbd986a36f276acb7d0b1a3b52754cd4d1d513c4e78984469e5f362c5c68b91079a335c2d84f2d986a353478d4f2b9b0a29544db82190d1d3ca65b38d0515693c9e0b989db12d53c9629086769977285c23a4ed99b16285c2798af69c5335ec03782990c55322e6cb886e9b9734946e54de1987a30dc6a68e811a4a0f846f08540994f32843058be5194e0c640eb4c979aee223a72dcd770a2937465758c351e35380670087cf128e08b42ff86491ba2396c64b884f04fe05142d18c8b098638a40eb4c97928e325c4278ed910f132de65b83c50e2a12fc2cd836b1c0e32ea791caeb1e430f4c4074f1f88060ac277fc96f16fe3af278cc54912d61eac3fc4f179a360fdc44f4edf85fe3b7a758c831115611347584f1d805a37c61888c898346393e1298e239c4603841e28e4f064232242768df10cb137d66fa89469daf0f1425f4e01928e38046494f118e8a32ae0558ee38bbe33162c18ecb8df2329665284631d9532fe0bc8e1d9c3a32fc6d48cc49be336a41b54e1d9c0e32fa652c0470f9e10846524dd59baa1f3c2ff8be305e532a66548e1c9bab375470ecbe103ad329665782f29cb737041794b0d961a396c6524b0d97be0bca63fcc7f19533b7c2818ca8994b375463fcbdd03ad327664e8c7e9dcb3694772860a9b4b36946528b0d160936965848f1314e537465f282f2995f2f946574f139e26374407989d707b137466e8893511f203ca6e8c00113ea0f62789cf131ba2000434083d89ba324d41d280f29e2703cc0cf83d89d2735dc18b89c09cc32df46ba8b67140633e43184f0f9b2e0d2444e886e9c9b367c16f4ca19b8209fc5f18bdf0e6a2a544e28ca114e532064bf8c81064239342cd8be5195e1f3c02386f90b06177c0558745180631bc31d834b1e1e0dac1a88a131cc214145378aad0ff225ac47e80c31d263c4c0b5822d0c92251c42785a30986058c0388cb113c21ff4559862f01d624ac6bd83c91aae3c6c50a8cf31a960f2c14b81f316ce2df450186309e273c4c5f28caf0f9e011c37c85830bbe02ac3a28c031e1e0dac1a88a131cc21414749879707ae2a044bf8c81064239342cd8a6f155a1fe44b588fd018608b44dd864907560a4c3758c6f0c760d2c0ef841b0e0e0f544ec8bfd1dbe32a46e0827f17c62f7c4248dd117ca32bc11689bb10921924730850517fa3b7c6548dc104fe2f8c5ef8da50cf2125c4a3884f0b46130c0b181d700e2140c70e8df10cea051435583191dc632ac54a851f1e22009c76b4f119cc214146d28679092e342c78888571e3a2ed43e44f119cc214146d28679092e30f461b8f11176a3c5c5e584b102e63c6470880bf1b1e340c7704dd19012251c42785a30986058c0eb80710a0638746f88675028a1aac18c8ee319562a5428f8dd1128e2f9465789bb109206dc76b4dd19de2340c6e880be99633b7c6548be50a06075a76bc0bf0c92213c3fe8ab30c5e03ac4958b7f1dae20bc6aa8cb119fe3bfc67b8d2b041616ac15081f2996325bc5bf8d0b0c5613a441987189ba3192442787fd156618bc075892b19e633fc77f8d0119ee34ac10585ab105e07cc1a48d231d82108c2404f1d9b22042c6ed8d1702e5) (ReplayFast.packedGroup 6 0x395a6d0c06d1b413af63298d6d170e3af475588e29cbf367c6a98d5f0416397c7824fc380da14c44d08a73085a3f0a8b7c06d0a62268438c804f19393bce6b88d471de545b66858d7b081618aa6e2cb211b8938b65df8161149e38b27aec3d315b23d728b5ccdf1486185439d51698b7628247c04fa1969216ec1828fa0a2cf0fdc2578f80a2cb337c378805d0e753d3666e863d0f0a3d328b1ccdf0c7a10dc39d5161977e21fc2848e2ca2bf21fc40e8f80a2bb2d2443f89591f41456e66e81e31e99456666f82450e75455e5df812f1c5945565df83271c59454e5df80bb1c5945465df86ef1c59453e10d8f5ca29b1a4c7c0514b969221747d05149969204447d05147969213ac7d04deb96ce2e0c6f5514597ee35bc198514397ee35bc09c514197ee35bc37b513f9b3a0a7a89ecd9d035944ee5b38d75089d44e65b38d750f6d44de5b38d75156944d66be80fe9c732e4c71c4e9197263a42899cb8d1b22243a898cb8d1b220ee2897cd93171e153a896cd91187e193a895cd6f165e2502894cd6f165e210a893cd0b1af61ec2892cd0b1af601ba891cd0b1af61122890cb671aea2ad288fcb671aea18c288ecd0b1af6096288dcd0b1af618aa88ccd9d13c9445e5fb8d6f0a2136266c48c430b69445661c8d7f0cfd444e6bd8c350b3d44466bd8c351429443e6bd8c3503a544366c98c41056d442e6b58be90ad944266958d751265378e6ba8de2a20f35d469582e0a20b35d469585aaa207364461f827ca203364461f8182988b30fc6c887da9b0730ec6c18c45105143fe6c48b3314fd348659585210bce348287ecb2b0b76049469050fb80da14c44d087351f8534a666c887f0f9a34a287ccb2b10fe103c69050f799b2191c69450f5965625c469050f39656085c69050f19aea3c126aecd7d186e35726adcd7d186e356a877cb7b0fc606743f950ed96f627543f950eb99ea226411f4f37972e05844dc8f36a1d32e5c29086451e6d439e5cb83d304e63cda872cb9710fe1f2c79b50e3972e118479b50e1972e05dc79b4cbf928e07cc65f86c30f1937ce4a38df303e53c264a38cbf1e11383e1e58e0f089a15ba660c3cb198203ac3174e3583ae38d43554da39b46075a758ceb103ad437e0eb8319076543760eb85030b15436e0f9894d1255436616b882f0d1a147a651c2d7105e205465150d785ae1a340a24e999d320cba6fdc41f0082217c48f4ed7883e0dac6fd8ed69beb107c0208dfb0f0137f66fe841e9c07380c20f4cab86d615246558a6f00cd32161b58041190a12fa723c36b09da3b5a712ce2506d53c46788835106d5393e0b9826f1c9e391a750c17304de33144ed811c9dc73b8c14981729c6705cc7278e329913322436f826e9d1709bc7458cc49be30bcc3e48df108063a8278ec2f3010e3c744fc813a990f0bcc4248c871be9387e1798e1f0275435635581270ee5434e01b86aa9d6b3ad405f4e239c46188c2a450d18f56152278fc7c9010e37c478f50cf8f92021c6528ac9093543363e48ac901853b2e76583ab0f9139260438e49194938c6718897e9c3b010427687809cf3387473c50cb8fc62a7446c4ccb8fc613bc66550c98fc6117a863c7e300a943163f18aa6a1871f8c4564cf18c6a0fac67850c18c6a045466550bf8c6a098285ec635154142ee31a86b0a17318d43a050b78c6a022285ac635055542ce31a826a9e6b058408c8f3498a305842df8c509cdb05847364c3382c2141c61950b182c22be2857c52103ea3142856c521025a30ca68dc521104a346a855c5210cd142a62908af2a14f148448c50a58a420ff2851c521007d42862908384a13f14843da509d8a42128284dc521094d35061e980911a8142661e980d91a35425e1e98398a12b0f4c48a509387a620fa848c3d31515423e1e982aea11b0f4c0664b4781ca237c5a34f0381ca0d34781508b81ca29d2844c0e50e39421e0728254977b290c49f8bbca10b290c45f8f82a107290c2e38cf096f3290c4d88b789bb7290c2a18ddaa103290c0b4507f94861c6a83eca4306b141ee2dd82791a8141e62dd887d18653eb62dd879f1f59303e2dd8599181d41de2dd81cb1a3541d62dd89fca0e716ec54f507187ee009479a4c6f87ee18ec637506f87ee0e047d6506d87ee20ac607506b87ee15ca834c3f7037d419e1fb80f6a0cb0fdc24c4f418de20cac7a050638de219047c14f498de20f047a450618de20a345a3505f8de20e0c46c505d8de2232282dc6f1076941663788998a0af1bc422d50558de220d2829c6f10aa5414637885d4a09f18f41ef8bbca09b18f400a8cf0a09718f43318b46961718f43768b0aa09318f41348ddaa08f18f44ca8f02a08b18f44ae8ccaa08718f456f50418c7a20f281fc63d05b940f631e8738a07718f40ad50398c7a28a281bc82f05720cf281ac82f0946147a819c82f14c2328a76fca730e3210b40c24efd94e61c6477e8edea06321fc4d78c6ea05f21fc0088c50a05b21fc5178d40a05721fc2f98c32a05321fc1688c0ea04f21fc3878d1aa04b21fc466502390fe1342810c87f0e51407e1548f40a03b2bf47a0501b917a376a80cc1711bb5405e3cb8ddaa02b03e45de50138b6e2ef2808c3691f05403e2d68f82a01b0d74678500b84ce2de2804c53d16f1401e00c8f48a00b26ac7a4500382aa3c0a800c5291e05)))) (q (q (ReplayFast.packedGroup 6 0x4664713524996662cb47df524795ae3dfa922c6e71f6d490e2b59112a48330045ff8d1aa2e740d48b98ca2a47f279c882523d96762d0471a8c9ea47733cc6a68d47246e32fc5bf92398816447291bce791ce145ee6048c6ea46b41ac91a8d25075245ec7bc52359c6e294c60d913f1fcd45ee380906e9f03337c1e982c51f0132a66358fcc98ff32c463f8ca9204d48ce7e39233233e36cc81a90d5146e45ea919d0dd1b4640cc5fe8a37193d48c638a8b951dae37f47038658a45f392477687151c4a110c7008e191c2948b671a8c9e999343746d18bfd193d331666285df0ff20a4c08e817304de258429188530bc532966648ca4a42f2c3472e8ee5190e485c9018dd51ba62c1290fc391192d44ce8848e551c6d464686f9190a45333fc88f51e39a2e478a5cfcf271c91488e3638f6ca31f34047ba52179c0237546d9921715020d547338edb1b9237fc8c790dd1c5e39ac71292231b0e3712911cdb31b9237fc8c68fc71b9a2ff486a92231502057c299835521863b6c45390b5173e340c6cf8dc91bfe36cc7e38dcd17fa435459e8d571dda331c86e918f1e2247547318c1f1846463485f90430aea3b945bb8b6b16562c8c58f8ecb1f8625bc09e922b23f248a48288c691cd2104430e8204a453369c8e78d0f245240d4899879518c240aa899cd51184232648828a931b2e3d147248fa511d613cc899522386aa3b6c09e8faaa42f485c6d98dc91bfe46348928ce519ce488c6ff918d231e3f1c5fe8dcd1642342c098812313de3eac3d68aaf16f2411c5e6904ea44725bc86a5217a24646346e48dfea42b18047e152219f56200c90eccff223d2e7e6e48dff1b663f1c6e68bfd21aa43748c78f1123aa398c8c685751d6a2e7c6d98dc91bfe43748c78f1123aa398c2ba8eb51f8e37346ab8eed184a307c6748cf319ee33fc6808df323f240d4691921d1b4e2edc734812b2442412490a8d911a4612c47659223242d48567718d6302a248525cfcdcd1dda04f46ab8fab167a307c6118cc720a23b945b58b2b16462c7c7658fc312de10441028b9f1dd647e490f90f0a457071488f521f98c2487a914d043027a2cf49138f451f56333c6688b231f8644cc0e880c91dcd489e59e8fab1f762c7c0e88fc2a44b308452f87952212441419d8d1ea4472fcc8ae52219aae307c6118b7b176a3b2c8788bf3243f36fc7ec521d9a46475473185751d6a355c6128c1f1abe40b43ca90f0a437437c6e6521986922ac409591ef1d3a27640ef8ef31a7e393290bc49d0e9247ba90ad02d0b523932736cd571d6a369c17e8d5f1cda35048aa8c31229546367e38db309d211c48c652139f5627bc891521189d211c4905520f9c323f24866920d23ea3c9a906ce191f9243340078f26a417434c6e65207a1be481a904cda321ba2cd464f52079946480481952059f8a2b548698b3521ad480e5818b0721f5480659a8e349e233bbc7888eed23ff3f2470051fd95022ed43848557202e33a489251fb8d2a376a8fccdc9198147de68c915aa3eb2c9c66b8feca3e7207c5948474996f1c5465b8da91cd547c67768e8b1d9608647244c2f982631d46178c25183e353c78d8783204a40b46b187e12202353c63a8bfd1806308461188331e3600343c1909f214240c4167856b0cb61ee488551ef984a30840958e5a9d2b15d474a51eda3a647648f38da91c4947ae5fe8db323ba372481a8dff23d3043c86a51e7989647965ca8df4a3c73efc74b84c721fd477e8dc917723be389a8f0ce2f1b92399c66091df82d639828eecfc723b737246ff519f9b4a467c5818b0721f5476662586591bf72e546fd51d79d5a38bc0138c82a3ab312c70151d39dde3c447768cb523a33f248db4e039c62380a8e7ca810aea422c6d38eb5004e343c80d51cd972a37f28e5c013195a1e2c83291c99a462ff48e3ce37230e46ca8e2cc4b238a380e5ca8e02a38b38c48bbd1771cc5470e8ce8ad516862d0459d91c32382467a8e1d0df16822cec8c851c1a06a43645fe90d2a37f35a404185c91f3546f65c98b8d230a43328ddcb8d171e3dc43cd8f6ea32340cc6518bfd1c6946e65a18b41231e46e459d8bfd193e30145a190dd231e46428dcd19f1b4546de1168e5d0c9246d6706917ea367348c7c351b1a34236ba8d7cb3b193e46745a18b4121a63734650919f1c3e38d48d6c6491c1946ae8ce8b4121a640cc81a8e35194246a67058e1f2331469e5fa8bf71c6d46965dd8bb923473ad473791a198d236aa8cfcbe123212f6e73c8e711c162d0459d8db3231e37fc6e48eb7197245f68be8e349dfb3bf45ed87190e6a06125edcbdb1609467678488791d62382c8cdccb92333192473851979e6238ca8cacb43167632e46d886491dbe39c486b8e0b10f22b528c9cd2317e632543ca865522b946466e98db0a31f36cc5a08b3b1f8e46368bd90d4a317352c88451899c6e3e1c8c3ca53228546160c58b771395460e36a84a91d9d46066a582a1052e44246da8ed2a2ff2d0459d8ca6a2fb437c8bdcbfd1b9945e65a28b431e261ebc12b8da0a2ef2eec5dc85751c7545d68ba8b4316822cec86f8e35180e30145fe8b051b9a374a8bacb43167636cc64f917398022ffc8b8cdd316093c1643c8b4121a63f145a18efd1dbe36cc6d88e34993b01b429889a114e61c6415c88970f32327272bcd751a56) (q (ReplayFast.packedGroup 6 0x4f47d5532b9b0e2e047178e670f7a4a52994c3491bba389c993c2a1041644146f680071ef63b046af812b190139162ee889d1c894c967388649045a3f247768e2518d631b494c532390a639ca8ffd1d11ce647fa990cb3b263739c4324822d1f923bb47128c6b26354c7e6878fa4a5cb2cfc59e92ff1dce333c972531d967e2cf413192ed25de095a98dcc6d25394c6695992dca4ff32845f28e2f25a2399c7768a811f9208b43248e7124fe382c77f92f3a1be40d28e8c715088632bc7458e7323a12d966508be521be40d46808ca722fe4c5c5b29125224e3ddc5b8850116be047c37088731d0e42d438492f31bb54c5e0af907f0dc23ddc7ac86c70e123a1a5b2cca117ca437c653903516ca3404893531596fe340489252e39eee3d6436392e2a627335440f8ffaa6231804763530f9b963ad2986cd63026642c47bd530b8a4639f2980cc0326014c265c78b8d1ee12d763de826316b94c1e6508be522fe486c6018e24a56332bc6508e791d6e2f6c1168fc91dda389460192b0a60b4b4496d8e70a6074b3c56a8be51f8a435c86f8c0317fa382c869930196824b7297fcd051ee94bf666692a6a5f70b3c7de52f984164bde8898db524c14bae73b8e2f25d6399a97acf231f514bce6778f72a5d33bb473b8e2f1cce287474c8e0719864ba2978cb3f167a098c9678ad517c64bb464e92ef999e2c9c93552ed83a23b9a975cb8104c61ef45f18f451eaa3b9c58d8601163e2cbc7e14c2b9856329a974d2e90d8e13846d590d11d5a1cf43848c8315823d62974ce771c5e399c50e8e071986110c74c8f711eee1c242918ead1e4e36ac30b89f119052d767a28b5d1dcd4b9e1059260a5cb074412b52c781aa3ab49638daaa5c736ac3848eaca5c3340c71491251b56009c75652df98124b767128e7125b73bb496cc6491f9208b2940cbe51f8a39c494052d79c2a08b2938cc031986110c61e8c371dda3c9c93890d0a5ab41fc59d8ccd1a02411c8928e29178e2ef2969cd3f1ef54b466d48e071c494b3e5f28f091d613d1e7e48f899c4a3bb2722cc39186e39147c44f459e8a2dbc7a352cda4de380c73391771c5e39c473b8649045a3f247768e25259731ac6368e94a5932c847aa52c796fe4b160919122a5871a5495d52c1915e433295fc4b1257b345c80b52bb999a2ca47fd52b9976a405a95bcccf04ad4ad68928b831ce2389a952ca8118da31ac94e92a4a56731b46358e99255a36ba8dacca11b662f9495752b1a56230248da8e24a56332846d98be51ce2382c957ce35166a486a737ce6f1d6a4ab65db8daaa5572b5486c903525532cd48694f2996fa3ca2953cb2914ce3fea952d2a516fe448a952d29d15022dfc09191251b5633a46738da7254703547fd92a196ee405a94fcb7f12de448a94ec5d907424a666d58da69c7b3f2470c8d8f187a30dc71e8e591c223c9c2e889611c2a4a64641529b987230dc28e8f88a53330e461b873312d23e2294bc16b1dee4a444539124a52b04f47a24e459c8a441a949d26f1c0645dc942528da4de380c7318b871692329c946813d12de4a4489183551db63d12948c5750bb20e8471d528f9c5e399c54087bd1b522e1c6508db317ca4a3471a8e0b1ce219241168fc91dda3894944912313de3d12946c7bd170e04f47a2528b9b5e320c6af820b22c24a0e2d48f7aa51339dc9448e2ea50f4a145408b7f180625bc73891230c9208b47e48eed1c4a39dc8f28e2f251317641d08edd1d3146ae5fe8c031986110c70c91ab169232bc93e92891d6e48dc1168e0b1f92329c7768c2b1c4a1ef473b8e671c5d4a26650928917ca437c70592850f7a4a1c3248e70a51340d460192891a022dfc6018cc3088638643de8a811856446c93f89ef0c923d2c941822ca513399c7178e771c4a3bb47e4822d0c9249fc77f8eab18554a1e6018cc3088638645fe8be5045a43347848b231d6249a486952859806399c7178e711cee37be3248e251bde08b2941cb23219946ae9378e0319422f945a0919d17b646ac8bb90d31a021ef45408fc524fa2e1c88d89ef1e894a0670590dea4ff2f945fe8ca11b6638d47388e0aa4fb2f8c6e0927b9dbe2c0c5838b0922dd49e6667926aa4ef437c7388e0aa4e349c470851e59892479293acc031986110c70c8bfd19422f9473b8dfb24ea49bc7018e631806330c2218e1917fa363c6578be5187a30dc7089277236e46ac7e48abd013e3bb48d2927121a149de6c78c37187a38445a48c0319422f947128eed1f9208b43248e711c16437c6538fc5206a2af404f8cab24e2370459e8be31dbe49bc7018e631d6a15d43de8c2aa4eb49cc08b91ab206a389486f8eed1c163f247688e70a4e7330c2218caf1dc63c9c8e8d1d11c4949c66b1927098572e0409e8f44a4d32e0409e8f4aa4e3106c09990b11cb2142c6ab8be31a9e49c418e8975190245546159268a4e3353c7264dfb8cb249bc6248dfaa4df32bc7778f111dda4742936cc3d186e359c7d1526b8b423fb2934d07b19be459a701cc491c05499e5ca8dfca4cb3eec931d0b5114d49861509104a4bf319404190e8a4bb301c6029026a4b7467456a8b4316822cec8b990d3180e30145fe8b0521b2374a92cccd11f4d495e7568658a4ab36a432c525380da3c4c83b52518e12176480b524f9aa64412926c7bd170240244408f42a497) (ReplayFast.packedGroup 6 0x4a24892536f9b76452a9b6c88d1e954dae7e48e1902ce0e4c70a8e730ba20bec7b85369a65639dc7178e6715024a248915367a1a63f129b2ce771c5e4d9473b8e0b250e48dc7388649045a3f249958e071986110c70c8e2f1cce287474c8d4f1e361e0c5758db91c364d8c793920d0a463ab46d78dab1abe3dec2008e15091a17447285365990639dc7178e671c164a1c91b8bfd1ce219241168fc90f7a361c9b2927d16462e047aa5365a65639dc7178e991cce4d0c7568dab13e228747038cc308864b3c56a8c3d186e3f1486986c725c63d5c04f89611b2240dc7938f2d1bd238429a1c709176a2b049a1520d9c164a1c91b8d4f1e361e0c9958bbf0e122ed48fe8d87259e2ff493e8fc521a62cfc59e90251cee382c7388649045a3f249958d951c0e330c2218e191c5e399c41c84cd15aa2f8c7939101241a4b3c5fe927d1f8a434c9958ad5165645746919037022e39dc7178e67167e2cf413192cf15aa2f8c5938c9d03a23b9a906c475241a285c64e8e15066601cc7398997151a4d829b1cc3d186e349c6b18f9ca6c30bec7ad51fda65639dc7178e670f7a2c8c5c089e31ea94a1e5fe932b1b2a39dc7178e6715023a646d492cf250e2dfc94490d322463f14091927d1b5647f4756535fa65639dc7178e670f7a2f9486f8fc524fa329c59189e324d14d0e6879016a69b328481a8ccd26994c9e5bf92e0a6574cac45791e4a6574cac41991e4a477372c6415339824636aa9a3c9b704ad4cde6b39152a68b3f2499fced11ce14cc69988ddca6574cac73b8e071986110c70c8e2f1cce1ef46c3934b2502192411690cd265639dc7178e670f7a361c9a592810c9208b47e48e071986110c9898f27267e39e48f28263259e2b549a28d8f048e1e8c81b8c83199a34247ba5345a6562d249408649045a3f2473b8e071986110c7178e6726263c9c9678b351f8a434c0d3911115d632b49ad850b23ca2b5461e8c371c2236444a992bb1fc240dc6a6932b165201dc29a804d0a162d248f28e771c5e399c6268c691d5a0b3c28d86951fce3e5c7fd8c4519b2372c9a2531396524c4a9a2cef31f2a4bc61b7913ea69749f45c092c8a67f4cac73b8e071986110c70c8e2f1cce1ef45bf92c92502192411690cd17ca3f1486f8e771c5e399c5408e9916fe4b84641932b23ca3c249678ad516524cfc7568dab1c5233cc6738cff1a023fec70790371b220d24945cdaf18be4a2a99fcb2916fe2e2c5408695176a3fec6768ce7201204c488d52c9a59249f2995d1e510664caa9aeca171d2d4cae8f2932b26ba479499592cf15aa4cfc9a5932b25e22c8c73b8e710c9208b47e48e071986110c7178e670f7a4d129a5d0d7269649f299fd1e526564b3c56a933f266e22bc8f25337a66e479499593471cee38bc7038cc3088639c4324822d1f924ce45fe8e6715024b3c56a927d1f8a40dc869923b253e48dc6c38f2d1cf614d45758cad0f0636e469192cf17fa49f47e290d31f9239dc7038cc30886386453d87b91c2a39cc59f8b3d1f923bb47038cc308864c9c6c78387048e43449a18f26a64f3e546b780c5167e2cf47038cc3088638bc73392cf15aa2f8c61e8c371f2e38446c9920f200a327405e9326a67f435c99f927ca6bb39dc7038cc3088638647388649045a22bc866535b9cee381c5f18bdf1cf6303c9acc1a722214d5e98a9236a6ab22347a253539cf63e849a8cd391e354d3e73b8e071986110c70c8e710c9208b445790cca69b34247ba534b964639dc7388649045a3f247038cc3088638bc73387bd268949c688d89ef1f554bc69678bfd24fa3f148698e771ce219241168fc91c0e330c2218e191c5e399c5408eff246e4bc453d8e14a5e34b3c5fe927d1f8a434c73b8e071986110c7178e6725e2363c43283f508f23c9c6418d27021649c29a4d2d31f0d4cfe5918e771ce219241168fc91c0e330c2218e2f1cce1ef49a253399cce364417e810b1b5e3c9c5da92bca64f26dc7f84bd59cce2ddc595915d1b220bf40858daf257a3c9a99bce7723ca4cac99b9347259e2b5493e9037115e4b3c5fe927d1f8a434c7388649045a2f545bf8e771c5e399c5408f091d3225bc970911b190633cc67b8cff069232fc9938e0e97ab48dc9678bfd24fa3f148698fc91cee381c66184430f722f540628e7297ab3f2473b8e071986110c3dc8e731c3229ec70a8d871dda38bc73380f117aa363c1c3824721a24d047934bd59e5a2bac6568e7b0f0635347e48e771c0e330c22187b91ce6386453d8e151b0e4b3c5fe927d1f8a434c59f8b3d1a4638bc73380f11d322b545f18f951ade2f546d58ead267a2ed45e3933902163c9c9078a17267e32729a3ce771c0e330c2218e2f1cce1ef47388649045a3f2459193459702361c3dc8f4b111a39ca9a1ca171c5e399c0788e071986110c9678ad517c6483c7af854b19394d061388a171ebd4cfe4db8f5e97ab2f4c5ea9004a67b361c7768e771c0e330c2218e2f1d5a0b3c2b58bb5178e4ce4085840d1e4e3f9c27981b119064cee4ba90d0a67336e47178e67099a381c6618443187a30dc8ae8e11165632ec793533797ca437c7e2927d164632845f28bfd1b6638d47178e670f7a4cba995cbe51c16437c7e2927d1cee32846d9921b17fa4cac71a53359a963c6a999cf1b2222352c6ef93319cc2389a997cb81265b))) (q (ReplayFast.packedGroup 6 0x13147508e4916722cdc6698257136e295473b8e2f1cce20e47038cc3059e265c7ad8d93129e4cea94dcc8326863ab46d589f11ca23d5c6c786d510a62f5c7c28d9725364d6c716529b896e4a6c9b28e489c5b39dc7038cc3088638646578eb7045a131470a53658c6639ca9c2cc5f226f357c8b050b19cee38bc733816b1c0e330c2218caf194232c45f28eb7246e08b47058fc921be3c9c81a8d631b9635540a8850b0266384c8588f871ef6233c6cb8e2716fa44da971cd871cee32845f292e32436382c7388649045a3f249b9923726564d7c7038cc3088638bc74c8e67270a39dc9b98ca117ca4b8c90d8e0b246e4cac7178d4f1e3639ec71f93651b221c246d78c5f1abe454a9b2ce771c0e2f7c9718be326be4dcc6508be52436382c91b8d4f1e361e0c8148b4b1ba239641e481a71cee32845f2921b1c1639c4324822d1f923bb49958e071986110c70c8e2f1cce287417184cd1d3236a49678ad50c6613147398e1526ca3c9c6e590d9147239447b88dab1b26253c167933aa70b320c9a18ead1b5e36ac62f93851b22148c7938d671c5a454c0998e7b26a249b29c2d32b13e239dc6508be52436382c7388649045a3f247768dcd1c5e399c50e8e0719864b3c56a8e511eae027c3b08d930d8e436486890d31e5a0dbc0d386e720de0f229bacdcb1e654b8e6c392e326be2fbc73b932b1c5e399c9ba935f0e3e39dc717932b26be2fbc9718d4f1e361e0c9c28ed11cee4cac9af92e31a9e3c6c7038dd11cb21e0c5f78cc308863f24974937d1f924cac73b8e071986110c70c8e2f1cce287431984c51ce6385417d8f711b1e48329bece771c0e330c221932b26be2fbc9718d4f1e361e0c7e492e91ba239647e48eed265639dc7038cc3088638647178e67143a0b8c2668da90c6613147398e1526ca3c9c9b18d8f13a24dec7b84ed19da22ff45f28ca11b6639dc7388e0b1c6a4cac9af92e31a9e3c6c1e48e2f1cce287474c8e0719864df46c78e511ee236ac6c984e105f60b3c2b5907112ea43443198e8aa6fb4df45fe8be5194236cc73b8e711c1638d499592e326be381c6a78dd11cb232b478d83c90f062fbc7178e67143a05ac66184431d323bb4974937f27014df69af92e31a9e374472c8cad26c62ff45f28ca11b6639dc7388e0b1c6a437c9958e2f1cce28740b58e071986110c6588dff0c661314724937d167e4cac73b8e2f1cce287417184cd1b52174450b8f71230a3cc427082fb21754df67718ea105f63dc451c839f26f94dd664193431b5e317c9ba8d91270a4d4c8a987831a763c6a9bad32b1cee38bc74c8e6726863ab46d589f117fa28747038cc308864b3c6508e511eae027c4b086c7194e434c70590351ce2348c79686490f0608b46dc8fc926ea3c9a9c2cd910e1245746d78d3f18be45829c1cc5f220142ee71c90ff217614aa9c0ce511ee236ac6c984e1059e15ac99dd33b20e14dfe7768be51ce2382c86f8443196237fc6508d8f26c63c9c4f5811726fb434481a8d232366233c7ca8e2723fb01147308ddca41b17449b18f26a6ef372c793537b929e43429b2c5d1142e3dc48c28f31129e2c7459990ff21763fe2974cd910a4645746938f26a5c7361c5fe8be5194236cc73b8caf26e648dc7058e351d6e08b49af932b1c0e330c2218e191c5e399c50e8e9925c64dcc6578eb7045a3f249af8bef1cee4cac7038cc3088638bc9748d910e12148c6d78f2718be357c6939364a5d32ff45f28ca11b6639dc6579373246e382c71a90df1d6e08b47e4935f17de4cac7038cc3088638647178e67143a3a64974937b26e632bc75b822d17fa2f946508db3246e382c71a90df26be3f24776932b1cee381c66184431c3238bc7338a1d194218cc2628e731c2a0bec7b88a390ba20e7c81a8f2721a235549b18d6312ea4ddc099537b990236ac728937b194228e42e890351e4e348c9b1809726f14dee2628e14a5c7320c9a18ead1b5627c497152879ca236aa975cd2714664de49b152e3a5c61b542628e14a6cb38b48a553799f42142a974cfc91dda4cac73b8e071986110c70c8e2f1cce28746508d8f25d23dc470a84e1263a434402f9034a6ef42c47265373a65639dc7178e991cce2dfc944936926e2048c6748dab1d5a1c2495c535f9cee4cac7038cc3088638bc73392cf15aa4d7c9538a67262633646738ccd26e24dcc94090370c9239e46a6822d1f923c9c9bb9374a6e74cac73b8e2f1cce1ef49b9934aa6bf38fc73b935f265638bc73387bd259e2b549bc932b1cee38bc7338a1d1d324b3c5fe93651b1e4bac9b28d8f1cee382c9439237265638bc7338a1d1d32353c78d8e7b26f64d946c78e771c162ff47388649045a3f24776932b1c0e330c2218e191c5e399c50e92cf0e12483430b89d11c2a43448fe848d24fa3dc47e284e121a54dee7568daf1b56317c6af91531b22361c72852eb99064d0c7568dab13e24bac4f188d524fa488c9b352eb9b1e39dc7058e710c9208b47e48eed265638bc7338a1d1c0e330c2218e99259e32847ac8f7725c6148c08390d31e4e43447e2819724fa4bac81a5379a1ae49f45918b8113c63d529bbcde91e354dd69958e771c0e330c2218e191c5e399c50e8e99187a30dc6e58c8326863ab46d78dab1ace3e746c789911ca2123470a537393c649f29b8d32b1cee38bc7338a8116fe) (q (ReplayFast.packedGroup 6 0x37ea802c715088638646578e15236e48ba9bccd2317de300c9718633098a474491782fb0daa17447ab8eb524e636449bc8dcaa4ff20e42668c0325c61c542218e190c6613148e8927f200a39c470550059502348c5bf8bfd194236cc6588dff17ca38d4738896f018a0bec88d900519e633dc67f8d6f1bba389c15088cf226539565da91cea65332846d98be521be38d477f9034a4ff19241168fc91c2a4dee7768e25171e2d0c5a28b93237a3cac2d08256a357361c9718b49260649f4591926f1c0642c47178e63256246ac9bd8b7f17fa300c971926f1c0632846d98cb11bfe2f9493f857522ee4a147128e0b1dda38d47e4896f24d208b43d6864920fe446c6798d0319ee33fc9948eb4a6f737ec72a937a9c8b2a4c722537ba2ee4a14705928c9cab2dfc3de8f54a4ff2dfc97187bd1e9622343dc91d0a163361c5fe8be5194236cc6d692e32632382c71a8e6715024ac485891b1253d42c6858927f1caa37ea8d8ce99074217648d84e5598064b8c6d68e251dda3f24116864917fa2f946508db32632382c71a90df1cce2a046588dff1dfe2dfc4b79035223633cc6818cf719fe320c6ee8e2706920a8446791b31caa3b1293fc71f24fd4e0e5c18cff1c514c9e65888cf1c4e2e0c67f8ba4a4ff2fbc60192e31b5a38947768fc9045a19245fe8be5194236cc98c8e0b1c6a399c5408e991aae32c46ff927f16fe4c9c4b78d231906446c6aa8cf719fe377471382a11a56233c7628db710661e541ce8db9204a45748158dcb270542c65fe8be5194236cc6d692e32632382c71a8e670f7a2d24981927d170e4a529b4c2971da54bae6c78bf30daa17449758c82a703359c793537f8d9a49b2947c8531eed4d6e86b927ca5d74bac79352e39b0e4b8a9b9cccd1ff54d7e48e8f0ca65732b48d952e3a5c64cac73b8e071986110c70c8e2f1cce287474c8ca117ca4d7c38f90cd1d9608b43248e711c16437c9b9935b25c64d7c73b8e071986110c70c871f219a08b43248e711c163b2c9958e2f1cce287474c8b49194e4a3c73b8e071986110c70c92e326be1c7c866822d0c9239c47058b49194e2fbc9b98ecb1dda4cac7178e67143a05ac74c8d4f1ba23c6c6568e590f060f249bf93811b224e148ae8daf1a4e4da2947cc83251e1b5426290cea51f4dc47bb82fb0c6639ca9add35b243646d40d5850b0dce069c888878315d60f24656928f17ca39dc7038cc308863864866822d0c9239c470590df1d963bb49958e2f1cce287474c90b126f63b2c70c92c7098a433a9bdce511ee236ac6c982cf1e1a4dec838528f99064a3c95080d5266e317c6d7528f9d96386404f86d512c240d48678f271a9a0de474d52c7994228e42e8937720694dc656089f11db94da644d8f26a6e72f9473b86491ce2382c86f932b1c5e399c5408e99196237fc6578ca11d6e4dcc5bf928926d24c549b8840b19e6339c67f921b236a37747139035258e1b9c15088cf1ff62cac6db535fa5c64cac73b8e071986110c70c8e2f1cce28743de8e99259e2b549af928f26b6142c3f58b630c9208b47e490cd1dda31847508b3526963f148699287259e2cd47e290d3034e44441e487831f924cac73b8e071986110c70c8e2f1cce287474c90b126d64cec9678ad51472174494d533b82ce3852943cc83266e4a846c788db013e1d847ab903721a2364c1b78cbc9d4339dc7038cc308863864971928f16c6192411690cd1f924b3c56a90d724fa38bc73387bd1c0e330c2218f45111a0e4c73953379b220d1406a8f27266e36ba858cd9101aa4e146d7536b9dda110c7288f711b56364c167907107264dee4ba937b1ce54a6e9bb903696c739dc7178e670f7a32845f292811ce24d2c705921aa51f4b8c9af8e771c5e30ec61b928f18c22fcc5b192e326be4a3c5f98c6117fa30ec61b8d4f1e36003484d8de5047a36442368a3319020b3c7de820b1cee38bc73387bd194236cc6588be525360e4c9958e771c5e399c50e87bd1c0e330c22192cf1f923c9c739936b21a63f149aa927ca53708b43248e711c16389c86f8e3516fa3f1494a927c96c7320c5b18d9126a60af411e4b6397fa4cac73b8e2f1cce28743de8e071986110c74c8ca11b662f9495088db0daa3d5c5b18e1902ce38525b1c22d0c9239c470590df1c6a3f145b18f4524f94a867288f591b562b04756528f96924b8c73b8e071986110c70c8e2f1cce1ef45f290cd045a19247388e0b21be3f14615927ca6bf4cac73b8e2f1cce2a043de8e9926be39dc7178e670f7a32846d98be517fa4a3c91b8e0b21be38d47e2927d17024a529afd35f26964a0473c8b7f25124da49639371024633a46738dab1ff64a84756535f9cee38bc73387bd259e2b546508be52436435c705927d246e2e049b489ef1e894a3e5fe932b1cee38bc7338a811c0e4b3c944929f21a63f14947927ca6e72d249958e771c5e399c5408caf0c923adc7389289253e382c65352e39b0e4b8c9958e771c5e399c9538ce719de299c5a4937326be0f5c50e8e071986110c74c929b25c64cac73b8e2f1cce4a9c6668ce719b24c4c5338b4926e64d7c6ca8e0717c62f7c8588d4f1e3637443c183c91cb240948148e3f034e3a849958d951cee38bc7338a1d1d3230f461b8d631f463e748818d8f18d24a1a750cf33270a31bc7718e771c0e330c2218f270c66) (ReplayFast.packedGroup 6 0x353c4318c8b1f794d0659f8b3d142e3344432904525da095a9b3cc0325c6348c9b38d8f048e0e1c939934119554d9e9468d4d1e5a2bac6568f951ade39ec29a87831b72416c59f8b3d25c630f461b93671c223e5c9398d9319ae401c12b80bd23554d9e9468f2d15d632b46a68f951ade39ec29a87831b722cfc59e92e3187a30dc7088f9724e6364c50b9007208a06d49b38256a643300c7c48d9105fa042c6d39273176a32ea8d5c9b720bd4d9e4db8f5aa5534b3c7e292a92605329e3de92e31f124d2c981927d164649a46538e0b260a37ec3de92e31f124b3c650930324fa2c8c5c08f4b24d222348698dcd18061ee48e8534ba59e2cd49b3934aa51b4b8c9468f890e3e361c8d58be52642382c86f8fc524fa2c84858931b16764b8c9588b7f24fe3b443a387ad01aa41fc9628e86a1634c847058be521be3f1498d91ab24de380c73192e3251a3e2495892910e3e1ef46c3927ea6434c6c8d58b3b24de380c73192e325622dfc9669321150244948918ce919ce048c9519324a57b399c95e8dae99cb339409181311df62f34743531ba636361c858531ba51a4b8c38f8f88a1634b8c858931b181237bc8d5928d1f124ac493f87bd1cce38bc4578dfaa6374b8c85891b51c164c146fd92e3256246ac9378e031cc642c48da8e0b259a1ef49678b3521a63f1498d8d8724fd4c6e971928d06b63e228d5d26f1c06398c97190b1259e2b546508be52436435c7059305259a2a048d58dfb26364ba494692e30e3e3e22974d27d1b0e382c96687bd18124b8c9468f89072647444468f44997b33fc892529b919e36da8d5cd8723553e2638a84431c3243347008f88a35732848588be5243637348d592e3251a30244578f88a0df231483751ab9c164b3496791ab21a54a3685892e3256249bc7018ca117ca398c946929b259a382c90d91b51b0e299c5f2926f1c06398c9668e0b21be4a448bb85751e0630245338b2925c6328461e8c370a6641fc84590470dc233bc66c8cd5199a3d5c7ac9273206a364c1928d8f19560dbc9b28cbd1b4e1b646b38db91f394b9e6ff8cf31a0633dc67f8eb51bba4b9c7134ed1a4fe49f45c38ea09e072ca45bf9125224633a467381231e063ff47439365976a406a750c7ad155e41fc75090469c5b363c708529b95024a349378e031cc642c497192b1196237fc6508be516fe4a6c59d92a72626324466c8ce7199a4494714916d264217648d18e0b21be46d481a8c091aaa38949398eed1b9605447e4850b045a384c3248f95118a377294dcd87259e2b5485890d70f7a4b8c9588b7f24de380c731928d15024c6c6048ca117ca486c705933b24fa20e42668caf0e3e18cc26291d1200a4dec8db92dea6772c8c7aa536b96864b7a98dcca121622f9490d8e0b1b9a4b8c95887150886386496791af21a64c6c94f528d9b0e4a32943d07f1ffd3a86673912496c71a545948ce919ce4a868fd8ffe9c57340488d532798124c9a946d26f1c06398c85892e3256232845f2928d1cce4b347178e0b1bf6486c8da926f1c06398c5f292cd1c16437c7e28e2b106649fa970c81f19aa411a715cc0924de380c73192cd22ee15d46508be51c16437c59487ad16fe2abc96a903520fe1d1c9718e251dda3f24116864924de380c7318d0b1c56446c71481311d0e1a545da904719da2de2715cb2925c632c46ff8c3d186e33cc6738d0319ee33fc8238eb51bba389c6c8881f0692082c9398e111c564982993d17f25b94a3694692e3264e4b8498288331bf54c9e97192b116fe42c49468c091bde1ef493e8b231ea94dee38a84431c324dec7e453379b5a4c62970d2e325622dfc6048a8102d642c46508be51c16437c90d8b29262649cc4198dfb1c5e3a649708c83266e1a549618ffb206a33640a88dcb264e355495053379c5e2a0474c92e119062f9470590df194232c47568dab270638a47138cf319ce34047fd90351b22054494552a19f0e4b1e709850aa6532d0c96e4defa59e2b5486b9281167637ba9bccca117ca437c90d8fc526954a3685892e3236a382c982928d1bf549fe93e8b87259139166a88e44a51b42c465092cf0f7a46ac8698fc51b9a20cc9a551aba5c64ac45bf87bd21624b3c56a8b3521ae4a54419927ca1634b8c95890b123554a164908caa9c7715d410488f51c7546ae6c391ab24de380c73192e318063e245a4930317fa32846d98be5250a4b8c6018f890e3e4b8c5a49303251a49f2942d177250a4a44705871f1c6a49f494f83551db630aa946c7bd25c6300c7c4839323a222347a251aba5c6300c7c48bfd169244cc733871f235544ce71788af1bf546ae3de92e3260649f45bf8ca11b662f946d693191c164a5471a4f898e2a110c70c8caf219a3b2c8db8f88a4a32ed49285193919e464a858d0b11c5e46ac8998dfb0e3e4a325b2d3011c694a369718b4926064ac493e89e3164649bc701928d170e1ef47aa528da2ee4a14705928ca26722bc8d5cd87235649bc70190b11c5e398c5a492e3256232845f2913316ca49bc7018e6317fa32846d98be524fe15d48bb92852522382c71a929f262e41fc370937896cb2d945bf8bfd18064b8c9678ca1150220e49948e0b2602434c81a93151a020e842ec911b264a06d44f78b8f17263ce431991d096cb45dc94292911c162d9486f90351472131491751339066))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc262883323a240146fd8e2f26fe40d4971930119624d2c5f793791c4e2df4691915d1d322cfc59e8c03107205ac9908c69012e36ac939933b142e3cea990d0251b722fbc6588d2322ba44046e58c8324fe4de47134f3b936e47d412b533b818a1f540ac8f5aa6ff300c971931d1b1e11e44328c8326c649ca9bcc8cf1d8a173c7db527f9a0e201c8904defa51a4ccc658534b9b0e4d2a954cbe51f8a4c0c95490df16764b7c705534ba5c64d2c6048bfd1bde49f493f93790f7a1d1c82c8ca117fa2f949378e031cc64b34705921b16723a449718f8926fe4b8c99d905b111a265c3218f3aa6770e4c8ff537f82ce40129bcd2e3269630245fe8def24fa2e049bc8f5525c6382c9b590b1163e095c3008f449917027c7ba527fa5c64d2c6048bfd1bde49f493f926f1c06398c9468ca117ca2c8c64587bd0e8e2abc843857522ee4b340578e0b21be486c53392e1208e49cc6778cd9199a40d4639937f0a1639ec7544c8ba6962ff49378e031cc6322c971934b24fe4cec990932726d642c49718d85251a4b8c6048bfd1bde49f45918f091eaa3d140d38b851c1e352c76992c90f0636e450e80f116464b8c9678ad5194230f461b8655072647444c182570b423fb48fa8ccf24e643647088d8f032e4c249064d8582ce4012990d2e3269630245fe8def19422f9470592c92435322e9668e0b26f14dfe6e5937f1d6a369c560936498e72ff46ca926f1c06398c9468c3d186e3aa43c18db9204a372c75a92751b1e38447ce8c73220549d67288f5915823a1a9c3ccd30b42332c800520d9ebe09c4655533ba6764d2e93f926f1c06398c97192cf19424aa493e934b25c64aa493f926f1c06398c6508db317ca48349c3920d25c64aa49678ca124ea483497192a924fa322c93f5275a4ea1ef497192a924fa1c54221932107263d1470085131b0949d686992c91b994e1e2ba8e67259a38bc70591b51c6a49f4971938724ea059c802534b97024d2c9378e031cc632846d98be5185632846d98be50f7a4d043de8b8125294d0671a8b811eaa4b8c705932916322c7c12b86011e8930ae9668e0b1c6a30ac59f874720b23a449718f892682416c09e82fb132e3ce29a0c39323fd4d2e8da934b1c162c849668dcd0f7a4a548694c2b9c162d246155275a10e02bc03490b9216a2abc81e874720b22cfc5f98c0317ca382c86f8b231b2a4b8c93a8069216a2abc60192e31942349c6919273268240d293ad2751b2211b45198da724e62ed450b85d10ab23d7c7b881471c7149d65f28e0b21be4a346508cb122ba1e0c78d8f2d1a9640d493a92e51c4d4e1e6019320a3ff1c5422191fe9b0b39cc7e44c8b99164b8c6c28bf318064b8c32a839323a24b8c70593291e121ef4591928d1eaa3d145c28b1b1306383c12b8d4b0b423c6c9c38fec99172fcc3de92e3251a32846d98cb117ca437c71a93011916389c6a58f1b0f062d7432a915c9b0b059c80253878f0633648ae4b5d98064b8c6508d271a4649cc81a811716b9483697192a924fa2c8c9378e031cc64d2c97192a924fa2c8c9378e031cc632846d98be5241a1ef43a387ad155e421c76d857522ee4b3483e903d015e382c71a927d18064b8c7128eed1f9208b43249387027a300c9718e25164649fc6ca926f1c06398c61e8c370f062bac6dc8e1b1b0a01cc0ab91d105f6331417d813d0e123dc478a8d8f158233b2662cda71d0e33149c290071b223992662ceb513e23c547bb8cc51b2238b26c2c00d21521e0c59f9059180649fc6ca926f1c06398c97190051ea6361471c8ca71b4e3a1c36392851d6a4e146c88097269a46129c3d28d266632c2906cb811ea94d2e97192a924fa4b3c65091b51c164b343de934b24d2482a768cb3f167a416c82c8709176a329c23a8e390b420bec12b89b7132e3d6a676d0071d694d3650b9272a50b1b544f88f76994f1c245da8284a6674ccc6ff532998064ca299dd2e318122ff46f7927d1f122e043de933aa4ff361c93f8e671c5e37ec4578ca718124b8c9378e0324fe45dc7128eed1f9208b43248bfd1bde49f46508be51cc64b34705921b16422e2c86f8e671c5e37ec2ba928d196237fc61e8c371f124a145c081a70e8e2abc034911120a642d43c18aeb1b7232b49709273269a38446c88953208e369c6768cd919c2339c6668bb51f3a40d477d8d3b1f2a3bcc11181311ade3b429bec4e522ad4ba659d92de9da33dfc6ee534d9b1e1e8c123934d1d6949fe9718ca718122ff46f7927d0f7a2e049bc8e0b26d642c47aa8b1f04ae18047a2531b98323a3a858cb4525bd4b263de927d17024b22942d2e3194e30245fe8def24fa3e245c08b231ea9329e6c38ca725c64aa493e8ca11b662f944578dfb1c0e38bc9828e671c1638d43de932099172e1494a5321a5c60e4c9905367a6de3cb2990d1d10a263d12653cd8725c64aa49378e031cc632846d98be5194e15d47339177259a38bc7058dfb236a4c8471a5007a51a353c9718c031c4a3bb47e4822d0c9232c46ff8ec11ef6357c640812b12ea3774655887703de024c8035321a4fa2f9470590df25c63e24591926900d242e485a8aaf207a3b6c3a3813d1806328461e8c370f7229ec8e8900526424d9c81a934124e6322c7088d8f05164a147734c8ba51a3134624897d0a1637948558e7b26a63c6c8888c311a96) (ReplayFast.packedGroup 6 0x35449458d511a4639dc7038cc3088639cc61e8c37177e320416792c71cee38bc7338839099a4b3c56a8be3195e2c9c64e89b71eb60a947f852c79e4e042c12392c71c2225f42858db91bca427c8508fa10f66442c6138c311f2e3ef463e84cb0cb54a2e7568daf1b560bf499d827121a20e1c9458d03036e4472657ca17176a12c423a52c7987a30dc1238f87258e38426c2c3451ff5472e6a68bef119e4c748c08ed3239600347299378a6bf3d6c401900ea63328e498452e3919e441a9a5d34b25c64c649a592e326be361c6c28c09269649bc7018e6325c632bc63992cd099a20e438f863323fe4dec8db92de98e731cc6508be51c16437c81a92bb1b0a30249718e0b22fe38947768fc9045a19246508bfd17ca486c63990df206a333459b8b391652361c9378e031cc64a346588dff14ce28e495390471ffa15d427e880524ea3ad472892ff256e353c7348e271bba239497c52bb994236145fe8be51c16486c604934b25c637bc73392c325764c4c6d78d9124e6359c999535f8e3e3e2298cc4c520094cce733816b1b0a30249718e0b22fe38947768fc9045a192462f93331cf6454a639cd871b0a30249a5926f1c06398c9718caf18e62fc498c92cd099a20e431991ff26f646dc96f5319a69631cc0748537165630a498c8d871b0a2ff46508cb117ca382c8bf921b14ce4d7c2ba8ea30aea4a346c28ea915d64254656800d1ca639ec1e48783034e36546a68d811b0e4d2c9378e031cc630d45f18c4d23023b148838f8112be082c75a86d5246a33648238ffd09fa49d291ace371f0e40b41b792351ef2359c74a4ea39c4e2df475186d524fe269483e86e124e93a8e533928d1b0a4d2c5f88ea90f0640946dc8b2b1b2a2ff4604926f1c06398c9718eb51b9649cc7998a170ba233549c290031b4e3a8c74b535f99422ff45f2921b14ce45fc9468ea915d632b40068f251cf61e0c6a68c09186a4b8c5f18a1d26264a9c9398cd91c6e3e1c60d88c506de363c7c08cab1ee240b44a78d6723fe4d7c7f04c739b0e3614604934b24de380c73192e3195e31cc96684cd10721c7c31991ff26f646dc96f4c73a632361c71f8ca11b0a2ff45f28e0b24362ca45338b39166e45fc604928d26964b8c6588ea9001a3b2472993791c4e2df49c38257038a31cc0b592a719ce447a639c5750bf644e44d2816520fa411c97086e119b231cc9395319a51a35346c08d8517fa30249a58c3525c632845f28be3189a37bc7338dad263248347058c290a6e03a490d9313034e3aa4939878315d60f2473d8d251b7232b484a8dcb1c6e3e1c46282471f0240b46b3917b059e48d2906d34b1bde32846c28bfd17ca382c90d928d269632c4796800d0f063b247298db926f2389c5be920c9bdf38bc4198dfaa41b361460492e31cce05ac989927f247649ca983c6e11eb136169a592e31b0a1c7c7c44d859b0e361296ecc03168a4b726c2cd85269649bc7018e63260e4b3470591b517ca32846d98e3521be45dc2ba92e3241a36149378e031cc64c1c9668e0b236a2f946508db31c6a4a346a68d231b2a4d2c5f78c0324de380c73192cd22ee15d49718cb10e3e18cc2628f1b23fe4014006878315d60bec0628ec91ca636e4812915d195a4de46c88e2716fa37bc6c78f71023e1b8482d907d24fe3ad46e5805f220232ac6348271267639a26f7cb7d1b224a346a68d23180615d461e8c371f2a35bc6f79363012e3e7475a8da719ea2b0493f8bb5231137be6c88d9525c649cc88085d118d23dc473491fd023d483681a920d14722cf459f92e3180638947768fc9045a19249a58bef24de380c731871f0c6647fc17d80c51bde1e0c7688523142e3dc408f831309fa4154862904125923d7a768d2731a4e45746c880971ee2369c08f831310e6431c85a8ed125da2c9c12b4defa51a32c46ff91111bde35e46ef89a50b3a3d22906c4c520094c267b08f650b42230412b52c99e6209c487f531d9a9a2fbc278829723963eda8c4d0c3203147f65228f489b0b4c1c7338e2f1bf620cc9a551d1992e44fa983d2e3260e46d438a84431c3246bc7848ca1259e47440b5934b251a18cc26291ff200a36143c18aeb211e32b49bf91fd21a6373459b8b3914ce4a9c95d8cd919ce334c95582571a9a104479d8e0f119e46048c44d85a60e474494692cf1942361459a928d26964b8c9678ad519421314802931d1e5a43626c2d0d31b9a299c95d8f2d25553cee5be85fb1dd547f69718e0b143a20e49378e031cc60bec7b88709264a190c99d537f9b721c542218c3d186e363c2e8937f187e380470891fca6ff2f8c5ef9028a3fb3c9c7e453699a864da2999d28d266632c2983d2e3269647449838c031072133438f8633098a47fc802937b045a192473852b79dce33ec1e392b71ee94c1e6508db317ca382c71a928d02d6382c5f290df25c62d249838eed1f9208b43248def15d632b40068e531d921e0c8bf8bef180628746588dff194218cc26291ff200a0bec98e90351a4635349bc915d1c4e36447b88d8f073e3e548fe8caaa63b28e498e51d1a5c647448da8e0b260a4dfc6fd53219a0a447a9bfc8332695474697191d11c164c146fd8833269547465a492e3194236cc5f290df1c6a4c1c7768fc9045a19249719301269605ac6f7800d0f061c7c7648e531b724b8c9a58c031942)) (q (ReplayFast.packedGroup 6 0x399c7038cc308864c0c9a58b5516ae2d6c59f8b3d0f7a0c6c6758f43163e095a981c7b91ce54dee53d90cea4df4d2c937937b1a62382c93a8b4926064dec937934b259e4d6c9a5810f115e47929add0d31f8a49f44e388af23c94c0e981930524fa271c4578dfaa4eb4d2c9678ca124ea4d2c9678ad5166a172c9ad5275a1a63f146e692798d9e49f29bdd26f26964b3c6508db317ca4dec954927d24f222bc9375279a4f24d2c6508be509d2216c9588dfb25a23bb47e4822d0c9239c470590df236a40d46918d4d24e949e68698e35206a382c9828dfb0aae1f7c9588dcd1a9a348c5f98f1b0f0619548ae51f5801e47d293acbf3269613a49588f1b0f0619548ae537ba4de4d2c9678ca11b662f949bd9275115e49ba93ad1e50aae216c3ef90d31c6a373481a8e0b246e348c5f98f2d0f0619548ae537ba4de4d2c9678ad517ca49f47e2903721be434c7058b3521ae348c9bd88af24dd4dee8f28301246e35345f98f1b0f0619548ae4c9d936e3272937d34b24de380c9bd8d311c1649d49bd8d311c1649e473b934b1c5e271c8f28b231ce219241168fc91c0e330c2218e670f7a31f293cd37b1a624b3c93e8fc521a639dc705934b021e47945aa8b5716b62cfc59e8e710c9208b47038cc3088638bc93c8e66a4eb4aa4731930524fa4b344e38b230f7a37ec639cb811b0e1ee47a1888d23fd31f65c08d870f7249b293ccfc91c324b3c56a8be31b0e29ec3dc8e151ce633ac64e8b2724f133ae41c920f936e3fc41528f5a9a634d2c6508db317ca437c71a8fc50b9649f2936ce73247722347a152d7995e36ba97fc6a11ce54dee9678ca117ca4dec73b8e071986110c70c934b259e2b546508be525fe4b5c97f8e771c0e330c2218e191c5e399c3de8d87194236cc5f2923b16462e049368e771c5e399c3de8d871bad49b671a8e0b1ce219241168fc91c2a01cc739888d1e8548ee73b8e071986110c70c8e2f1cce20e47848e991b0e4d2c9678ad517ca49f47e290df21a6382c59e8b35167e2d6c73890d70c92355c691822d1f9238540ab8a7b00e6479473983011cf23534796800d0f062bac7298de51b723c8491d8ead1b5e36ac62f92bb26763ef4431875f12be4414707926d182a025c8568d311cee2f9493e8fc521be382c7388649045a3f247768e2f1cce05ac7038cc308864b3c56a8be31cc2483c65f8c9d1cb6325c39580c121a14b5e81b903524fa437c8698e0b10b639c48f292d70c914dee954927d26f62c8c6508db317ca33ac8028c7d19d640145c08b2318e531f671a8e0b24de380c73192cd0f7a2e046c3807323fe22347a1537ba55640d486f90d32602382a95bce53220d31ce9a5885b16ae361c53d8dfb1c5e399c3de8f4299d72e045918d8726964b3c9378e03194236cc5f28ceb17022c8c6c3934b24de380c5a0885b09d2375c95887bd0e8e2abc6a68e6720b640f47178dfb1cc61ee49668f1b23fe382c3c191b51b72300c6399273195e3a1c321933a99d7434c71a8e0b260a398c96687bd01e23d0c75c8d6b163622344f7857b23fe1ee40598dfb0aae1f7c9588dcd1a9a300c9948f1b04ae00343c18cdb0b4247d47f68de51e4a36e49398ceb1e1a372c9268d9316f62ed47de8d971ec23d3c5d589010daa40748d152c794f6385296bca7b25ad49b66dc8e771c5e399c50e8e071986110c74c938524da320c793937112c23dba91dd0251b72348c5df923b190245741678c311f794bfe73b8e2f1cce1ef46c392cf15aa328497f8e771b0e38bc73387bd258e382c7388649045a3f246c080f11c0e330c22192cf17c62f7c95b8f2d001a1e0c6f290a91b7240a4691937b1cee38bc79687831b7200347928de51c1639c4324822d1f92399c0b587bd1c0e330c2218f091d32361c5918b811e8635ac44689ef100615ec73987b901663c348f28d9318fa3ab46d78dab18be3ef46cb92751cee38bc7338e9926e20d0480e5275a272320c1058e0ea6f749f47e290d326f64d2c5ad8b3f167a2d2473b8e2f1e5a1e0c6dc8d7b1cce20e42668e071986110c6d48d871b2a1ee44698e73047649d473b8e071986110c3dc8e731a4638bc7968e7b0f06399c41c80f11b0e4b3c56a8be316562c9c5ea915d193a0bf437289b71e56320499e84b91ebd49d66398f27195e3a1c321933aa6f747947a980b326f631f46d78c5f1f7a365c93a52b79cee38bc733816b1e12361c9a592cf17ca4adc86f90d31c1639c491b864906022dfc11691e51f921ee49458e0f19fe2e9295bce771c5e399c3de8d87269632846d98be51f8a49f45918b811bae38d47059237256e328473b8be51b66361c7178e670f7a2c8c5c08dd71c6a382c7388649045a3f247038cc308861ee4739888d1e854ade2ab91e4a5ff40dc81a927d21a62c8c5c08dd6a4eb4a34793809724d94a3650b85d11ec14aee6c8852324da3c9a9bdd1e51a4640946dc8e771c5e399c0788e071986110c595915d247636bc62f80971f7a3c9c6cb8a170ba23d8291dd1e51cee38bc7338bbf268648ec8804c73987a30dc08582471c2131f673b8e2f1cce13347038cc308864d0c6579377a6ee320a963cca11b662f9486f8e351f8a49f45918b811bad4a2e73b8e071986110c7398eed259e2b5459a934b09d249f486b830123ca2dfc5aa8b5716b22d6c59f8b3d1c5e399c41c8a811d32) (q (ReplayFast.packedGroup 6 0x37246ff53639b6648868ed90dca607373c6d1517b879a3fb2980d2cf1cba4c048bd8dc91bfe3f1c9818e5d24424d8c6c092211d522bac7908cad001a428484e81a71a9a2c8459b8b811ada380472e93371c4a3c447728dd5161a3b446ba8d1b1dd2308c6108ea31be64784730816520fa1eb49498b4f0fbe47646c98ee31d223f0c6c38eb89da348847548e7b0a6a2bac790800d2142394c6dd81a71a9a39746e48b21166e380499b8e251e223b946ea8b0d1a6233046958d1b1842326475191051be6365c7688d4d1d5200347298c21220a365c73d85351b762bac0d38c3516422cdc7008e251baa48a4754800d1ca62bac3c18e011c4a22bc6698cdb1a9a30946958c3516422e2c7888e011baa48d43ef91d91c5e399c9078fed1a820f347718d6720623ab46c38bc5249948a67e192291e2247546128d2b20b62c843de8d871d71416e2ba8e671c5e476473187df246a336466a8d411dc6358c6b38eb51582369a768ced11e2247546128c2118463aa400690a115d61e0c0d38d4d186a2c845c08e2519a6416c6a68c350f7a483c7f68d41079a3b8c6b39031059e196c6c38d6b1e85416e2ba8e671c5e398c82d8cd316421f7c9498aaf208a411c1e680d51dc6369c6928d671a81416e45791d89da33f0c91491d51da23084611831b1d1619cc82d4ed19d721ef43d685751cce420471791d91cc643c48c18eb4a6c74cdc9178ea915d63c8400690a11ca6069c6a68dc9170238047128f111baa2c346988d1b184630847518df3241a33048f08e6120fa1eb474789a723b145ee5fe934f238237fa747cb210fbe3eac7aa8d6b13f63a3a906ca932315364e69282471f0d3a461e69044a0b71a8432d5229a4523a2c18d89b71d721d1c034905920b642e47488f651b26363c9ad5229828619cc9ad820d1fad4cf6446933ca5273eac7aa8d6b13f63a3e32d86a11d1548d678891d516422e0487785751cce38bc8ec8e6311d63d543a38aaf210e411c0578bc7130e43c474392851d69488672e8b21166e2e0499b8d31190e485c23892211702485c6438e5d1b9237fc7728dd5246a44cc6d990dd266e3c442388ee521de22bc9995235961a2c12910d22f170239747728dd5244237245c093371e2233046a88a93246a32641ea8ded1ca63a7429a88e11d4637cc9a38a81266622749498e8ea46b37246ff8ee51baa2c3486e8db322662c12910d2211f8618040e28fab246a4872910cb81244227bc05e8fab245248d677b80689d470e447415215836e39a2877cb21166e2e043de90ef242a3eaa999d1d51cce38bc8ec92911cc54d1e67b916ca1df334c66d8b2117162e043de8ffb1fda3eac7aa8bc7079a1e1c44088eb072e44c480490ef07d13a0e6128c211d05488658f8cff1702446c1aa90c31db64882949cc1b26b5483e66c8d251fda0f34771535b867e3e5a6c9ce251b26050c3038e8b1956223418d82711e7d4c0696792750e3e34c2981d033206a467c86e4c9d9cce0b8c73e8d131905475e7178e991906475c0db8daaa5d747647178e6702d617ec890537b984a30846bc840b1be623146a38c96a69f327c7e390dd1b9a467a94dcd5125352f5688d8bdf8f364472899d2031ba54b3e72e8cc6a4eb37545869275166e3b7c58252759cba3b9477e8bfd1b9a3f1c8e08dfe9dfb480c77e53379b9e46e2698c7150886386476590cd1dda380471291b91bfe39746e451c19cba37228ced19d15aa2d0459d91c0a517013469f8d251e66454a937d34b24de4a2c6988e0b266e4a2c93a8c031986110c70c8d311c1649bc9a592cf1ce2192411690cd2266300c66184431c3239c4324822d219a4d2c08788af23c944ce8698fc524fa271c45791e4a66f4aa47c4933724fa271c899528ba4de4d2c9678ca125164d2c9678ca117c62f7c73b8e0717aa49bc9678ca11b662f949a7934b259e2b545f28b3d167e4dec97588af26f54bae8f2885b060249f47e2903721be382c91b8e7717ca49f47e290df1c1639c4324822d1f92348c5f98e071986110c70c8e2f1cce03c49678ad517c631847968d870726059c00687831ce638546f2915d25d611b45198c811e4e0b3c7de8d971ec23d941e68c9ca69f434c71a8fc5206a49f473b8e071986110c70c8e0b1ce2192411690cd17e64d2c9a791e50aae48dc7e4838f1a4638bc73380f118c23cb41c98167001a1e0c7398e151bca4574975846d19020b3c7de8d970c863d925ead1b525563f447058dbb17aa4d2c9678ad5166a435c93e84e926052f568698fc51b9a49f42389302a5174aa493e928b1f124d2c9678ca11b662f946018bd5269632845f28b3d167e2d6c5ab8b55260213a442d8e0b2562437c81a8f8926b637ec7178e6710721ef45c08f891b0e0e4c0b38f4323fe401458f920f04ad2f568698e35206a382c691930517aa22bc7c44bd59bf6155c9588d4d17aa11b45198c8124e63acc0068de526960e3c94980f10f7a4ca496e8f8917023184167839302ce3ef48ff90051b2e22342e88f431eca2c7c9a3528ba36a382c982928b1c164d2c982885b1bf622bc7c4528ba1a637343ef8dfb115e3e2299ec31b1e852f565f9915d0f063aca9adcd2317e6215c9b353039e5a48da9bdd34b1cee381c66184431c3249bc5f28ecb219a08b43248e711c16437c7e2927d1702216c8f2937b2696216c8f28e771c5e) (ReplayFast.packedGroup 6 0x2bfc51b8d01199a2cd48c78fbb1446219451c912b210a1f127c1ca3725aa27ca9d4d30124c6331472e8cc71b922ce459b8dd51a624ea4698871f1a624c049318cc51f06397471693ab1a96069c61093971b7e2bac76953ab9a96069c6b88b9d001a3b4a9d4cfc32752498c72e8e2d2602331c69893a50e3e49d29d4ccc10e3e352c72e8e2d034e30846b893a9272e2e740068ed2a753069c6df8aeb1da54e9e67d83c71f754e969d1907d0f5a2df4988522795d63b4a90bc7bd04c63fb49c6cf5507fe3dd25cecc211ca642745cdcd1f23154e5e6a593969f07397471681a7198e35c48fc939f24ea1b9c5f88f831f6e14ec68e8b9b10253e0e0fb8b9b9b764442662ce5d1b9237fc86e8db3167237548998b0d16093bee0988efa9d2333345bf8a371a022c9466d8b8b08164d1c93283550a66229c6659043208e3a4466290b522620ca41118f75179627dc4b38b9b0fc6151c7c14b9b8d964132842cb2519b62cdc5c59043208e44c45e5916320993ece1fa8caa9e73214c79c4cf18f5a4e5483f93469e73056479c503999b624bc85e9043207242048988bcb178e2f346788efb0d9621541948fb312ce27dc8424fb3a26a3ecc5cd8f84a73f2e043678b2519b633345c58d05273e39840b2907d2072411c82287ad13e63eac78a8f75110224bc5ce8efaa73f34145c086cf164a2bfc6668b35272a3eac401911f134a41f482b89f327252e765ce9134a72b333459a874700d2415c85a9392a4c739749318bfd269e47046ff5263a4c64e549808ed11dca37548cf8db319da3f0c69892291c024cdc7128d711b9237fc86a833303a24e7c9c69217233e48a49c68db31b9237fc86a81d11a624cdc7888d7116fa071488f816b134a41f477b8e6720a627cc4538e2f1dfe321c9cd8df310ee3dfc670939123d60d6c8ec52179982485c4ab8c871a9614ec9cd939d245e37cc7718ad710ca496424a88c120bd485e9c6919f1b6637246ff90d503a234c499b8e01242e467c6d98dc91bfe43540e88333266e38946b88d4b0a764e6c9ce922f1be63b8c43b8ad719a221949c88495100a414c82a905d20be3d248208f7f0a9626dc6468ce321fe44bc743889b1ed5485e6438eff1502229c73390b51c5e3c447739217147214ec917521786b647629cfcd71273e340467d8c87273637ca9cfcdc91a623b9499b8e011c4a467c6d98ced1baa3f0c6ff90d5161a2c1476f939f1982172c5c08333242e1ef41318a81244e3bfc6688c871dc6352c9ce521797024cdc7889217233e36cc6e48dff21aa172c0e883331ae2352c9cd939d1be63b8c43b8ad719a24e4424a905320be2eac6475217990e485c4579332a7472df4682922aa48f33ec1e39246a743320c8f7812b1e423faa9cbd39723154e7e2e58b8106663414915907d0f5a361c7a25263a4c62ff49a791c11bfd498e9ca93011da2498a90fcc251842487a862c16b16fa34145d24ba1a2124e5e19d9104a44b371c8824eaf9a824522931d19f24522c0c6d98b0d160a380499b8e251e2235c46ea8d311b9237fc86a92631b922fcc6ab8ccf266e3c448ea8c1f184635c47008d6d17022c7c09e85cb271e3eac64387bd00d215d485a93911be6398c14b8d431d5e34146848cc11d6a48948158c6720624e5c8f74eaf9a8630946108fbb1ade325c74e83c91d5d498e76f938d24c647ac5ac8b5512ae321c9cd8df30a7648bc6678ba116fa0d6c9754ba19982352c9ce8ee310ca3afc24a867d20a643145d05263a33e36cc6e48dff21aa34c466793371e223804712853b245e498c8cf8db31b9237fc86a8ccf1ae24e6c6f9859d10ee4e449c484950cfa330482990c51a962e82931cc871dfe498c5408a391cce38bc1ad91d8a73b349c82d8eb2a71b35c46808cfb190e4e6c6f94ba18072323c5d58ba11d661e0c9c5938d1dc54e6e6128c21052e350c9b48aeb211e3c849ccce5b192e03048a253979d3a0f2488953959dca3754586936322662c129c9cf751f76288c895539199f616747dd538f827a25bc75e538d90ca0f347b1538b97e6349c519915ca7133414730859d20fa27cc7dd52639a023bfc9318ebea4cb3404932911aa2df05ac8905301a5264c046ea8b0d1da239747728b0522de1c7c6984e659cca3eda9a6ccff16fa398477a916c9c5b2cd49818dc9233e37fc86a8db29ccb3b246a6800d1da5401e6d380271d6933b659e9234a4270d548618deaa2df3b7c5818b0722dd43b663286bf1e6d4a4e72e9221a442467c8ee9034a44348848195301a6024a4c9818e5d166a467c6d990d51b9237fa949d3011a624a4c72e93411cba3b946ea8b0d26c644cc58250b7973a2f341a28757226a42dc87650ef88e22a043de8b2116722e0487792129e2b2c845c08fab1eaa22044758cc599a6336c5c59043208e3a4477d8b5d979a44c2981cb351cba4c0a972c8eb25294d066a692291a46416c7594c2b97e611b463392c99866452a82dcbf3184a307c6118c4b186a00343c18aeb215a45748168c67185e28cc7ae524d99ae3a42907cea51c6d3b467e28e5d23b9457e66f915ea3b7476c9a752939a62397465a8f111baa3b945868b052266321c5c0921726c64a4c9148d2317e6215c8a38d57183e308c63090aca52736cc99987bd2526361c76852359b9237fc86a52299b9e4d3a949cdcf23193b465c0929521aa)))) (q (q (ReplayFast.packedGroup 6 0x37e66fc865aa82b355c6128c1f1ace025c83d9152a10b35349068a931ca6238474d53dd9ac640b2a0ed1d51cc615d46128c1f0f5a2abc83e93eb1e363b8c3c1902d1ac63b5475a532ba75a39746988e2d24524d04643932b233e36cc9f290d51b9237fa995d1f9265637246ff532b9aa22e04788919f1b6643548c6932d12de1ef43d693ff20fe48bc8918a9326564ccaa0fd3ad1e22475465c864917ba2c148cf8be11a62507c7e48eed1c4a300c6048c6b18da398c74a8e710f7a382c43c9205283a49eaa0fcccf1ae234c45938aff275a3c445ee8b0517c2380472e8e25283e2ff45a592cf24f62e046e48dff269e4f649ee86cf1cfe47e484281a71a962e740068ed2a10b321c8429413247647643dc8e8aa83f4eb45ee8b0517c2506c9d68e5d1a622c9c8cf8db3283e4eb48cf8b811b663414a0a926321aa4f7c6ff541fa3f2507c6b88d4b173a003478d541f990e4e3c6e790d4a83b4f64931920aa8373b4493d541999ee2f7aa0bcbfd1b9e4d3a9facb7f27e95036a069032a5eb4da46a192f4a7fb12c48f153ff8b422c9c9ff87ad155e41fc9fe9044a41f069c7408d4d241d50563d6907d1749504e4f185571ea942166808069216a4ed48428fbaa50f4a1c88d53218eca3dea859ccff19a62c9c2d0904502ca2e929faccff19a62c9c51b93f521664e0c88d9003017a1a549908e871349504604d8a672005503e0688f68a81b373c86e53e3999e3fb25d7cbaf1e9d4eb69d68eed1f922c346ea8b0527c644caa05cbb5178e11d2a04c2711eb54ffe59393fea80f2dfc9a3540596fa33fca01c96f223550066ee8dfea7ff0a747aa53fd99ce446a9b6cb8102524db29c9d133160942ce77b90b521662bfc6829392a7f7357487253f3a7e639829cac5a1199e2c9c5be8d05208a4e529fcd1331609405680a870926c94f866678b2727c14fde06282fb1e914fd61aa90c317494e560b28ba4a7bb2e046698cdb16522e2c3678d0527ba341457f87ad272a41f473053dd9f56200c440911f27ba4fce82281649f433e842858f9aa72739849c953f18742176474353ef9a0a2e929f6c9e31e954fae593800f19ae411291dcb81025248ea995c89d26554cb6274932ca7d32e044b793e789d2446a9f2ccff170225bc274911b1d564cb29f1ce5d26c54f862d08ccaa7bf39746e453dd97023d547d583c31006402c77b911ea7b739749b153d78f7a2ca49eb53d98f7a334c59486cf17023fb49ebcffb12363d529eacb23053a375a9aacd4d1d654f4e72e8cf919fe37cc643866f1d014f3627492689c0b3e8c7028f9aa7a3352c75953018eee38ba698cd3126024f445ee8be119722c1432493cd180630247388e0b10f248149e98fc9279a300c6048c6b18da4d529e9c71f24f54f469808fc9275a3bb29e7c8eb1e7e3d5494a8b2124154d5665c86491dda39c470588791dde47549688e631d2a1ef48cf87150886361c457839323b239cc9aa8f3f90b61f7c90553c599f24f129e6cfc91dda32e432487151c4a39c470593cd1e7e110c58f8b811f923bb477791c50f7a361c7a1888d072639ca79fd1791f923bb477791c517262e3c79f53cd8e3e3c1279fc60110723f242218e191b0e059c70a8f3f072639ca79fc9b71e7d4f2e0e285fb22713b0e3398ec2a793355c6918bf325914f1e2729136a78b280c77553c385020c0491653c189d211c491653bf9afa3fb299ecb8126794ef62c685fb22714e668328e9d27314eee087809b24154ee66ab8c1f1846319c61590ad1a7e454292cc86524b13a366128c211846382474e921f1cb6305c746512b96fe34046858ccf1502098c8dc8dff1682336c5818aff1eea3eec9da8e2b262a4d1c6c78d6f21a244ac6bc8ddd136a351464b916b1d3a40340ef8cf5091646949dbc31d1c9946569b48f23192d3c165f08f0517fa46525cecc211ca64e5c5ce53b59eea288c7dd516d9a0a2e925efc40b17be45b29d9d34d0f363bd65be840b1cc23bd488e532b97e6215c691932b22914eb638a84431c324ebc7128c0b181a2c1489993ad1c3e19229d8ce1f0c9144ce8998b091ba54ebe8ba8e0b1ce2387c32453ad9b664eb459d8b351ce238947058c091c694eb67c78e25168239c4705917c9f1f300c706921a9d2331ec91e8c07180a3a4263dcc0117fe3a468998b0499e319f44028edb1e2942165bf87470f5a415c83f916d225549c63de8a8124e149b66c388e724d945f68be8db2a75734145be816b17494ea699b8e251b9e324a662caeb1da5498e5c08b1f027a172c7d5532d97022c7c9965301a602498c6628e5d198e37247168b3b199a2ce459b8b8b1c02375469893a9190e340451b8b7f2756498c9d48c8716fe4c0451b8e5d198e38b459d8ccd1a622c948428c87146e2dfc6808aff19e22c946c38f54a10b49d47c1918f210a14ec748922ea10b2cec842853b245d4eae7e193ab16fe28dc6808b3b1e224e8c9d2816b1dee49d4453912506b64cca9d5ccc127562dfc51b860116423b1c3d692d5155d4eae93a86e717e24eac5bf83c7081649929d5cdf31a8a14ec9d589f3100a3e0c83f8b731c5244945de9163178641329d5c3911a02307c6108c23231e3eec6c78a231ade32ac90f82b3093a41d485090a50fd6196c9d58c4f18f6247463b91151f1d4eae8188d5918ce42b2748ca391d213e0e7c18804a10b) (q (ReplayFast.packedGroup 6 0x38648d78cb90c9239c47058f05233e110c96a8dc516462d348e991c50f7a46546a68b4d23a647142668cb5236e3f246108e1923ea3c9c8d59085273a38542d0829d237946ae65a91b71f922d348e991c523ea3c9c6a68d231aae32e43248e7102d6475473191b91bfe309460f8e2723be37749b48783205a358c76a91a4a32b45e46c38eb89b8b2f6c5a691d31b522c8c8e287bd1702504c8ec8cb5236e3f2491d87b91ce54b5665c86491ce2382c7828b8116462d348e991c50f7a47547318cb5236e3f2477691b9233e309461091c31cda389c96a912aa41b2e149f7512b97b6194c7d5912b0c0245e2736cb8102d645b296acb9d1a96003478d538f970e2ff49148b231dca2d2c78891d50f7a1d1c3d68aaf0aea41f483f9061271e398c23891f925c24d1c6a88ee31be6349485c8eb502a243c44628e5311c23e5285ccd031c5244940138e869e7f33e479f531b9a9a2e845498dbf1ca62bac470931b1d014faea0f93ad1da230247128eed1f9239747728bfd24521ebc6988bdd160a2f84967927b16462d2c8cf932b27d64eb4a0f8ed1181238947768fc91cba2f745828be1259e49ec85c919f17fa4cac77292290f5e2e043008ec7269e47046ff53eb990e2e1c32993eb1dca1d1c3d68aaf25aa41829f5c6011f5548a659b9228a3fb37fc9a750b9a33e2ff49958ee50f5a01a483e90b51b9237fc9a78b370d9e33343d793a71be6350c337910f001a2e749d18cc09da3506c7058879283e4eb45ee8b0517c234c476892cb240a1ef493d941d1646361c75c541da33e47748698dcd166e2ce43d751dd967a2cfc3d74ed1a83e4eb48cf8db317ba2c145f08d31180638947768fc91cba3b447728ced24f61ebc8ee87bd1646361c75c538f970e33fc91551dd9a624eb45ee8b0517c2300c7128eed1f923b4493d8b23283e3974772919f1b6633b43d78dc91bfe435411791dd271e467c6d98dc91bfe43545918b81283a3534691919f1b6637246ff90d5045e3c448ea8e7f1cc62c8c7728b491aae309460f8c2118961d1c3d68aaf00d241f481e90b9268247f45c08575184a307c730922b1be6341c14b93691d6a1e0c575902d1e42357c8f78e94a3fb47e48fe85751646300c71293eb1a9a348c6018e251aae2efc7368f2d001a1e0c729902d220a48346b38d97245e3b8c14e8dc4a7d73a546d39355001a1e0c73d8e532146408c6dc8535241a48bc6ad829d195e3b8c08582471c224fac7cb51fda3b2278c8fe8c25184235bc0058df3052e46528fec85b20b247f47439355194e003471c8e5327ee483405e91ab245d50766c38dd6a71f321c5c3918d1f561eb483f919f1b9237fc8c68b871a4636cc86a8f1123aa398c2ba8c25183e501494f93e9268e47e49998cf31a0637cc75a8e6d21e22efc1ea8e951d3a1d248f751dda75a2f745828be1180638947768fc91da249ec72e919f1b6637246ff90d51a622c8c94991dd271e321a8fec6c723f94fae11a8e409b8b285c2798f60a8374eb465c86491ce14b2e9d68f1123aa398c9658e251dda3f2472e8e2d9c5a48a28eecd31283e4eb48cf8db318062d247128eed1f9239747728ced23ba1ebc8b98b23233e36cc6e48dff21aa172c99787ad20fa4e8c8fc8b9d1a96003478d4f3f9212447a9ebcd271ac63f6aa0fd3ad197219245ee8b0517c234c4a0f8fc91dda38946018c091ce2382c43c920524f63f247768cb90c9238947388e0b10f21c542218f1123aa4b447318c6b18da3a543de8c0918062c9c8cf8e19170248ec73993d717022c9c6c38dd6a7af434c6e68cd31fda49ac9eb8e151e7e2adc8ec541fa75a467ca0f8e5d28362ff49958bdd160a2f84967927b1c0234c45c08dc51c7e34c26e2cdc517fa38945938c25183e30846118c351a9a3aa400687832142348485693eb0f7a47d491d8ee31d163494761941d20594fae7548e7b0a6a00348508dbb0f0635340d38c3517022ff47128b271e22309460f8c21184639fc6e48dff269e334c9f5923b1d1e3a2c8ec86731d86050c8188fd718e231d47cb83a9205937166438dc527be37246ff53df964e4d3c8c68cd327bd37165fe919f1b9237fc9a7918d1b8a2ff46e48dff269e334c7888e7f164e2abc823904514ce16848ec8a7b245d37166c38dc4a7cb2e1c5938cd308e24f7a74fcd4d184a3084462866f192e3a7c7ca541d9ace40c29f5cd4d186a2c9c7888c21155e4fac8228ee30b423494917941d210a47e2995d0351b9e3f1aa0dd3ad283e2f745828be128364eb472e9293265638047128d31233e36cc71692291aae348c9f28b811c4a467c6d98c211cae2e047128b27233e36cc6e48dff21aa42043de8d871bad42066a68d231aae2e045938f11283a361c6eb4e57a3f2395c3de91f51dc6421491793d521aa37246ff4e579a462e045938f11233e36cc6108e7f1b9237fc86a8e571e22475473185751a9a348c6ab8b27184a307c61087ad155e01a4840903d27d642e47719085245e168414e904519de339c78d800d0f06394c816910521e2359c6cb8eb51b4e3d3ca058bab1f09395e9ea8ecd245e4764549889d1cad4f9664393e50f7a4cb486a8dc91bfd4f965c08f1123aa467c6d98c25183e30842ba8dc91cc637fc86a918d265a4f944b787ad155e47e49ff907f27d6354491793e91dc62e84681879527ba3ad29efd3d71fd9) (ReplayFast.packedGroup 6 0x1b9c6108c23260228dc64381a71b7a003472990a1220a196c8788e8aa60331a49d68bfd181238947768fc91cba37246ff934f199a4c049148ee51a624bbc3d78a8104c630946109313274e3b8c6f98d6707223ecc64b8e9d0792077c6de8c871a022dfc8c793b51c52363c23c8cab1b564edc75a52a1a54228dc64381a71b7a00343c190a120620b3c32d52a1a58636ba7eac51b1fa93a2e6cb86a11d16436c23c8c829f6730246b785fd1f663b9a9c3d41f1e8e1b9c768922f275a467c5fe8c091c4a3bb47e48e5d265639b478891d51842308c6e48e631bfe4d3c9c393ad233e3d1c5fe8c091c4a3bb47e48e5d265637246ff934f199a34c45948f1123aa398c2ba8ed1245e2d2c7368d75283e4a846108dbd001a394c611918b0f06356460f8c5f01d240aa950cc8716fe48cc7c1918f1b1e11e472f8eb4a70f3a540359387146e321c6de800d21420b3c32d5387a75a2ff472e919f1b9237fc9a78d310aea369c34a8e9500d64cac6668b2924523b945a59387208e1ebc40293a71be63a341ea83c927a2321c878932b0aea369c8038eb51b922ed46878dff269e48cc5948ccd0d2a4a8286dc219136e3d928fecee7231e0f1c66690db23f92c562468a391dce2c547b24ed1898a507a740cd4b272e36d46de4f47a836382c43c93ad233e3d1ca0f941b1c1621e49d68f1123aa467c65c8d311d023b446768e5d1f923bb49688e2518d631b473184c5245e4fac75b941d277620cc8ec541da5de50747828dff233e1c841318cb90c924e6c6ee93a719c233349238dcd10ee434a7a3d2ab2526300c7a353eb9a022a045bf8eff21a6373451b92c31c524a62676d3ad1da23c146e48dfea59f298c18b901c9da33a04a0f8e6d275a34c46018e251dda3f2472e8ed117de3084913922f233e36cc967919f1b6633b477292ef0f5e0ccc0e88721273637cc43b8ad7191e2eac7f852cfa1aa37246ff4ed1990e467c6d98a811dfe43546e48dfea2573d9426c8f62a7ef35149cc83d517413a06a0f8e6d275a3c448cf8db31a6215d473f92cb180638947768fc91cba3b946768dc91bfe43547408c031c4a2fbc6109227245e467c6d98e7f1b9237fc86a8ced273637cc2ce887719f63b949fb8ce1199e1ebc199924715ae1cbc46090caa7ef3c448cf883323b247ac7dd849527ee18cc7454e81990e1314917895723aa398c5f78d57184a307c5bf8eff12de0d5445393e1216a1ebc0e892ed24ca11e44328a3919b23ad477191d91aa6358c0858eaea5ab42b40c69104a44f352c39993971b6e36fc27892269cdb39b49d692d5181238947768fc91cba47e48cf932b22db05ac5be916c9cdb4eb496a8c091c4a3bb47e48e5d283e34c48cf8bfd265637246ff934f199a2ca47888e7f23f239b477b941110664762736cb7d22d94b5686292d5245e506c7058879275a467c6988e6d25aa48bc9d68d31180638947768fc91cba4a4c8cf8db319da3b946e48dff1d024352736d2cb255605ac97793a328393c168cf8f051b654316a0d8e2723f2324c7a38e5c9c5b39747164e81a72a1ebc9d181c5066607444d288c120bd4b56a0d8e0b10f24eb496a8fc91dda38946018c932596389c8cf8e8125554b5678893ad1cba4a4c8fc92d5218a507c9d68e5d233e36cc6e48dff21aa39fc682939b1be621dc730859d140626948298f7f19c24e2408780ed23b14b5664392d523f13a060b58b7d22d94b565c18d05233e36cc6e48dff21aa3bfc1aa90c3174948e667b92389e0b435459a934ea83f4eb465c86491a621c54221941f1ce2382c78292d51d0232e43248e711c16470c7828b23169a474c8e287bd23aa398c65a91b71f923bb48dc919f184a30845c08e6d1c4e44ac8dc8cb90c9239c45a691d3238a382c78291c31cda389c6a58b9d001a3c6aa0fd3ad17ba2c145f08d31283e3b446048bfd1c4a3bb47e48e5d259e3b9493d92290f5e4fac9c7941f275a3b446048e251dda3f2472e8ee517fa48a43d78bdd160a2f84967927b28263b449d68bdd160a2f846048e251dda3f24967927b17023b449d68bfd181238947768fc91cba48a477293eb283e1ebc6988bdd160a2f84967927b23f64eb478887bd1cfe2d2c5fe8c091c4a3bb47e48e5d24521d1c7729061155e34c459192e10fbe476440f8cd523aa398c82090550aea308498d87ad20fa39746a68e61245637cc9e9866f1e463a0a98dd1f9263648bc50b8ed927fa3ad46d383491cbd47ee6048e251dc6349478891d50f7a39fc7318b4b17fa48a43a38ee520c21eb42ba8d4d186a309460f8c21184647ec7718d250f5a41f473093cb1be6329474f51fba3f247ec6a68c35183e308c6308f1b001a062485651fb834e3aa4006878315d6394c8508d21205a32b488290f1205633d46b383031d6a2dec6d3865b23f6305c5608f95048e4762a09cd311646361c75c538f990e2e1c5918c091c4a467c300938f1f5646346e48dfe9d03467c7408bdb196a46dc7e48b23169a474c8e287bd247639cc6d48b8128261ee48ec4e81996a46dc7e48b23169a474c8e287bd247639cc8ea8da9197219246128c211c323a046e28b4d23a647142668cb5236e3f245c98b8d184238648fa8f27210a38542d0829d072646126e2d1791d72278c14e91d926363852740cd4d1ce246e46ff91df1bba23143378c971d3a0f2474052d58886))) (q (ReplayFast.packedGroup 6 0x1a8473951af969a474c8e28839099a32d48db8fc917262e3c8cf8e19235e489c5ed91c3237a32e43248e71169a474c8e2816b237230848c98ed11c4d46f62628e150c66361c73991bd1e5616848bc51c3a33e489c5ed8e19197219247388e0b169a474c8e28839196a46dc7e491b917262e3c8e1931d1c4e4fdc65c86491ce2382c8e18b4d23a647145408cb5236e3f2477691b91bfe30946109347030e03b48f653f79c2a4bbc8bc8f2b0c6639ca9a3cb7f1c564d1c6bc93f71bb94c765a691d3238a05ac5c193eea44f38648d78cb90c9239c45a691d3238a05ac65a91b72372489c98e91cb1c2a389c5be93bca44f38648d78bef197219247388e0b169a474c8e2883904c647547318cb5236e3f248dc8dff17762ee45c98b8f1842308c8e1939b1bba33ec8b68e27244e352c70a92ef22f20f1c79592591ce63c9c05893331a4e355c6128c1f012e359c75753339b4e36ac759856b123a37e2965c36f1ef1484e6928f86a6f72ca4669926aa4174eb4a0d8c091c4a3bb47e48e5d1cda507c5fe8f1123aa308469885751cfe37247318dff269e2ca4373920b16fe4dec5bf8bfd1b9237fc9a78cff242620cc965537ba3f23544762929b07aa394c6168e9d26f63a8c6f98cf710664ccc8ec92cb27522ca473f8c25183e47649658a67050214cc94392e119b23b8c6b38fdaa753299c140908b1b4e4a1c6779364a417507ca0d920b0dce4ea49178d31275a2ff46048e251dda3f2472e8dc91e22475473f8e630aea39b46108c23190e30d46a681a71d5200343c18aeb1cf6394c8508f211d8a196c7518cc11be6398483e8061059e1a8474a91f118be20cc8ea8e63184a307c8ec928b205a359c6af8ee31d6a201c946520b8e3e507a952d1f91aa23b14467929b0f2a394c60b89c920562384862cd3d1c6d48666a39218a59739fc99991d9050244929d4c4c5283d506ea0d8e0b10f24eb4788941f19724ea472e8fc91dda4b447128c032596431475b8a8123aa398c6368c6b1806467c41991d9253a4624952929f241543169d693a91cba3f247768e2518064b2c0b58e6d283e30848628b7d098a4ef491750c5a18a3b146df8aeb1e594ea69d48eed1f922ef4716518986020a0490552bf976a4afa768ccff17062e925ded3a91dda3f24736941f275a309460f8c211846355c6918bef177a3b446439189242a05ac6f55215a18a354476288cf242946269d48eed1f924eb47688c87283e2ef48cf8db31cda2fbc6918d571e22309460f8c21184637246ff90d5231225bc5bf8cff242644744199332a31343146a88ec5119e48563ca8e53204a4574815902d11c231d47c384570dca4402803c575200e3ad463492149da3507c768922f275a39b45f78d231aae4ea47768fc91c023c446128c1f1842308c6258d4d239643145be918902d639846f99369052e00343c18aeb1cf64284856915d205a32b47908c75185e396c818914f18ee115c32d83571f0d46266918d5723aa307c61185751cc646246838cf91d6a37cc9b4800d0f0642b4617915ca313475473185751a9a348c6ab8c25183e308c62591891e5a00343c18e7b215a45748168c2f18ea453c75a8da702162b0497551898aea3c6c6ab8c25183e308c0068783215a45748168b7b185e31d46c88cf51d6a369c8c4927e977b3b4491793ad1cda507c69193a91dda3f247888c211a622ef46439193218a33fc5c192351aaa351c6f98c2b02d62e92615cb8319fe355c8ea919f1b66307c61185751b92398c6ff8eb521aa49fc10a8ef71856229c803911ca46b2e0c67f923502d62e9291ad19f1b6648d48ea8e630aea2fbc6918d57184a307c6118cff1706318461593c91fb2369c6c88857146635045da92eb26663b8c67a8ddb091a0c042e89306977b2d249a04ed1898a507a74dceb51a26369c80384b126c93d7668b9364a63b0de45f78d231aae309460f8c231896353498e8ed3001a1e0c57590ad22ba40b46568c75185e3a6c7ae4f4799c2333c92391dca44f2fbc9134e6da75a3c448ea8d311cda3d1c6048bfd169638947768fc91cba3b449178bbd1a9635146a98c8716fe398c7c18a81260248cc8e08dfe9f07467c99585751d6a372423c8dff269e48cc5948ccd1f06463a5ded3ad1e8e30247128eed1f922d2ca0f8bbd270e3fd46439233238237fa9c3cbbd1cda3d1c9d6919f17fa30247128eed1f9239749958ed1270e4a849148ee51a6248bc97787af01e22a04131941f0dce3c446128c211f664eb472e8bfd181230846988a39162a365c882879507aa36fc8188aeb00d63a349e891fd190d3ece8ec8ff5190e2dfc9a38e2b1af237cc7d98c97093a3c847ea9030a6032dfc9a38df29feb1b9c6048c211846069c6de800d0f06428481882cf0cb52ef69d68e6d1e8e467c6048e251dda3f2472e932b1da24e1ca0f8b4b177a3fd46ac8c1f1842308c6de800d0f06394c98091089feb321c91991c11bfd2ef65df93ad1e224a845fe8c091c4a3bb47e48e5d24523b946988a811696507c5de8d59183e30846118dbd001a1e0c729930122112ef66438d0116fe38a45de8ff5199a4a9c41991d8a603317c074902aa5434eb45fe8c091c4a3bb47e48e5d1a62507c3738c21184638bc6e48dff269e4a849d68bfd181238947768fc91cba37246ff934f1c5e48a47728d31245e4bbc3d780f1283e) (q (ReplayFast.packedGroup 6 0x35a46968c43187e302c7cc850b083639ec83d911319be0a5c8b34de9988630fc6a68d251e3637a47cc4bcd8b0235547bd53bf830e4c5269ece031cc64e2c0b58c6d18d63b54737858119b234f469c8c5d1a5a3dec3c985a91bca3ef43af902b16564efc8744ccb9c0e39ac6208c3f181a302c7cb8d1b0c593b1e6d98e071cd6302460192aea717380c6368c6b1d2a398a860c0d11d9d3fe665c8649233e33dc6808ddd206a37fc7e352039ac21e8c92f8cf18f263dea77ecda51df92c266d991991bfe4372940d28124f94cde7238e2f0cb137e66a58df9222546de5f88bef219a476e9818e5d23b53a165868dd5160a44cc72e93629c63352c8ae87831d65380e7778e031a6238c47424f119812466c60192049d632b548cdc8791c16466c7848eb09ddf3bbc7768fc91e2246dc99b52a9a55234c2583cb0716062c2487d53b19c5e39ae5f28e6b1a61491e9f98e191b4a3bf40b392472762491c0b393f31c32368c6ff91991c32369477e8cf11b4636949018b491c32387c3248dff163e333c7fc8dc91ce2430472e8e271f9238546a583cd1e4e4e2c3c18f1a99e333c470c8e1f0c92368c6ff8e711d8e389a9d8d0fb18f64ec46d18e1f1bfe19248cc8da31bfe39c47638e26a76b2c346ea939299e333ec70f86491b4637fc58f8ccf19b62e046e48e711cba382c70a8e35193e2e2c3678cf11eea28e443293b5208a3fbc6658aaf07d240047d5913111022f345bc53b5999e33ec3678cf11eea28e49da8fbb17162c7c5c0938d0f5a2abc0349039208d4e3658f8ccf2719491e0b38da51dfa2e049f98e19166a172c09e9247166a059c6d293f31c32387c82e8da51dfa333c2e5926300d242d49c88e191c3e19247388b35198a369463d4cc5a69e37fc7138ddd1bbe352c1508cc5211a36fc68f918aa0bb3adc63d91daa48f43ec63d81d123b64d3c70f8eb71cba37fc3248e151ce2389c763887715ae491c24a867d20a6417482f8f491db626dc2a58c8d25ca44ba923d3911dce3384923872f1db6432c2bf92949d8f352c6ee8ddf054233148468dbf17354ec63008b812762327c3678ccd1d8e4e9c85a8068a26b44d486483e8a75b439c8aa51b9a1ca16a29f9ce1927e638648dc8e19275a3f24a0f8dff196a46649c491c4a37340cc70f864924ee46e481a8da52406386470f86491fe54fce9f98e191cda36cc6d08e191b6645b46d98e191a624f6c86e8e1f1f9238546ff864924ee46bc8dc516da7624d8c59a938922da26940b2907d0f5a27cc70f86491ce2382c90d8c0117fe2c1472e8e15167a2df45859277066607140e8905f1f8a3b7c2e592950afe4bb28b6cb7d27dd36868cc8dff21b94fce8198e1f0c9249dc9d890351b4a480c59a9172a37f4a544758e14a35f333c6828b351b9a2fcc8d7816b134a059483e8e7f20a627cc32c8ebf1b1e219451c8f271c3a349c519914922ba39643c191bf26d237f46ee86f50f0e16745018f7f27e6338c5bb8f4ca35f34145be8ba49cdb369477e8e6d235e31ec64f8e1f0c9246e28d7cda51cda34148d78da124c546be09e85cb1b4a2df487d8c7b274607140e891db134a41f472e905f0f5a27cc70a92950afe3b9a7d0cd2d18ca42b27f9cb351ce2382c86f91729b431eb483e8b7d17494e2659c8b3f235346a48be51999b92387c75b51c5a38a36cc70c91991a0a386459e8b3523a6269483e90531c3e19247388e0b24362ffc920800d26d237742ce88771406323c7bf8ce1271236845ab8bab1fe54ec69d891b8a3a74e8c730806d1e263f0c68d8fc5001a437c9b48cbf1c1547166d98d051c3234c46678e1f0c9247140b5907d1cfe46e44f98659166a3afc7388d8f1c16486c5f98b951bfa1afc8e98f271a4e28cc6b48fa0a38b34145be8ba4a3a7045c4d38e1ca37338d47388e0aa33338d47058e1f233132d66d28efd240639b465a8da51dfa39b490191b9241932d687d93a3134a41f483087ad0c02172c6c38f449eff21dc7bf51b9934a41f43d6926320c139b69cf93a521f5507e86e8da31b662cd459f8c7b269d4eb65868dd51cba4d8c8998b049a631c542218d31275a308465c919f0c92507c7368b4d237232d48db91d31bfe3f248e28eed150239c48d7916d233a47545ed8b7f17be467c8ce91d517b62d348e991c502d637aa5efce271aa23b141ea8e9d1d46377467b8bdf106647b2736d41f275a309460f8c21184634c4736941b181238947768fc91cba482c0b591df24164eb4a0d8c091c4a3bb47e48e5d1cda507c60f8c21184634c45f892a5186a2fc460f8c2326aa00344e490aca54b321c952816b1da1477e37391df18423534754800d15d6394c7908ec51d4647e47308df2a3bf321c8ef8b7f02d62ff49148ee5098a48bc90e81c50f5e42cca0b51dfa3f2354476288cf25361e541ea8ded1ca630c46168e09098a1b9c60491df11c21dfc5fe883325163f6c7c38e371ace357c96551dfa06201ac167865aa3ab32e43248e71169a474c8ea91b91bfe30846a68ea9001a2bac7298f211d8a3a8c8ef8ddc9d033494816516da35e32e43248e71169a474c8e28a1d196a46dc7e48eed233e38648b68bdb098a3854740883323d93a062468a39237545b65a691d3238a20e465a91b71f9246e45c98b8f1842308c70c916d1c4e352c7408e150dce069c6de92ef001a45e48508f2b0cb6) (ReplayFast.packedGroup 6 0x380c6cb8c091806332c8da8e0b1c0e398c9598e7724de4e2c1eb8b4d18da31ac6f784c5041648bc737937f26863b3c53193249997332c3248e711c163b1c6068b071816374c5824f118d7e4392665cccb24223c4292fcd6924bd33c67298cf09883190c20e8f64a6c303149b04de98aae4492908ce0327162a046988e070cb2484470e8de91c16310491b8557170231ac7318c6d253a44946798cf7197e456c8e694089883456c6208aeb266948465c0921114f63c7461f88af1be130fe14e938b0f7a2c8c7aa4c419c0e39ac6068c0b213150268ad8e071cd630346059261204e1e52908d19b1bd2382c8ad8e071cd630346058c0918062c1481391330f06484499a92369bd330347638b071816374c582515b9e12456c7078c0d1d8e2c1c6058dd31609456e7018e6318da31ac8ad919b1bd2332c9c5816b181a302c6048c03160a3c4489994092336302c6068b0522663b1c7058e710c92381c73590270f66332c7888b851a624e2c3de8659188230fc6048c03279e302c6068b0522663b1c7058d55192632fc9c5816b1cc14f3e78e93cf1f2e3872a04d20d2555456e7378b7d22b54a1614b9112a6432df49e251b9a3723dea649cc0d1816381c73590270b523f2c6498c511ac24c82649c87b0d063b026f4ce032336398c6368c6b181a302c6048c031bd239bc64992851a0a50242fd8b0522663b1c95591f71c1550268cd8c0918063414a048e0b1ce2192485a92ab0e1a3dc478e50b599964e2c0b58efd170a163489c540999964e2c0b58ec71dfa2e142c69138a50b3c247078c0d1d8e2c1c6058dd316093dc69c5816b16fa4ef2649cccb1e22324c784938b02d6383c5c28ba49e233c446068c0b27d749ec58251f79ce21c3478e8648992730347638b071816374c5824de99e12332c7888c0d18162c14899927b1d8e383c5c2915b9a0e4e2c0b58ba49b0b1f7c6c24ccb981a332c7058ec7160e302c6e98b049d0335a474051cd8cb20e9c8e64bb186823b3a68ccd191762249c09b915a99971c7c7018eb12336381c73886491be2302c6068b052266387c70c8ccb1b1e34c4731938b143a20e432c8c6d18d630246018d87106613143198e1d1e3a32246f48e032336381c73886491c3e18cc64484c51e3a34c432c88331c3a361c6f88c0b181a2c148998e6b204e16a478b8e190886332c6c78e632716287435a8c6d18d630246018c9323ee05444e88d632556388c9dd93eb129e09c491b8f711a9e299c7be8dcd1b3a434c4908fc09bd339bc6f493431b4e36ac0ac88531ede4a142918a67277638cc6e690d921a6065c06294091c4547de6988e190886324c1b38e070cb238cc6ae91f71bfa31746b090e299272d342c092309997332c6068c0b0e3e37c43248e711c163b1c5838dd31609332e6658e071a6219646068c0b1b0e20cc262871f1c3a324c85a8c471bfa49248fb8e331c3e19247388e0b1d8e2c1c6e98b04a16b131485a8e03098a18cc38f8ccb1a62381c32c88331c3a324c6368c6b1cc63d247378b951bfa358462e93fb10161e5456286d911da16a46218d3d0bf640e269ece03199613146988e070cb220cc70e871f19262e546fe8c5d18da31ac7318f491cde358469e86331b0e4e2c0788e011f9242ec2e88e4f0c863d3a85dd38b05c613340788e011f922d347a881750c86393c29191851e622c7485d50b59e3a19247388e0b216947de701919b1e1207645d98e071cc64e2c1718e6b18da31ac6068c0b1812300c68c85230ba247dc73e88870dea33447378b05204e44cc3ca8ec72556383c6aa92e2a4932ecc9c582e3099a381c7358e01181a302c70a8f1d1c66192468c852315da49248f98f8f22e1310e6368c43188230246a9926125c63e7c8a08e75222a3e429fdd02127f534f67038e6b181a302c6be8f371f953d267018d311c0e19644198e1d1cc64e2c6368c6b1bd24d0c6d38dab06823d22649ce031c0e34c4731938b07ae05ac32c8c9318da31ac6cb8b951bfa0e9c2c08e6f1bd24d0c76a8da71c4e36ac73883410c923b3c36a8f1ca16b30347638b071816374c582507b9aa2441a985ccd7001e4c2a7a4cf0919964e2c1eb8e071cd630346059027160a1e548998ec71c1639c43248e1f1c6625846898ee11d9e33cc6838d97083a383c7a48f1ca71b39bc6f4d38b18da31ac4f89343253142369778e14a617344c4b0930a9e931ccc8834dc39b863e5a62dce4d18b63dea665cb951c06381c6988e630cb2332c70e8c6d18d630346058f49253a423491b8e0b1d8e2c1c6e98b049e93380c7038d311cc619646658e1d1bfa35a49c5816b1cd631b46358f491bd24e3483d90b520723b5469e93a31cde494c2c08cc49e93381c69886591bfa35a47358c43187e30346058f49233634c47038659199638749c58a81181a302c6048c031a4a2c148998ec72556382c9dd93569e933e6468d897ca11b34c470386591bfa37a4846938b02d62df46828ba4a11b40e46a590b4998b001c7bd50b598ba0e9c61a8e071cd6303460590271bb21e5482ed11307e6441281ccf09181a302c7078ec7160e374c582538da7160f5c390816b192631b46358cf31a96353c6a18e6f1daa027c7138ee1197e338c687803909523a4c94c4de9a33630346048c031a62381c32c8dfd1ad237a49558b071816374c5825167a226218c7de507b986a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d0a784cf091cc62df4966816b27793c267058f89264a22bc6fd4efb82ce3bea65dcaeb27973c846568d32a64b49bc5fe934b19422f9486f921b1f8a4c92699c8c51a652db69378bfd2696328486c9037264b1f7c93e4c0d9cfe05ac76a4d339a663e5277dcca117ca49bc5fe8cc3088638649a58f89219a08b432492811ce2382c90d87df14f64792699cd331df6325a6f7c4c50e3e37bc73b8e2f1d3232845f293631cfe22cc6068cc3088638649a58cb1106647949928b6d16e22dec9e58bb519763ab46d78d8b1b5618747848def264a4f2c38f8e771c5e3a645da8ead1b56187441991e51976362c6d78b7b0c6639fc41c80f11b0e330c2218ca11b6632c45f28a170ba23ac45b8816b27793ac67138e0f1d6239c486f8ccb0c9240d41168f2d1f921e0c73990250c864d847a88e35083a2ff46418f33226d3c2670a822d0c923adc7388e0b1c4e437c6658f090b1a40d46418f2d1abe1e0c8b090251e662d248be8b5716b208129e5d32516e24f2a65dcdef1cee20cc8f28ca117ca4d8c7178c0d1986110c70c8cb1197637bc9928b711cee39fc0b58cb1261237bc9928e771c5e3a645da8ead1b5618746d7883323ca18cc73f883901e205ac6068d871986110c7398f2710a6190c6b393611eb63cf452a880301be4aec76a85fb1e763c1c641900f1ea233cc8cd8d9d1b1e382c72692371c36374295dcdef1cee39fc6508be51c1e45f49bd919aa6133f249844cbb9c2a39241168f270c923adc7388e0b1c4e437c6658f09206a320c6a68dcb1cb23742992cdef1cee20cc8f286330e3e38bc74c8e7f143a13346c38cc3088638646588ca117ca4c945b78b7d1c4e383c7588e7121be332c3249035045a3cb47e490cd1c2a1e0c7398db919763c9c6e58d2519064d0c36a93711d5a36bc6d592bb26fd4c966f78e77106647943198ca117ca4d8c73f816b1c5e30346c38cc30886386465893cb264a37bc41991e50c661c7c73b8e2f1d3239fc41c84cd1b0e330c221934b196232845f28edd1cee39fc0b593bc9dbb389c7078eb11ce2437c6658649206a08b47968fc90f0639cc6dc89970c864d848be8b5116a611d42d08a1723363c9c52a8dcb1eb6320c42993431db94c9670a8e49045a39cc3248eb7132e39c47058e2721be332c7848b670b1a40d46418d4d1ba239646e58f270a464c9473b8e2f1d324d2c52b885323424af2992d325174644e2992c839269632845f293611eb645f44408b8b16a2402265dc52319754f2e38f8def1cee39fc0b58cc30886386465890cf219a4c2611686491ce24ef47134def981a4c9c9588d8719422f9438f84c51f1240145be8def26122df49e58e0b1cc64b340b593bca797341467c8d0719ce33cc6748cb11bfe32845f290df22fe40d47128eed1f9208b43248ddf1da61e0c6dc85fb1cc64f2c2ba8eb51b9649cc50b85d122ee148c9925309a2de382c86f922f18da332c81a8d4d0bf6398c890816b211215d478d843d0f064a349848db924e61b549874def96fa13148028def1cce05ac9de53259cfa41041c653cb96fa05ac9c593cb233530366588c0d18064c947138cff170620cc9c6532598064c9441991e4981b330c2218e191c16383c67f8b831cc64b340b58a81181a39c43248833098a08b48f28e15251217ec7634c0d970633fc262916e9d8f447405e8eea96cb32845f290df16ca40d28b7d0051cc617ec8b792cca71b37ec73f816b17494c968bf8e251dda3f2411686491ce14a768698dcc9e1339dc73f816b1da93ac66588e271c1e300c91b5177891a4a32601d34b19422f94601530d9aaa4c346e54e1796fa163489c540f9dda330c2218d8f0692091c1c38c831e4e43446838d13281d466e9178c6d04ad3bee6b991389df33bdc45381651a163be477d911ca66f302499b5189a33646229ddd19b277548168cd92049ddf385c777525598ba48c2939cc0924e54aae8cd92aa990b302438a8c8524aa387276bcc091dad380e8bb8e02a06f3ac481b4c0f9812303a7e6cc091f9941b6604906ca1a7466c8694e0f9e12383a7e7cc091f9d3f7e6048fde9fc730247f14fe198123f82637cc0918dd31ae60490309fa330247e850d79d62435a814cc092051391e6048e46a1b33ac486c4e639cc6380a712cc091c49330e6048cc298db32845f28b37167a45f2917cca117ca2ce459f917ca7172c9c9354b4d99fe2e0c89052b39812330c2218e190e3e433258bcd070daa44ec58b8f6498070a04180917ca5e74bcc665d34b19422f9404d810f22f9381e8af902c96cb4d2c6508be5146e255c8be53279e1232846d98cb117ca389c707932716ca46d2604cc091c0e332c9378e7718061c7c7c44c039e12332c6048c03236a4acc7078b4d16fa3c246658c03181246d49598e0f271605ac2c69138969b3024665926f1c0e39dc5a685fb098a48ba9bfc8531edd4ace9598eef23363024665926f1806381c9a58e77194231249bf8c09199620cc937537f9c2e4eec8c492ab25623b14729800d1e594ace8cd8c09199649bc60191b51c16381c959934b1cee328415083f3197e37bc9dd92ab1aa2233c9bf8e03233630246018ccb19424d2c9dd92ab1aa249bc7038e631cee31b4635929d264a380c6658e63256630249378c6d18d6082c9c68deea64b4ac47698db525c54dfe8c492b11da600343c18e53220e) (ReplayFast.packedGroup 6 0x4b748a58dbb266945be8b78b6ca7774d2c65093bb255549165f892449b532ff49378ca117ca4d8c6f786491ce2382c9798c0323963ada979cca117ca4bca858c479253b298c7674ca79a064472959d3051c162c66937937724f23aa49584b1b988a3e5a79cca9320f54b765fe8bef24dd4f1e6358c67278d48be9178e0b1cc64b7459c8f3917fa361c86b927d259a1ef458d8b1917023d0a96ed22f1c16328496e8e771ce219241168fc91c5e3a6473192cd1072133458e8b1b1632330c2218d87256620cc8f2871f0c66329a959d22f1c1639c432492b304593ce679c871f24dd3ce69178e0b19424b7473b8e710c9208b466184431c3243349378fc91c5e3a6473192cd1072133458e8b1b1632361c419863323ca329e7398ca71d5a3ce46d552dd967e2ce496e90b1253937be6f7926f1b5239dc9938e0b216237bc9938e0b1b5239dc954927d25a6398c96687bd169a401490e934b189229ec777838f1d714b6e8d28e711c4a4b6a993cb4d1b5239dc8028def264a29ec6fd52d3a5a636a473b93271bde4aa493e8b851cc649b49378be326d64b347e191f524e62e946d48e771bde49bc9748b4d200a4c9c5fe8ca119e633e46828cff197e436495888c50cde2644692910f1d4a3e52969cda91cee37bc731816b259a382c5a69005264a29ec6fd4da9969a37bc9378cb11bfe36a473f8e2f02d64b4c9688def1d6247949928e0f16fa37bc75891e51e7e49bc9928e0b246e4b4c707916f16da3cb45758cc3088638645a68e710c9208b49e28e14a5a34aa4993900525a24b7c93e8eed1c162e147e4937724f208b495886492242341c67c8ddd0cde3534641870d27962bac887516fa4de2ff49a58be322de37029e2ce7f02d638bc9e28cbf0cde4f2c3868c0d19053ac653d8eb0a797351c9e54eb1a5a62d3466184431c3232c470a822d0c9239c47588e26a5a738bc73f8b4d24da37bc66184431c3232c46cb92d31fde4b4c6cb8e2f1cfe2d349368def1962332c7e4822d0c9239c47058e2724f2466c8fa8ca519963f241168def0c9239c4705932514f64792652d2d124e63294115930d19053fbe70a90051c9208b43248e711c16389c9929279233608ac8f291f519060d247f74ccb9b523bb471292d31b2e38bc73f926d1bde330c2218cb1199649fc6d48eed1c4a37bc65d8da91dda38946cb8e7f02d638bc6f7926f1a9a29ec8f293251c16383c1158c830e1a3c6c5758cad1c363dec69f8e611f2a231465f4cbb9cf23cfc53d91e4a4ff39c47058e27264a466c11591e5190647d444e8fee999737bc9378bfd26962f8c6e08a7b23ca45bc5b64fefa61a3c9a8b7c09b138e45ba79fd26f17fa4d2c5f18dc10aae0a048b752d3969a37bc66184431c3232c4969921d16fa361c79f52d39c4e383c9938e71264a4794324822d14f6385290ed26d1bde49bc5fe934b17c637045918b5122df435c93d4f3f9cfe05ac79f8d971c5e2d346f7926f1986110c70c8be31b8245bc7058e71197e08ac3248c83045a352470a921d1cfe1ef475c521da4f64e8c0e29037243a2314386923725a63cb28b7ce7f0f7a37bc5f290df1f8a3ae493e52d395d632b470d92d31f292d369368def24de2ff46508be5169a4aa4993927d22de382c90d8fef1cfe17ec6654fefa69637bc9378bfd17ca32848b78e0b24362d3c5a69327255249f45c2926d053a2c8c2fd8fef24da2d349938def255249f49378bfd17ca32848b78e0b243617ec6658575264a37ec8bf8e251dda3f24116864926ee4ac493c8b85053a2c8c93f8ef700d23ae293fce630bf635346588dff24fe3cfc75a8ddd1bbe3aa41a48cba9fdf466c2d08fef208a41f41c68baf2271332e5c2829d16461ef40b58efb199545be5a693271bde4aa493e8b8524da0a745918d8124de45bc858936b1cc6339c96685fb27161ef40b5913904ae2c4c7a14b4d969a39c496c8e771cfe05ac3de926d1bde49bc5fe8ca1251a49e470785fb281e37bc73b8e7f251a49e470785fb02d63ca481b540fa4fa2c8c14e8b851e86448489c8d051626332c86c4b4d9cee39fc0b587bd24da37bc9378bfd269632c46508be51c16389c86f921b0bf63f145a88ccb24fa0a745c28efb9e862c4c89c5279a4de2ff49a58ca117ca437c90d8fc524f240d2946ce771cfe1ef49368def24de2ff49a58ca117ca4a3477d91e51cee39fc1eb816b1c5e37bc9378b7d0bf64f145a68cbf246e0e446a38ed315d63c84656940f1a654a36707928ca6ef49bc5fe934b19422f9486f921b1f8a11c493e528da1be486c7e28b5124fa0a7458bceb926f6466a77dce771cfe03c40b58e2f24da37bc9378bfd1986110c992848d1c1e17ec5a69237034e353476987831b723bec2fd848d1cee39fc078816b1c5e330c2218b17251a4dda77dcccb21ae49f45c2928d24fe4dda665d34b169e4e2c665526d99422f946f7926f17fa330c2218e19269632c49368def1986110c70c8efb1e124c242fd8e15219e08b43248e711c164c9445791e4a61337bc7848e771cfe05ac70b526d9c4e383c99390df24364c9473b8fc51ce22d448f28e7f24fa19243de8b81045a3f2493690cc99972cdc59c82569d6339dc73f816b1c2d3c2677d926f2552401493e8f091df617ec8024f099e122df45fe934b19422f946d48e7f25be1ef40b58e0b2272486c4018b511b0e)) (q (ReplayFast.packedGroup 6 0x2f94650921b16a62d445a792ab236a1b9c6f788cf1aa23e246c392d71bde4bcc6a88dfb1cfe0b8c26291e5200a1b9c4678f891a562f8c76c92731a4a4c9c8f2863323fe37ec73f92f3098a40143738def119e35446cb8477132e190c6138def196237fc6b982a1201e12a46ee4c279d8a4a6c1ea8e53184e3824470865b183238da993d2e30f2a394c6f68dbf11c20d0c0098e371f6e23146188c2d22be3ef47ed82cf1ace31aa96bcc8304164b8c3ca8dbf1b7240940098dcb1f6e3ccc9398c31226e4b5a8c4d34b2396382c5f28ca124362d4c5a791b51bde4bcc46784c51f1246249a591cb1c162f94650921b16a62d4495591b50dce4d8c6f792f3119e13146a89327266a46040d3800d0f062bac6dd8e7b1cca394c6569097212a30c464a907b12be082c89f934518d64a2c90792cb1f0d4c9e6f792f3255618cc6c384c51f12330c2218e1925623adc73b822d1cfe38bc7e48e15099a287474c8e73264e37bc66184431b1e1b542e88c831e4e082c9865327a64e37bc9798d512556361c5db88531b5e3dbc4f88c8304164b8c3ca8db9204a4dd49c253279b563ab49a18caf19063c9c1058151261946268f28dfb2562401473f8e2f26d60b8c0068e5320f6082c89f8c831db249ca9a2cc791fce306c3808f791e0144fe6f79335001a394c64a895f15d6425c3c18be32302457c73d81a7186a35446958c4d1a4a483c6a08c1b06de359c89f8fe718d5472e73192cd1502472c9828def25e6233c6a892ab269632849a28b7f0f364624993923918be32fc15088c51d8a394c6f688e1251638da993d2f31bde4d2c6508b7f0f36462491c86e7197e0e441508ec525361e541ea8c2718d6382474453459bde4bcc31993451cc64b34262933f119e48dc99a9181001a32fc7298c9520f64c9c6b98d9704164b6c4cb86430952403a63ccc4d18f24bc47eb51cba60a37bc97988cf1aa24aac695934b1aae2ff496e8d23239648dc5bf879b247232fc1508ec5253618cc3ca83d51ca636fc2788309073a40948ae906911c23f648d98e3718be294c6379101221a3f9422b837320594bce6f7883325e6382c9828e6319f24b3407886b5246e352c2629335267e00343c18aeb0792394c6f290251c3618cc9a2919d1cee38bc7388649045a3f2477693bb17fa434436a841d26514346641820b16da441465f895f07e63ef462f8c6f21a24aac69f8d632202452a868cf7b1efa363c4ba90691f1212349178cc3221a4344838894f04e236747af8fc10b422cbc2dc8256a7774bcc7058833260a33e491b8def098a4cfc99a800d1ca618cc9a2919d1cee38bc6a58e63259a03c49dd81a7211e4be49308c831b2e1b54994508f90664bcc705930519f248dc95593bb034e1b9c6f784c5267e4cd40068e530c664d148ce93271cee39c4324822d1f923bb47178aeb1c36423c3c190251f12123473d8dbb0792352c61a8e63259a0f5c0788d2b1986110c65f8e3d1cee38bc74c9371083a460a71ecc8304164414074895f0cf642b462f910318de38f498c90d1222e09c47eb8f5f18f2285c7be8d6325a54c664ba87011fcd4ca67c4848d0c863d92993ce771c5e3a646f78d4b1cc64b341eb9181220e4c9c65f519da33a4ca4636519d9bde33e49588d4b233a398c9668f8925de12340788def245e4c6412b8d9714aa26dc5b691051fe232fa979c8331f1237bc6588dff19422f9486f917f25e640d48f28dfb16ca389473f8e2f1a96131499a8eed01e240140068fc925de394c116919b0c9218cc8ff8a55136e3a947c48def1b2e082c86d847919053a965b691051bba3fc66b98ff099f34d2c65092e986020a040c3921da43a40d2936d035166e2cf490ed0d9169b2ff4869519d994246747128eed1f9208b43248e709fe30f1c7f84b6d9bde36a66a29260a68b330c2218e7326893e269558cc3088638647c490cd045a19247388e0b1b524aac7c48e771986110c70c90cd045a19247388e0b19422f9473f87bd1d9637bc9a58bfd24362d445b692ab1f1239dc66184431c32433411686491ce2382c7178e9919422f949b18e7f07ae37bc6588dff098a20cc86791e518064bcc75b88cf26d646040068ddd1ca64c9c83d4b6da5024c9493c91e51c8a433c3dc8b6c9b5349bc8da8da9106647925b6d33d1ce54c9e6cb820b19064dc48c1533f9986110c70c8e15267d4b4e66184431e4e4d125b2d30523ca2d929aec4b126b94aae38f92aaa60b31249824dc1a6962f8c9698dc0a55722bc95552d3a5a611c451b903724f54b4e9378bfd2696328486b90d90ca649f2955d2ab1c163124969916f260b3bbc8f29304a5a737bc6a892ab1c16398c96683d724de330c2218e1902ce4b4c73b91e51c5e39c479f8e990c9239e41168ea9034e38540068aeb264e3c845b652d382ce0e4c6c38def1aa24aac7058e63259a03c43de926f17fa48bc9a58be3255231b498291ff200a49f46fd8557246e3aa400693271b2e082c96d86d51eca3d844db933d161e3f0a5b6cd970416320c36a93711d9e36748c18b6d197d4c9e6f28e5318c23ef44af9104a55749bc5fe934b19422f9462490df264a486c7e28b5124fa22bc77791e51cfe1ef40b3900507264cf48ff4b659c162d929b5cdef1a96069c7694c6d99422cdc59e8c6d1b9a434c9b58e0a96cb2d949584b6d854223147d4514b9bde) (q (ReplayFast.packedGroup 6 0x4b828b9d26d22e53c167829208a4db49b458350fb9b4a43ea63dcda518f52e6e9d88e6b260a37046418e7f150205ac65c864916964dac7308cf31a92353c6aa8df3223e377475b80bd1bfe48cc88d4b4d9f8a2d3486b4dc19cd639fc0b58ed4a6d7308c610865b0dce4c1460e8bfd1ad639ac73f816b197219249d8936b1b3e37047308b9b1bfe4e846ee4b9ba60a2ff47358e7f0f7a36c45f08fc7269e3f1493d8b211b0e3d0a6e0d3051b814dae9d88c831cd639fc0b58ed51b814c1665c86491ce236c45f08b7d1702389c93d8fc71f8937067358e7f0f7a32e43248e711b622f847138fc7269e3f1493d8b211b0e3d0a8f0ce6b23c237ca8b7cc211ab642747298d5520e6441453d8ee8a0e70e2c1058ee89ab737bc1a48d5500d6146c5fe8c05180e31a447082ed12fa1cc4316879326b63e5c6228d251b26358c7ca8f7b1c9a305c1b7838b18ee39047ce8c571ab608a483990771846308432d5279964203543ef8ffa98df32e43248e71233e40d45ce8e271f8d41ae8358c6f1abe44f2957d2af1b6532865fb8bf9192d326e7238c9b0cb149be2ba8da71cc54bce6d1934f1ce2389a6d1cb351ce2389c6d14d319a6237be6f792f324de328493c916f1b82382c91b9305186a352c9b5800d0f06394c84e8b9b0cf6472c53d818d16a12e6e979926f194249e47058dc1246e4dac006909d1ca637bc6a58ba117352d4668f9106994332847058b51267e4bcc93792ab1c8a4c1479f923726d62bac84b800d21523c9473d8783034e30d462480f11bde35445fe8f891a562f8c6268c391b2e082c8818c6918be4a2c8e584771ea619ec1ce8f0d18360ce48bb913d25a64bd46b38e06a20737bc61c820b1b2e32847058b51267e4bcc93792ab1c8a4c1479f923726d62bac84b8f210f0640946dc83c9034e31240788bfd220631ac167906f25562d44979926f1942382c72293051e7e48dc9b5800d215229747a9506fa0e241bc6f78d511f12313461e8c37182e173c8bb92d31a4a38447d181971a6a474261ccb5125e649bc9558ca11c1639149828f3f246e4dac00690a91e4a379472987831bde354461c8c3b220a3d4c4af85cf1f7a3c2c62f8a5d18d52d46979926f1942382c72293051e7e48dc9b5800d1ca62d446f74ca19c8a3124979926f17fa37bc6508be521be4c9490d8fc523ca37ec93e92b31b0e0034729934b200a2d462ee8f38a6974d2c5a887bd162e3e22624ce6325e6312473f92cd1dde382c9924e459bde354473192f31f124aac72290651cee4aa4802927d053a2c8c636820b069231cc98687bd155e49cc2ba92cd207a32bc7058da71632357c6614c6da5564bcc8328e77255249f47c48b231bde3914802829d24de2ff46368e63169648bc9a5907f17820b3c28d806b18e61ef43a38aaf0aea380c96690591d0e40f475a90611c162ed420e8b5316320a1423a83c91c7216848388997233636743218eaca0ff31cc6f78e4520ca39dc80292f324de2ff46368e6316963e24917934b0f7a1d1c3d68aaf0aea380c7348e9520fe410475a906125ba2d3c5a992b11db2069c93989531ace3782661caeb1c363dea756c41120c531ce7c492f320ca39dc954927d164631ca832cdef1c8a4bcc9378e7f1c5e1ef41eb8e9920ca36ac167851b00d63ab46618c8316da343c979926f00d6146c16783d51ca641c40068d9d26d632549bb8d03004e382c7c28f670ac64cfa5b6cb6d1b2e063463c8d0f1f122ed4937806b07ae30f461b93771a06009c70592bf202e3e147d292d31b2236746c78e111cb23faa63ccc95186a4dac3c183c923960e748374b6d9c5e330c6418e9920ca36ac75692f324de146c1678e7f15021ef46f78d5116da44142e78c7926d632549bb8b7f004e382c91c8cbea0df41bc63cc06b15d60f246dd909718f241c2661cf891c5e3a648328dab1d5a2ed4979926f255601ac28d82cf18d239fc39087bd1bde35445fe934b04160d249868cc325e649bc035851b059e37bc31685351346394c73d8f3516da44149b58d9d1ae6173c64a8fad26ee35bc7058cbf0816323a661cf971b223114398804d06ee2a447298e7b1c363cd45b6910526d63dec6ce8d730b9e325467a8fad26ee405c6b78e0b0e9a323c65f50659c5e37bc6a892f3176e36bc6ac8c5f20ca38bc5db8daf18be35643dc8d871cfe2a043de8def1c8a3544979926f17fa3e246618443269632845f292dd192a4dac00687831ca636e48e5867b220a365c94080f11986110c70c8c3d186e3f2470a8e730c863d946c784f31e4e254c7085281845a192473892811c162c8c90d8eb918fa2d3c8cd926b1c914196641820b0692357c7bd87930b52394c8e5867b220932566508be525e64d8c7c48cc3088639e475b9281045a2c8c63e8fc8a5bb340c0db8ef0a39749bc5fe8def255634ac87c902aa5e720cc6f792f3119e4aac8e592dd1a4632543ca8ded1b7e41946dc902522ba0d0c009820b1b963edc880830918be3ef2832d2f31a464b745fe8d571bde233c2628d511a561e541ea8e531b7e4574832906911c20efc0098633236638dc7db918714a613c4184910d1ef2025c22b8c81205a0dcc8384c95a5ba355c6f792f3119e34ac64a907b26f219ec577818d2055472e8e58e0b22fe462460191e51c4a3bb47e4822d0c9237ec73f84cd1c5e4bcc26290052696) (ReplayFast.packedGroup 6 0x437c8b952979a6242e45bf8b0702d6399c70189a51d0e398c7348faf1c5e3bdc45390c3252e34c40b58e671c5e40646f78d3102d6399c7318e2f0502387473490b908e22d3c9d88faf160e380c99b84431c32387c3248e71179626947438e0b21be3f140b2904120aa160462e92fb18ba16046b0860f131a40848728e1b1afa3dec8f187a30a4a480c6ae5019972a37f294bd4072352406c70e9291252e33a4673901916ee400a8d4cd311cce38bc2c08b951bf9406e6f78d3102d6399c9d88e03266e110c70c8e1f0c9239c45e58e2f203634c40b58e671c5e31745ca8dfca0372e546fe93030f2637941678fbc96eb40d477e53039bde35847338e03266e110c70c8e1f0c924ec45888f7d206604aca00d40121b9480e6f7858124063c9c7e493030e3e49d285ccb7f02d6380c4d28e871cc63bdc45385752112059468590071d6a48e46818d0f21722cc488e8b5916e62d3c5a9904d16ea406a5b9cdef02d6399c70193370886386470f86491ce2382c80989a5160241825afd39318f63c12893c581179a379c7de4bcb9aaa354c7fbd0331c4e4372583cdef02d6399c70189a51d0e404c99b84431c32430c33e8ef7114e41f46808b071fee33bc5e18bcb224a449c5b78fff1c3e19247388e0b160241845af8fba9fef05ac70189a51d0e3fdc6668d011dee229c0b289a51a16501c98a8b31178e41345b990029fef37bc0b590131cce380c99b84431c324ec477b88a721863bfc7fb4b019cce4ec45804b079bde05ac8098e671c064cdc2218e192762430c4ab8a371fef3fdc8d48b0696032cf45804faf82d63ebc809cdef1cce380c99b84431c324ec49c48da49f5f34c46f7816b1cce4ec470193370886386470f86491ce2382c86f8b951c5e37f467f8b831cc63bdc45385751f5e387480993a125ba38a475a8ba9169211c451b8ef5255e40d492e85a916213bd64198efc975337bc698816b1cce380c77b88a719fe38bc7d78e1d20264e845c18e2927624cdc2218e191c3e19247388e0b175231ec9c993c110663bf27d7cdef02d6399c70193370886386470f86491ce2382c67f8b831cc64ec4861929706020a048be8b071fed404e0b58e0319fe3bdc45390c320262c1c7d78d311bde3bd48099393276a31ec87d8b0702d6399c7318b9524de380c99b84431c32387c3248e711c1638bc6fe93b1211210f45e490071786358462e85812816481c53d8b111c2a1e4c2fd88c121d235f46c38f4e9793404c583816b24de33fc5c18b671c063bdc45381651a16449491c8b4f22c641345e48ef89f5f3fdc9f488331df94e4e6038c052725502e67f8b671dee229c0b28d0b146e3334a0391632099404e6f7816b1cce49bc9d88e03266e110c70c8e1f0c9239c47058cff17063bdc4538db326c639745d48b351c6a301c6028fcb202634c40b58e671cc62e549378e2f1bfa380c99b84431c32059481e90070b02358462e92c11e6e2ca46be84731b0e502a809d125169e2cdc77b88a7247233fc5b3816b1c0605946859163209a2f2477c4ba99a6237bc0b58e672762380c99b84431c32387c3248e711c16437c5ca8e2f1bfa33fc5c18e631dee229c8be8dcd1dfe25bc9209173223a1e4c8038b1186922f32580d17d160d3bd6698816b1cce398c77a8e2f160238746f7816b1cce380c99b84431c324ec477b806914f6385472493db0f7222bc4198e731622433a580cb03160233fc5c1816b1c06430c94b830105023fda933ce2f24cd4e866348e691cc52c4691d8efc9deb2c0c5808cff16ce3bdc453816b1c06430c0b28d0b1dea3bdc4538cff170625bc88e8b1102d626949d0940516ae0c0477f858d0bf6361c5d44ef59fee334c592904516223bc477a8ef92026458c5e4904c9753422421e90c300b6269482881651ec23d3c5d48889040a3ebc5b5924c96232c445818aff19fe2e0c5b3816b134a4e8470193f1211210f4861805b1dee05946858b0f079a40c48ac858d0bf64d3420590eb166a28dc6c3901120ae414c5d581752252323a808cf651f5e071c808832917a2402c5e29012a1d72c0c58090eb19ee4eca875cef5269a280c730840b02d626940b28ef7218642247019053249a229c02d843d20c23bfc5aa8c8f179e3a1c01385fb1756071c7d78d871ec940c69268e031a1641148268787178640c487553a19c06009c818c1b71d0d4a6604d92a697732ee49a18e67266d2eee5dc8bbb2531469664191a5266d335640f8cd51cf945966988c471bfa3b5c6d68e2e99bf12ec6358c5f1f7935ee7308ddc9df32dfc6bd8ef8a62f2d0498b5217963e485a789c5cb1f754ff65dc93fca82b349c62f9414a7732fcc23693b8a16f23ac48d90b6a3c72ee48f14d8596423612a0ccb7f283150465948ccd28214b8e6a892e29f873c4c7e14e91968a467c748516999be45a28a6ccdf22992cc6598916497db2fec6f78d88a2bf2fe48af4f8197f23e026c1cbed1b0543fe5c890fe9c5f38bc32c52e79ce24b9a938cb7f24e13a361c88e8ca517348c9454e819a5a3a025e6cd6117993d1e43b8f46981330248184ecd97023b3272fcd751cbd361666a8d849deb33dc77a53bd96fa4ef291dcb2324754db6591936c9d47351c7514b63976a2d8a79dc58d1e7548266828ba4a3df35248f7523996fe48e27aec4b11eb94f8e58f93e2a3af475c73552e19652)))) (q (q (ReplayFast.packedGroup 6 0x37fc6008bff2132004c920800d11c21a147058b49193e2c348668bf31f923bd486f8fc52026380c70a91c71bde399c9d88c0117fe3c5c3819241001a4d5468e51c7a38e4fcc81a87531f6e46bc9b491d31ce635ac7e18ddd134a26dc56b81d120bd471e5fe8d4d1a464da48e34eb39bde48042218e191cce4ec47428c7b161249040068d4b1d653a1690084431c322c348668e8502ce3852843cdef27f22dfc73392010886386470f86491ce2382c9d8908721163d2c94f8b21193d410e6328d6921c12c3e6f78e67276248042218e191c3e19247388e0b21be481c81a8faea81737bca0550319cce4ec486e8f051b6631ea9fccdef1cce48042218e191c3e19247388e0b276213a42388c9ea0ef37bc73393b1179248042218e191c3e19247388e0b1dfa41f49f88c0120ed3a166f78b7f2402110c70c8b0d219a3f2473393b11c3e19247388e0b1d0a4fe457f9031193e13a458783551db64a5418d83931ce53a861d39266961f13a4587929ea06337bc73393b12402110c70c8e1f0c9239c47058ef51d0a4fe457f8b7f164211c48188ea120862abc6c38f549d4337bc6988e672402110c70c8e1f0c923a149fc8aff08e24ec47388e0b1dea2dfc8188b21161a433486f8fc51c5e398c8098fc30c023eac7509291115e3872821ccd308e22c847319043249a3c548238ea1178e4a448984ea1955e1d1c5bf8d0b1c0644948918ce51d4140c66f783551db614cc5908e67276248042218e191c3e19247388e0b21be3f148098f151f5618047e14b0f9a62399c7178e63252222bc70e4aff9bde399c9d892010886386470f86491ce2382c86f8fc51dfa41f49f88b6b980e49ec5824ef986024a7a9fcd20108863864586871f219937561a08ece961b37bc73393b1161a37549ed93f89d0b37bc69892010886386473393b11d0a433463d8db321ba30045ff90270f2a387c3248e711c162d2464f8b0516fe437c7e28e2f1cc615d49738d87115e1c7c70e927b10b64fa47559294a81730045ff9076979337bc6038c0520ed4e4e73393b10fbe216c66452019cce380c99b4da39c4e43746d98da318f64d3a8b9d0df206a40cc8b99393240149be65190fba06a31ea77acb37167a327a94bcdef1c42301c6028d1a9c4337bc707923d25e64cdc71086489daf36b45ca8ed6a03737bc70f4b739a42308c60f90aca0fb3bf495792051b632f8493d8db0a7e330145ff8e0d9c1a4aba899cdef1cba4d8c9da5267a4ce34c25e0cbc11d2a398a6d1ce271b4643746038c051b664fe277bcdef0f2a0f548158e9d17d632848134c9fa2fa31ec64f8e351f5f301c60293f8a45b45f49c98c7b24592c1e6f78d3102d6399c7318b0717823a549d88e03266e110c70c8e1f0c9239c470590df1f5e38bc77b88a70aea269496e8eb522664fc470e907d16e63bfc5e5901b09d24a0c17e8dcd10663bf280dcd311bde05ac73393b11f5e15d47318b071dee229c96e8eb51c064cdc2218e191c3e1924738907d16e63bfc5e59133235238bc4d293f11c3a2f0474a8d5f16fe38a480d8def1a6241f40b58e671cc62c1c5e08e952266317c71789a51c064fc470e85751dee229c96e8eb51abe4cdc2218e191c3e19243c985a91ca6458417e92e7269d406e7bd8349240541f66988def02d615d47338e63160e3bdc45392dd1d6a44cc8d48bc11d2a317c71789a51c064fc470e8d5f02462dfc9d893370886386470f86491ce2382c86f8faf20fa2d2480d8def1a6205ac2ba8e671cc62c1c77b88a725ba3ad489991a91c5e269470193f11c3a2f0474a8d5f27624cdc2218e191c3e19247388e0b21be3ebc51b8471179633c494b903510663bf280dce291c5633cc673901b16423ffc6c891370b523dec1a490352726481a80dcdef02d646a47338e03266e110c70c8e1f0c9239c470593b119e24a5c5d4ce0b21be40d44198efca26705ac2ba8e63160e3bdc45392dd1d6a048c5bf8ef1224633cc68091331bde34c45bf8b0702463bdc45391231de23404679816b1cce398c5e08e950aea4b7475a8d5f1c064cdc2218e191c3e19247388e2f27622cd41808e1d2352480c941834905fa3dec9a787931ca64b9a899d1a91bde34c40b58e671cc62c1c5e08e951c5e2dcc1408e1d08e2357c9d88e03266e110c70c8e1f0c9239c470590df1f5e33c46038c05252e40d48998b04a52f37bc6028c0702d6399c9d883491ef6346c3c94cf19692368c95792071dfa0d2467892e2a17337bc92052839bde357c7338e03266e110c70c8e1f0c9239c49d891a924064e141a49282960f37bc698816b1cce380c99b84431c32387c3248e711f5e38bc73193b11dee229c4d28e691d0e2c1c85c9297178e48e48d48ba91a6205ac8d48e671c5e035480d8e1c97532dcc94f830109d2480c70e834920063bf45d48c7b269d2ea67388dff1c4e3774971812b1ca61e4c76050039bde39c47058db3243643746ff8ddd02563b049208792a52f37bc698929716e605ac7338e03266e110c70c8e1f0c9239c49d88b072172398c7348e2f20060c0470e920306920b3c8938b951bf9400e6f7816b1cce380c94b8b7327622c1c99b84431c32387c3248e711c16437c8b98d3102d6399c71789a51c063bdc453929f27e2387485c8e631cd20d241679127172a37f2901ce0b21be40d463d8ca2a24f317489350199c16) (q (ReplayFast.packedGroup 6 0x2f9c8564fa79cce38bc36a8e1d09e611e462f8fa71cce480422193b11e361e0c9f98f271f9244ca9f9cd6712a645827d3ce672402110c70c8e1f0c9239c470593b11a9a45ca8acd2010886386470f86491cce4ec46a68d432801344668881d91e9934c668883e31e9933267428e6727623d647bb8a670d8e3322830d0131c06043c8304defa3323302830c09b20c14e266f79388a3b737bc8ed4e2d9bde38b2584cdef161146666f79198a7b737bc9ed53af9bde4eba93acdef24e94a4e6f79292a4bb37bc92e4d899bde2fec6c452539bde494a920cdef248137d66fa8d30a13337bc84c4df19bde37c270ece1d1a61479e8f38d309c3f37bc70f4fdd9bde3f72817cdef205d42be6f790ae98a337bc6284fcb9bde3f2a6fecdfd1a61346e6f78d1a9e3b37bc78e50279bde409a6eacdef17262e348c28df09cbb37bc72e4c879bde321a614cdff1f5e40c287dd0fb161d4e966339160a38b069c888509b97563b3a8afd15f20594abe2fd91c69dd3399c47d9266a0ab25847b34e87914e42fc0af8e031a063b3c7d28d0f06823a1a7c0ca2521c95006a009032a38f2c1c67f91209d0b37bc90084431c32399c9d88e85238e3e046f78d3120aa399c7178ee91c3a15d473192af1b4e426c8e391c5161e4ec490084431c32387c3248e71274a399c73192af1d2a15ac90084431c322c348668d4b18c230a493353a59b4634149d290c3135246a475a8d0f1ba93e068cc8b091bfe3a067d78f04a0ab37bc7338e63255e48042218e19161a433474a93b11c3e192473890551b46352c74050559bde34c47338e2f1dd238742ba8e63255e369c74a909b238e471458792010886386458690cd1f924ec470f86491ce2382c77a8d05274a26940b290c320aa26a47c08d170cfa41046828b671a1a334444d81171ed6413487f915915d23e9a7c0cf271f0234c46f792010886386458690cd18ca34b49f98d311bde399c9d892010886386470f86491ce2382c77a91c7238a2c3c84d93a5218626a40b29041134a41546828b671c5e3ba470e85751cc64abc6d38d0d161a43347e490e318ca497c7938cd11a2e226c08b91e31ed641346be90ff22b243a40e38d611ed23ad2871ce6724cd4fce0068e672762387c32491c7238a2c3c84d93a5218626a44d293f317e238bc7748e1d0aea398c9578da7186a020c6b4904321c62f2483c903117d637fc78b939f1a9e350c75a8ddd1582414a7c0cdfd1a2a3a046a78eb51bab2b0404f8fa49dd348042218e19161a22bc86652af9bde34c484d91c7238a2c3c90084431c322c348668e672762387c3248e711c5e4e849578da327e64e9486189a91dd237bc6988e67276248042218e191c3e192473891c7238a2c3c84d92af1b464e9486189a9274238bc73185751a9e3ad46ea8def2402110c70c8b0d219a471473393b11c3e192473892af1b460d6c9f94dd59c3a027c4f88dd49dd33ba47c0835b1c393ba690084431c322c348668c691dd23c6a7c0ce630aea46a475a89f11763027c5d853a59a0a2df4890539f9a5a30d470c90cd17ea2fe47ed8fa10aee3b4a71bcd2d1c6d4fce6f791c7161e3a1490084431c322c348668e672762387c3248e711c163bd486f8fc52026380c57f93f31696327c9cf93a51f854abe6f792010886386458690cd18ce471c8e28b0f186a3a147338e1f0c9239c470593b11c0634ac6a592af24ce35947c08e67074e499a7c0d1051b52441c33d8f8117ce2fc462c8def180a49747e58a5f21da347a7c0cfa11fb2439c7c0808321ee3f6a957cdef1a9634ac90084431c322c348668c67238e47145878c351d0a399c70f86491ce2382c9d88e030f2a394c92e800d255e491c5f8902b0aee444a84dd2010886386458690cd1cc6426c6f78d971cce48042218e191c3e192473893b11b06368c6a58e80a1373a546f792010886386458690cd1b2e399c70f86491ce24ec484d90a71b453a066308ea69b07365c731857518c23a9c6a7822b1d6931669579246a14f352c6338c691dd24894889509ba402110c70c85fb02ce3852774ce671cc63a540068ee91aca499a912c86307e648947de4f1198ca358478851af9cce2b1c9334ee998c230d47338de51f7a1d7c9338fa1013a43a2753c2cf24863a9c7de4e378f0637648dbcbf517f240b2614cd2d186a0b3c889800d0f0637646f28bf517f23ef462a902ca0a7414c67e8e03007212a47c28ce31a1e3a4c74351c59e5a37bc73393b11d66353461a91c72402110c70c800d0f062bac1e48e531bca427465691c517ce30c461491b720da2fd45fb8bf9205a38dc7ca88951dd2499c62a910512be3ef28e2c00d0f06353461a92010886386458690cd238a2fd45fc91af213634b4632902d18b2429a84dce6724cd429e853909b047a1a7c6c151af9a622c3490084431c3247145fa8bf91cce471c8668e2f235e1e0c8128d4d186a34b4740902d1aca0cfc89651af9bfa399c5cb9266a38b37bc0068e67276230d490084431c322c348668d1b17d63e849334eb39bde49743c18ea8a38f37bc74292010886386473393b118f64904584800d26aa37bc8e38e67276248042218e191c3e19247388eb31b462ff48188dff1d0a31ec5848b0d219a3f2470590df2026471481a51c79a6237bc73393b12402110c70c8e1f0c9239c47598da31d0a31ec5848bfd2062) (ReplayFast.packedGroup 6 0x45cc7938cd126b94e8e8098b011cce4ec490084431c32387c3248e711c16437c7e28fc31aaa354c8b993a31b45412692082fd22a12c0690084431c32387c3248e711c162cdc58051c78aea399c7318eb51c5e387478b8e851c06471c5da904f178241228e3cffd114e42fc1aa8edb211615d47338e631d6a38bc70e8f1716fe4ec490084431c32387c3248e711c16437c7428e03238e2d2c8e78bc11cce38bc70e93b12402110c70c913314f638528e7d3a1209e473c74d8d0f1b2241dc828841d27c24f546888e871bfa363c419907d16ea398c2ba8bc12742369c20e8bc72136008c860509b8aea399c7318bc12742369c74284b11c5e168484d8e1d1a4639a490082cf1ea23f245865051961a48042218e1914f6385283bc96f166a399c9d892010886386470f86491ce2382c86f8fc5202644cc7e1833320ee229c85f815f20a2340c78b8b7f1a1610747438f8508f22e9c5d684a9040a458c5b4904d165a18d43528fb4a0ef29ec70a51c79ffa15d47338e631d6a38bc70e8f172026380c82591c7178241da8e3ce631d0a380c9d0904f0d2a473a80acb071da93efe81f90411cfa15e487f8fbea0ef48042218e191cce4ec453d8e152265412690084431c322c3453d8e149ffb15d47318eb51a063c5c5bf8e852026380c7fe92dd224a25bc827904b176a343c5a99048a1f7399c9d892010886386470f86491ce2382c86f90faa35f46bc6a990190f26001c72992e320ed45a690084431cc63a142ba8cf51ac6357c7938da70962412280cc3491cce3dec6b09266a80348042218e191c3e192473393b11aaa3524a004f179cce48042218e191c3e19247388e0b1e2e14cc9d890191dfe48b280cce672402110c70c8e1f0c9239c47058f17276240644b7922ca03340647338e2f22d2405470e853316fe3ff48e39266a033399c78b93b12402110c70c8e1f0c9239c480c53f986924fe45a58e672402110c70c8e1f0c9239c47058e63276220cc77e907d20063a5417e9282a7f3399c90084431c32387c3248e711c164ec48be88331df9405690084431c32387c3248e711c163c5c580853316fe398c74290131c064a4477c912522462d1c6748123202945a678b85331cce48042218e191c3e19247388e0b1c5e398c9d891691e2e4fe473392010886386470f86491ce218342998b7f27623654028896f1ffa480c8e39266a2d338749488ef9193d3ff673185751d6a401c6534f178a66399c90084431c32387c3248e711c5e398c9d88f17200e4a4470e8ffd280e28dc238926722d22c445d44ffd9cce398c78b90071c5e4a4470e8b7f2402110c70c8e1f0c9239c49d88ffd1cc63c5c8038e3b2522367c330853316fe2c1c7428cff16f2399c7318e2f25223874238927515fd2de6714911b0fda2ed434a911f16ce3a145948b3716fe342c73393b12402110c70c8e1f0c9239c470590df1f8a404c0e28a851f862de46698ffe9ffb3ff451b8471179633c474a92671cce4ec490084431c32387c3248e71179646a48b493029ffb399c73190071c5e4a4470e8ffd1a023e9a7fece671cc6401c71d8e2f252238746cf8e851692198440285331a1648042218e191c3e192473893b11c5239a43f68bb50d2a2f0c6d18d531ffa33345878349059e449c9334ffd9cce3a1459491a91c5e3ff48008fff1662431c8418cdd1bfa358462e8c411cce48042218e191c3e19247388e0b2762363c1a48ebb22e531068dc8d87115e35f423a51699ac246a43c985a91bca29ec45791689f4f399c90084431c32387c3248e711c164ec48b99267238f0d248d48d61179a1e4c2d48a7b115e37948b452759cce4ec490084431c32387c3248e711c16437c7e28a7b106649d49578e1495ff2d2490084431c32387c3248e711c1620cc83e4f178a66399c71791211c3a3c5c2388b4910662bfa678cd5f1cce48042218e191c3e19247388e0b276246a46788c07180a2ea41a48f7b1a361e4a78bcb7f1cc63a142ba912522462d8c09193a11b4d44867428e0314ce3c0e1408f029d5b354c91f53819a9e490a8b4ce6318ba3ef49fd82cf27e63a527a8cc5d08863c9c78c8d69046a3e5c31687b31bca36e47de8c571f35426e2ba8e6317824e846d38d0f1d0a2ed420e8ac10daa12343849049071a1eec84d8f50978310745e08c5f22d218741a090131cce4ec490084431c32387c3248e711c163bd486f8fc527023f0c756815f25ba30a44d28ed51b4635647178dfd1aca352c71b9334a7032f0462f841d1d0a399c90084431c32387c3248e7127622c9c2d0938122423c5c6d151699cce2e5c9335381961a3f24900844309e64e047338e2f0daa3874279920108862c347e48f2712a6008c23c8d8f083a386470f86491ce2382c9d8915122a649045e49207206245a46ff8da31b922df48e38fa71d6d3c5e73393a1083a3c5c6148d4b18be35647428e2f188234446fe8d651c6e4cd2756c8c11d5934465d98d10a2432df4683912102ca430c82289a919de497a78bcd9f1cc64b748038e86a3c7218c7de4c29a402110c70c8e67276246645848c2898832c347e48e672402110c9d08e2f071a1eec1a08ecf13e238746c387b9188239ca92fcfa5179e3da28b4cd2b18be35448b48fc9161945a66ac920108863c9c78c8d6712a64fcc692915322aa06846a08bf922d201147ca50e397d6))) (q (ReplayFast.packedGroup 6 0x399c90084431c32387c3248e711c164ec499a8f2d1c42481c76a8cd11f7e05927fece6727422f0490084431c324ec48998fc91c2a3ff47938f3724cd3ff67fe8e671c5e3a146898f4d1cce4e845e09201088638649d88d312266385477490131602387c3248e711c16437c7e28fc3217e3ff481f904118be38bc7428d650c3a0d042088a7b1c3a27c44b085231d9e11444d490632186010c76a90ff1b463cc46a58d7d22cd3d366fe8aed1e9934c67338ffd20824e845e09201088638647178e851a6237f45868fc91c2a3cdc793930b14f6387279bcd651a5a317c6ac8ee902ce289487490e521ce3cdc8a8860f012e3ef4262875f21ea3f62701ce6727623724a068dff1c05459e87490e5001a183c8b350bfa24230a2701c9f116023a148098e031762027c22890bf20c221cca088cc9209623549114ffd9cce4e8489092010886386470f8e2f276205943dd8ffd1c3a2ec49c9915923323adca068d471aa237cc9908cc0a727399c9d087bb1c5e3ff470e8bb1155e05945e08ed52725456673392010886386470f86491ce24ec48ac8d4b1a9a4c847fb5393a402110c70c8b0d1c2a399c7748c5f22424ec490084431c32387c3248e711c16437c9c98db3161240d486e91e31c4d4e4e5868fc9224248042218e191d0a4e4c80390faa72746646ff9392a00f3ba45868fc918be48042218e191c3e19247388e8523c6389c9c9c4c500e63bf4739939326d9478e79c8e531bda00341a191e322252ec64f88bb09ffb2c349d08bc12402110c70c8a7b1c294c5e6b28e36973f14943d18b9e9eb33d645ad8f6ea243448498b8ffd2352399c731900725223c5c5838b012402110c70c8e1f0c9239c470593b11d0a404c7018575211602bc823908b015e229c85e93171ffa46a46cf8e671cc6401c9488f17207a40ec5bf8b071c5e3a148098e0312de0c047ae9007060202bc98b8e6325221b1c6c38f569ebb413c7ae936519de33d468a8dfd18ba4b8427082fb16c238e46c38f591b1e3d046be91b9274616849328fb09e8338fc8c252e1a62e398c80392911b0e3d5a823d04b16520a0482392e119de3334669936522e644cc9d18da7209e3f2462f8d5f1e4e05447bd87931bca3ef46c386a126463d5a890ce63200e4a4478b8b012026380c77c912120954c5e7fe91a91cc6401c9488f1716023a148098e030aea364438488d514ce369c827904b18be4e1409186c71df20c0498b860f0b52057c6c78ec11b3a3d046cc8fbc9ffb398c80392911e2e2c0474290131c0615d475a8ffd21164054825896f1caa1c2482786c7203d39568038e63252215d475a8b011ffa25bc8458f171caa1b1c80fc61d0682407a72ace631d0a380c9d08e55209d40567338e63200e4a445808ffd211615d475a8f172402110c70c8e1f0c9239c470593b11d0a380c5a48b2914ce0a04970904719de3364666936522e644cc6d3904f1f92356462f8bc1202a3c9c70a8da31ace26447748a931a56354488387951ca6497481688e117f245347c99029118e05f45f38ef6a00f2c0473190071cce38bc70e8e8520622ca459a8f1716fe48042218e191cc6380c2ba91a91d363e9c66993db1a024fd451b90470d2a4abc6d3904f0b52357c7148f7b06aa354c9f08cc11b924b1c72e53dba0623e9c66991a91cce38bc70e8e8516523c5c9d893db1f4e3c5c7338e2f1c3a40c474d8b07276248042218e191c3e192473893fd17963984a0053fd9f924ff466991a91d0a2ca45a492010886386470f86491ce2382c7bd80070b524abc823847110663af483e53db9cba4f6ca068d55203220cc2d48efd255e11c48235007a00e471a957ce631d0a15d46c88695270a369a75ece6727622f227d3cf171cce38bc70e90311d362c1c9d8913327463f247d391a91d0a2ca490084431cc615d451b8ccd25c2411c79386951ac6369c7bd8c5f27e616a274dce672402110c70c8e1f0c9239c470593b11d0a0d243d1913322e63f2451b92e11e4d40c67338e2f1c3a3c5c5808e632026380c8259031200e3a6c8098b011e2e380c825896f1d0a2c8c09e8ebd1f4d40c68098b011e2e380c825896f1cce38bc70e8b7f1d0a471c8188b27255e13a489183551db6361c9e652afa55e399c9d89201088638644198efd27b629ec70a4e9b969648042218e191c3e19247388e0b1d36399c9d892010886386470f86491ce2382c86f8fc518022ffc582883324f53a6e419907ca7fb40fc82092010886398c74285751ac6357c7938da7001e335c9fe52afa062404c5808f171c06412c5bf8e85255e3a6c9018e8506aa4f848d752039d0a404c5808f171c06412c74d8e67235248042218e191c3e192473893b124723bfca0093f9240546be73392010886386470f86491ce24ec46d191af21f540c6733901316023c5c701904b276248042218e191c3e19247388e0b21be3f148998fc31f9229ec70a90312742317c6af904906662d2c90084431c32387c3248e711c16361c3dc88331ce641f44db908708264cea818cb072746399c9d891331f922d2c81891a91e2e410490084431c32387c3248e711c16398c74285751b4e2ed48b491cf1ef61e4c6c388331ca6490483e92e716464fa475593cc9d3725bc5bf8b23053a13a49e68eab2245473e73393b122663f2490084431c32387c3248e711c163a146c783490f46) (q (ReplayFast.packedGroup 6 0x35945d68d4b17f52eb66cf8bad1b2e3b5c63187b922ae36446ec920102d63b546348d1307ae0b8c65b8c05252e4bcc74c86491b563c746f883411db213cc6738f68a2af429476b8c631aca31a46968b9922c2455c8a987830db223b48338d8b20da36246a18bf7223244547c553a19c0643a473d8d5d09ca4e848ab91550db223b4833906d1b122fd45fb8bf91a82350c88c8f8d1f1610a488a5207801a45448e28d9109ca3b5478d8cb71a9a352c70792f3240e19246688df6a35b2eec64d82352172496e5a08b3b1b3e398c65b925b09e60c2c78e91ad23212fee61a8e371e3537de90082e31e3a3b646f84dd9986a34b465b8dd91a3641b45f58be71bed2eb68528ed718c635946348c351a5a2e6427293a122ae45543c186d911da419c8368d8917ea2fdc5fc8d411a8644647c583932229438e70c84431dae34b48b58d6921c645ac70c8bad0885438e5dd8c6312a6454c8a8915722aa396473d8c35238a362c69c8f9917f6438a836cc35238a438e871906c9b1739ec78d4dc39c32110c8b58bbf1776370c5df8bbb046a3b5c900816b196e362c85c8d0d09e60c2c78e90330c9243747388c5d1daa389c1d38b1a9a1b3b5c9008bbf177608d46878d0d1b1a0f5c1718cb72496368c8068cd11ed63a5459990ff03ba2d9c754841d1db23da46ce82cf0ad63f947f4924124ba22bc95692f2a01b2efc5dd8ed71b3e40326e1ce33175b08d42b58bad0216370c8884bad9dae22bc1678c5d1ad230d46968cb710662eb400687831bca34846dc8fbd2056315c5f58fe7204d2eb62b591109fcf2fec5fa8f9c9637352c75350b99e5a00343c18dbb204a268c85c935b1635368e76b8bbf1776367c684900ca4973b5c9008c5d177e2eec68783d7196e2f1c2588ee119e6342468388af1d4e40cc6f883a7249643728b5ce190886398c90083d71b1e0e1c46e84f70516157c719925b1dae4cdc6418d1322d634345df8bbb18ba368c7f38bc71dc233cc167856b1d4e490c6cb83c91d9e36748384fe791ba363c1c3900d11ba363c1c38e6324b64cdc6418d130abe13dc6c6920107ae0b8c6848cd11ed62ccc87f81dd1d2a2d9c754841d1ed23674167856b1fce39ec8884da3a4020f5c731925b266e320c6898da718ba32dc6d1920107ae05ac1158d071ed22eb489d4da39cf2368c1d39089178e31dc91b8e0b196e34248b94c7798ee334464e8d7d16be0e9c62e8d1307ae10747b48d9d059e3ef4307824121ca41c469d922496bf3c7475b93631b9237fc5af4c77a46e382c65b9172a113344c90083d7196e3b846798cfd1a12489481982cf21ba3ef46ff82411bba02d48384da3996e48dc73c8da2a2d738cc70c84431b1e398c92d933719063a647238c9b24ae36ac6898d8f24020f5c65b90911b2e0e9c92f8d091a0e383c8b9500d9cc6496c99b8c831d2a48040b58cb722e63b547074b6787ae2d9c115900d1ed212a48b54ea99e3a19247388cb71b453a5662e83a71a963a9a6d3cd03004e3b82848cc631aca22bc3729155212235748734e85996e45cc71b8e0b197e4a1491b51a98e3e3bf292dccb319a2496a9d0cd6509ca45829f5cc07180a4faa701cc630452454c87084e51c054ab66f886489777398c5dd933719364ab474c4ed79dae499a614c7651dae499a990ce71224205ac6ff8e2726423772a03d1211502501a9f3ccf7042a4f9a890d12118524e846a78f1b2742353c7338c3523523a14006878315d637948128e1b1b4e3a5462f8d5f270a3ef432a86e524ce1d7c4318d2d21ce3aa48444e95a742353c5758e1b001a379473391a91cc63a5463b8f7d1ac2499a844c07f1e6531de73393a1235231dc9338ee998ba3ef26d3ce67274246a47bd8d6124cd410e0419042a18735045754b0d9ed22eac7b153a18aea399c7318eb5274244849d892010886386470f86491ce230a45868e631d2a352c8618c5d074e3a9a861ce6724cd2c366d192670456341c8908c29186a2c3490084431c32317476a90c31352369c7748c551c2a422487d8d4d1c6e4d526d3ce6718ba44846148b0d1f9215d473193a11b4e343c74a92010886386470f864927620b3c7538fbd1a7635346a1860f21f631fc8728dff1bba12a47b4830b08f23c9c5128e14a1133b54844843d04562c0473393b12402110c70c8e1f0c9239c470590df1f8a3a14809939508f23f0c460912aa47f352c9218db5247d4e8673391212402110c70c8e1f0c9239c49d88d592742317c5e08ffd1b2e08ac5868e15226635946148da31a9638dc889886307e63ef46e39396a267399c9334ffda24230a473393a1178248042218e191ffa3ba470a93b122653ff67338e2f1d0a3ff45d98dfd1aca317c71f8e211f7a1d7c431940d23b63cdc114915321c229ec7014f379cce38bc62f8e211f7a218c7428e3f1ffa2ecc6fe8d6527422f0490084431c32476c02691531e663cdc70a8b0c9c07254c6ae540d9aca34b46ac8ea922c21e0c8884ea9982a40ac3c19110a3b739ec8884e219cce38bc7428ffd176637f46b293a11782317c90084431c324ec41a1860f1cf645848728d7d1c423cdc9f980971c2a38748ed8e5d1d52503470187bb176138867338e2f1d0a3ff45d98dfd1aca317c30791611b2240941a18e7b1c7e48042218b0d1f923c9c7108e6727623654a058f329c43387417e91c51a26) (ReplayFast.packedGroup 6 0x3f145e78db12762399c3de919f1b662c8c96a8dff1f8e3f145fb8c86a5ab479c4f1918b26434c846e7518b97024ec473387bd0fbe481a5e7ccb91d6e321c6ff93b1190632dc2218e191cce467c5e78cb91d6e321c6ff93b11906399c0b58cb7088638648cf8db30e3e43348c58c87196e110c70c8dff27623a646348dab18be356465c8eb71f8e41b46418e6707ae467c60f8c2118462cd490d8bef1fb236fc96a8ec5206a44249d88c831a1241b473383d704c632dc2218e190e66385420e84791f4a33bc75f5109a212378c6a28d970bba37cc8588e14a31743546e7918b2762320c65b84431c32326420e84c51c2932669d88e9918d236ac7e3906d1906399c1eb8cb7088638648cf8c990e66233c70a903508f22f4a64ccd75166e4ec474c8c691b563f1c8368c831cce0f5c65b84431c32467c64c8fc71f8a4ec47338ccd25322fdc8f34c99a06a32641ea8e9d1066131475191e71c2a37cc36a929ca3173b546604bcf9b5e2f3c59a921b0e3e43349a1918b23cd2f3e9d88c8320da399c65b84431c32467c6d98dcf17a21c7c8664bd386823b3a5e8c6952573343c95c506da762320c74c906d18d236ac4f891e717a22f4c5e78e67107232dc2218e1923ae372472e8fc91b0e29ec3dc8e151ce61074321935e97ef3f249d88e670f7a32dc22188331b622c8c63e4ec3906622bc6904d8b9b163c6a8ebd3b119063a648368c691b5627c48f388af23ae37fc9d88c831d3241b46348dab13e2479c62f8d591b0e20cc6c48b9b19812e1668393b11cce05ac5c28ba49b134cd47e38fc51b622e049d88e670f7a467c6d98c1f184600343c190ad165643e46eb8bfd21a9475e8eb8c87196e110c70c8d89219a3f246ff8fc71f8a4ec46418e9920da31a46d589f123ce399c3de87b9106639cc91d8db0a5ab4ec4733816b1daa330276cd3b11cce1ef475c937b0f5d38b67168fc89b134ec46418e9920da31a46d589f1115e479a9b9c6cf26e5347e6108e53213a44146f18d5114f620cc68f506da76236bc8368c831582479c74c8bb71b56308461182cf1b1215ac9cc8bfd2222003484f90a11db2196a6c4d3b11b5e41b46418ac123ce475c65b84431972321c75b8fc9198e1ee47398d89106636c2997cb23265d4e6671f93b1190636bc6e08e99176e36ac65c86491ce220cc9cc8c35183e30846118d4b248600347298d2125a94e6671391f91cba3f24716c8332762399c3de8cb708863f1c9a78fc5165231f46d8518ba33e36cc5a48dcf198e32dc2218e19106636c45c0813d1bf229ec70a4df996464ec473387bd053a3d0a6c4d3b11cce1ef491d506da762320c6e08ac123ce475c65b84431c3241b46c48cb7088638646e492c11cb936266ff8d891f8e3f149d88e99176e36ac1678e670f7a32dc2218e191842308c2b58d4b1bf2490c00683c91ca6427c8509397231622bc96090cf1d9639747168d4b27623a645db8dab0ad63f1c641919f1b662d245fe8dcf2732233c3dc910a9c5b38b49a786e71d8636c499e8e729b134b04643533d96424cf29ccd3b11cce1c84131919f184a308481a93991a1211e46f98f471d7d41b665b84431c3247e49608e5ca27b30946278c21052e396c64b80c12279362e8e28d4b1a864ec465c86491ce2399c0b58f051bfe389c7308ddc973744840b58ed4a0cf308461182cf0ad6419c5fe90b9001a427c8508ed90cb5419e2b58cb90c9239c4833856b059e32e43248e71196e110c70c8be117ba44843de800d0f0642848148833173a2e6c71391f91f8e4d3c72e8fc51f9243346d88b2918f9419e8e291131e0a352c6e08e269db31ee4419910aa52f365c6c78fa49bb335246a991e09e07448454091b11e05455e5cd910a97f7059c65b84431c3243347e48a7b23ce3f1c7e293b11cce1ef465b8443233e36cc03984c51ce636c46c2936d10b6373a5d6c5d126b94e869d88e67150246c467f8ef09b9f43545fe934ea43748dc705921b1b9a32e47e38eb71b9d42966958fd8a7db2c8c9f652079646278c7aa51ad9ce601cc70a532190b649a292fc08321c92d665ac91249c9735540a88f7a96b32d6488e525b9dbe2c12740c46d2749437686e8db318f63a0297bc29725ed4eb66298e369d732c8c14e8eb89f433e8404e828327593e867ec8fa121ce1b448a84f9ba2422a0477f511fa24205ac5be911ea66337fc890816b1ce24cc262bcd4902563df2904d12102d62df49044c11979a1c340a88d5c9f0b0d041eb8721007233f47498ce31f0948066038c051a352fae5f58be72055428e3c990a31bca16a476b8d6118ba16047de90e9059e29ec5dd93f31ab945ae70c844322d648048d28d4f1dae358461a8f1b15d6386c7bd8c531c6d46968d28e62a40329ec6e150b98ad64442871cd4b272e0fcc8894dc39c32110c76b916b1b86438c85c8c691aca318c17e916122aa454c3c1860f1cb24cd470c84431dae48041eb8cb726a644447968f1b182233cc6a188631f7a365c62b8f9b1c66344c92d8e4b1b56497c279830b1e3a40cc324932121b942e68718dc322d638642218bbb193608d485c810b1f2e14d42b58e7b222142e670c8443196e38cc85c925aa1c7370c8b58e19088632dc8718e33235a438c7198e1908863b5c8b5920102d6359463192071dae318c6b28c691b3e30d46968b99214642949d08ed718c6))))) (q (q (q (ReplayFast.packedGroup 6 0x349c9648b2b17de31f46d852c99aae307c61192c8a59f48e46ee4d67a4d222bc8f35269a7622f3c6e48e5d20da320c7338a81196e110c70c9269219a359c9d88bcf1b92397465b84431c3249a48668c61190632e43248e7127724b3c93493b1179e372472e8cb7088638648668c61277241b46418e6707ae2f845ee8c21184615ac16790b9001a1e0c1e48de5214240a47de865b02ce365c60e8e1520e21b546ce8ecea59f4b3c99a9111034e3c145cd8e269acf46646818c911df22dfc5a691250aae1c7c6d852cfa7623a646d58bcf1b9239747e4906d1906399c65b84431972192457583931ce6214c0ac913d259e377289ed0971e42350c89e53b9986a307c61193b917e642b400690b91fbd49a69d88bcf1b9239747e48c83196e110c70c8e67268636bc62f92692332359c9d88bcf196e110c70c926923323a647338c83268636bc6348dab20da0f5c65c86491c0a2f3c83693b11906399c1eb8cb90c9233cc6a1928e9c0b3c6c5758f21212e44f46ee8cfd1c09359e7938d672126025c911915317de4d4a911d22327622f3c65b84431c3249a48cc8e991cce320c9a18daf18d236ac62f8d591b2a372472e8fc920da0f5c65c8649184a307c6118d4d1e5a00345758e7b215a3c8484b90c31a424a2c89e94151a8237747938cf519fa298c82a5223a7622f3c65b84431c3249a48cc92231d32399c64193431b5e31a46d58c5f1b9239747e4906d1972192473883d7233e36cc5fe939b1bba33f45cd8a63254e3c9c6b39415012e352c8a88e2723d231ba849cbcf196e110c70c93b124d246649118c8319721924738919f2126352c6a68b9b1c4e3f1c9a7809b2069424e9d88e6719064d0c6d78c5f179e32dc2218e1924d2466484993591d3231a46d58dc91cba3f248368cb90c922f845ee8c2118463c6c006878315d642848148f21212e1b9c0d3913d0cb637746cc86a114c60c5c991901ca6b335645f08bdd16e600349ac8ca8a1274ec45e78cb70886386493491991d32399c64193431b5e31a46d58c5f1b9239747e4906d07ae32e432490c31e3634e48498cf31a863c9c947cddd1c0b298c95350939ab2307c6118d670d9a454c8aa90792126396454b8e04a54f344c82a50c398464ec47338c83268636bc62f8c1f1ab200340c490aca4d34ec47338c83268636bc9d88c831a0641b47338a811d3231a47788daaa4474ec47338c83268636bc65b8443179e372472e8fc9244625847938d67013e3a646348dab1ab22a0470c8c25183e4b748cc926927622f3c65b84431c32320c6e48e5d24461b542628e14a4d349a46928d4d21863cb2683cd03170e4492934d3b11cce1ef48cf90371b622c8c4f1926923164872911d3b11d32399c64193431b5e31a46d58c5f1ab22f3c6e48e5d1f9241b450e8a81196e110c70c919f183e308461192231a0e4a9c6e690d3251e361c7bb528fa5ba46640d39111001a42848568d210dce196c3508e730bda4a3a7bbd3b11d32399c64193431b5e31a46d58bcf1b92397483683d7143a32dc2218e191eee2f5c767841d02ce3852953c3d7143a299c9538f6d19de339c5eb8f669a0f4ec47338a1d20da3a6464193431b5e31a46d5922318be35645e78dc91cba3f245408cb7088638648cf8db31972192460f8c2316922ff46e790d31f8a341c5fe93b11d3231a46d58bcf1b9239747e4906d190632e43248e711cce0f5c5408cb7088638646b88d0925ba46649cd8ddd1736298c7138f671a96344ca0a8f269a0f40d496e91991a9a3cb4a0a800d1e4e42b46898bef1b6239c46ff912107ae2874291896113e2278c7b78bd71ece3b3c67e8d071b2e377497b8e26a4471b1c91188d51eed4d4661a8c1f18462fcc42b90ad228e00349a84bcf9bfe2f3c96a929527622f3c96a8c351bfe3f1c7e28e670f7a467c6d98c1f18462e146e78c8b179e4b546ff8b85269e3f1c83693b11906399c5bd8c3118be31846d78d0f1b82405c6608d911c62349c6918d0f233e40d46848fc5196e110c6d9912115021c841318ecb1a1e342489083d706163b82765cf271f923b2c72e8bb51b92405c6ff86951b9e2d2c77f8c87273637cc7a3859d1e2620cc6d84c8b991600348568d87106622bc5958db11b124c146eb4c8b979e4b549d88c83266a2e6c6605295a3ce4a549d88c831cce05ac76a529599824a546a593b1186a3f1c7e28e670f7a32dc2218e19233e36cc6108e53272e44146cb8c8b1692373c9038e5320da4ec46418e6707ae467c60f8c2118462fbc76290ad206a317c684809f263e36ba903cdb1173a2e0409e885b1a46481c7a288eb1e36416c8674c8b9ca630849cb90a11f8e3f149d88c831cce098c8cf8f05269e322c9d88e670f7a32dc2218c2118462e0459087df1f563d540d38d6b111a23ac32d92ff1c91322e6d88ec5206a34246668c8aa52b003499a4c8b8136322a5c2cbcf25aa4ec45a48dff1b16003461a8fc71f8a320c60f8c2310663b0c6d890ad170a063468f8cc0979f37fc7e38fc520da4ec46418e671502467c6d98b7f1a0644945ac918d1b9e36c4140883323cd4b5665b84431c32321c96a90cd179e22bc8f34bcf990e37fc7e38fc5179e36c45c0929516421f7c5c08fc92762399c3de8cb7088638647d58f55111a23ac8d652959bfe4ec473387bd233e36cc6e7885b1b0e4a5296acdff1f8e) (ReplayFast.packedGroup 6 0x38b46af8c691ab2419c5fe87930eb218b41598c25183e313c9b793b11d3238b46348dab179e357c6ac906716962ff47338a81197219246128c1f1d6e2dfc091926d1c5648cc62f915112a643dc7ed8d491aa64cc2936d0370f262f3c7168d5f27623a646348dab1cba32e475b9221196e110c70c90cd24da419c5a5919f243a40d47e38dd91672048c5bf8bcf276232e43248e711cce2a0465b84431c3211c476c931322364e0c70a8b9f19e6389c4b48f7a9bb320cc6d8536fa6de37645e7536f9fb643dc3d189531c9a3e5c3038c1b243e39d2716d06716962ff45e793b105661a1465b84431c32399c8cf8cb917c236bc7ef851b1ab638b46c787a30a4a23749b78fc91a2e385479392cf00d6445c7e986730dce39cc9808eb71ff243bc9d88e6704c632e43248cd119aa28dc75d4cd5a69e435c6ff8db119aa3772877d21d206e43ba980d3b11cce1ef48cf8cc7260236c499e921aa6df39749808c869c5b419c7ef851b17fa18b465b84431c324d6c716862d179e419c7ef851b26b64dbc6ad8b4b17fa0acc65b84431c3232e432493011cba43348888dff1bba501c41990d9146e194c86b93eaa1b340dc5fb5111979e356c5a58bfd222138b68cc8c871bfe38b486650efa1de36c266ac653280d4c069d88dc91bfe399c5409233259e4c02888d2332221345e9d88e6705c632dc2218e19233e3f2470a8f27142e4d7468b8cd519a24362910cd5f18ce13948a8506797c22f747e68bcf20ce35249108bb70e924ae47ef5221979e35246ab8c25183e348c9b78fdb1abe3f7a833d06717c22f747e68cb7088638648cf8db3197248845e78cb90c92467c6d98d551aa6434ca01933121a9434e5e78d5319723adc8f05221a442434c27493b11cce2a0477f8be117ba3f345e792b91fbe397c4198db0a44346646438eb71bfe331c86a922116b62d545ab8cc70b9636c47e48cb7088638649d88e6706b6361c076825f219a385473992ef19d64772910d221228623845e783492366233c8f051439b622e048cf8db31bfe43545ab93b11be62f845ee8fcd1aae2f3c31688e10d0a399c0b58cb7088638646128c1f0b9639849108cc10692348c8d98f951fb62a4c8a18d5f1c2a3f7c6fc823526b643329ebcd57179e309460f93d6a573357c17e92b89cbf2f845ee8fcd179e1e4c4708685197219247e290371f8e0d246918f9522864cc44ba820b1d81434e5f08bdd1f9a2d245e7879311c21a148cf8db31972192486a90d3169a4cc410588331b62194c81a83491a463e547608e5f228625d47ef5403a76232e43248e671502467c77f903526623f1a833cbcf20ce33cc6a48d532805419e5f08bdd1f9a355c5e7862d11c21a1465b84431c32309460f90670692348c8d98fdb1f2a357c7ef936f228641b465b84431c3232e432493992762399c3de919f1b6637fc7e390d51f8a5014467932f1b6141b611a935b219a41b2833d3b11cce1c84131919f1b6632e48338dff1f8e435481a8f9b1d6e3d1c8cf8db320ce37fc86a8fc7206a3e6c6438fc917c22f749d88fcd1aae0acc5e78e6704c632dc2218c25183e30845db87491fbe357c7ed8d271e4e45146bb831d1e3223c44908ee69e8f37cc67d859d1e8e3eeaa01d3b11cce2a048cf8db3197219248f093311d6e43545bf9402a6df0acc9675405a762399c5408cb923c23304a028eb6a28b2f3c5db87491fbe357c3c986850092451446e8e4c976f0acc3428bcf184a30845db506785661a145e78cb70886386465c8649184a30848cc94071bba2edc5f08bdd1f9a2f3c3a48fdf1abe0bf495c4bb79cb6325c18e9144a573317c8a84ec3979e4ec47338a811d3232e4324940716fe46c46ee91231af2048c8f78daaa583462c8f353999bba501c8cc4d8ba762399c3908263233e36cc86a8f47272141b672e8c87280e37ca888cfc7276231a46d78bcf1cce467c5f08bdd1f9a4d3c6ad92c320694b3e5e7874923dd49a66a19284979f2f3c6e48e5d196e110c70c8c1f184649a48f392cf233230d4888906d1b161e0c9cc8c61205610bc9605399a4d2479c5e78cb708863864967919920da362c0068783186a372472e8c1f184643349cc8c5f1d8640aa836d1111b2249a48f393b1179e372472e906d190632dc2218e191cce0bf442b8daf25724332888cbcf196e110c70c93b1259e466493491e71b9239748368c831d32399c65c864910661ee44578a7b1c2a107488893b1179e372472e8cb70886386493491e7115e433496791991f9241b46418e991cce30c462f8daf27322edc95f8dab1e4e42e48338d2526dd44468888c351842308c0068aeb213e42845b98bfd221644f42b58e88a27b2f3c83693b119063a647338cb90c9236ac89e8f851bb9444688890b91bbe3e146d552cfa762320c7338a811d324b3c96e8daaa59f4ec45e7906d197219247338a81259e4ec46348daf1906340c93491e7179e372472e8fc920da32e43248e711cce2a0465b84431c32467c6d98d67219a2dfc6e08bd125724afc5ac8d911e4e373c7138dcd1a8a4ec46418c691b5e343c93491e720da399c1eb8c210a363a341ea844b220a4a5c7cb4dcda1a6373469392c91862451c0c68d1ea593359c9d88c691b5e2f3c6e48e5d196e110c70c90cd1cce2a04641906d16fe49a48f38bd11a062d645a68fc9257e3c9c95c8d910f7a)) (q (ReplayFast.packedGroup 6 0x3c6c6dd8c351f3a399c3de919f1b662f8460f8bdd184642b4595910b26a23f445a5935b221e2e748f793051f8e373c9b98fc516a636c46c38f54a217308c60f8c351f3a42b44198bcf1a9e3c6c3c18d2117fa305489b910aa6e74ec4733919f1b663f1c6e78fc5206a4dcc6d84d859b0a20cc5f08bcf1a9e361478d878317ba325c8148bef1846307c61a8f9d215a30bc8ae8d271a4634fc5758e1b212a13140c68f7b1efa21a47dc4c97979e353c6c28f1b0f063e748508c211846325c4198d84992f325c62f8c6b034e1b9c7444c9797fa2f3c6a78f1b15d6386c3c19025186a3e748508c25183e308461190ad17e2069c373865b059e11dc6358d5f226e40b47bd87c31e6536165e78d4f1e363e746c28b9d186a428471f8c9717fa069c5b98d6b059e4daa6b5c78318be31aa64bcf9d1b0a2e749828bcf1a9e3c6c3c190a1197219245f08bdd1842308c9cd9029192e35ac5e78d4f186a309460f8d5f18be40b460991369ad731ac2b582cf0cb635ac99893b11cce1ef48cf8db31f8e43547e29035021e4fb46d84c9797c22f3c6a78f1b0f062f7481491e722160bf49c251ef99721924998510f97fa2f3c6a78c35184a307c6278c210cde443c3c18aeb07923c848f78c971cb631ac2fe906b205a4e943668d28a2172f3c6a78f1b0f0631ac2b58f9d2142427c6108c23059e196c3dc910a9b0b4ec473387bd233e36cc6c28fc71f8a36c45918b811e8636147e38fc51b6238fc5e78d4f1e3636ec4d18aeb1c3632b43c19025186a3e7484e8bfd269e2dcc8c591e706923c048b78c6b1abe41cc7bd4f43a1aa04f46c38f429e032ff47808d9318363e5c63a8c449b0b2f3c6a78f1b0f060f245758f21259e3e7472990f11b7332e43249330a59f2f3c6a78c35184a2f8460f8c4f17ba308414b8ea3259e325c72d9029008a41ac691902ca0472f3c9d88d4f1cce32dc221878315d6408c6dc8cad26b636148f3535b9b76268c3c18bcf06924d6c28d93c69f3b2f3c0068f9d1aaa3c6c76192c119822df46ff906723ce32e47ef9405269e32f475b91e0997b4ec47338a8123620a0465e5405a5823b0c6ff906723ce467c6d98cb91692373c8f0940506023ada960cec31bfe3f1c7e28bcf1f3a355483391e711c21a149d88e670f7a32dc2218e19233e36cc7ef92c11d8637fc7ef8fc71f8a2f3c7ce8d5511c21a149908db1119e47247618dff1f8e3f149908db1253630847ce8ec50f2a233c5e78d5511c22f8460f8bdd18462fc48c98db71f9a272460b90c520554a6e6108f9d1d8a37b43ca88cf179e355483391e711c24ec46128be1183e2f747e6934f0dce4a6c6188c2d1fb6419c8f38ec31bfe4d3c53393b11b5a3c0c6438fc917c22f747e68f9d0e62238465b84431a4a3ccc793928b20ce479c9d88ec31bfe3f1c5e78b29270a36ba945cf0106de3c644f5928b1f923f1c9d88e67196e110c8cf8cd926ba3c9c6938d25269e4a6481a528ba51636ba7edcfdb1f0e357c6b18b291b5d4b069608fc9219a3e545e78f9d1aaa23843428be117ba30844678bf1239236dc3738fcc9f2b36c45c08f95169247246e78a9310b646fa7cacbcf1f3a355483391e712fa0bb447093b11cce32dc2218be117ba3f349a78d859b0a3c9c6b181511f294b0683391e72762399c5408e5d190e50646f95321a0ce479c9d88e670f7a467c6d989e316464c8483392c09fbf2f3c7ce8d55056630945f08c1f17ba3a8c9678fcd1fbe355c6918d5f1fb53b0e83391e7056632e432493b11ce2399c5408cb7088638648cf8db3233250648d88ec31bba3be41408557169a373c6d88bad20ce479c9d891b116fe0acc5e78e6715023a6467f93a1223a36ac6bc91ee975b389c6108f9d1d8a1e541598be1183e2f746118ea3259e3f347ef8d5717de317c8154f9da0ce479c1598cb7088638648cf8f9d175a46649748ec29f3b00345e78f9d1a9e3c6a7ced19f1bfe3f1c81a8f9d197239046438eb71f923dcc67d8df3233e3f1c81a906723ce0acc5e793b11cce098c65b84431b66309461093d720ce479c15993b11cce098c8cf8db3196e2cd404d90d5243e35bc2fe8f19157a3b9a9ebd34f1b9e4f5c8f58f27022e2d3c7734f739f3a321c7208dff1ee64ec49d58e669ee73dcc660906723ce35dc666809b2762399c13181171d7535de3c98bcf196e110c70c8fc91e4e358c6bb8d8f147238544b48f7a9aef4ec47338ccd0136098c7ba4f73a0ce479c1598bcf2762399c1318cb70886467c6d98cb9184a30849a78dcf27ae043c7cd8c871d6e3f24793811719a23dcc6b7859d124235dc6f94bad801a2f3c6a78f1a969f35bc4908d769f3b419c8f393b11cce2a048d893be9aef3c6418e8d769c832f3c9d88e671aa64eac6604f959a4a3e541b78e411f3a15147cc4b29979e4ec473382e3196e110c70c919f25fa40d43868b2905022d3c6438fc91c2a2eb47934b2996521c249d88e67196e110c9898ffb1e4e33bc7e49251190d4bf604d92fca6bb4ec473382e3196e110c70c935d17f63852833c00d179e419c6a78f1aa0cf2f3c9d887930eb2028417682b31cce03c465b84431c32309460f8c4f20ce38b46ac8c691abe48849b78d551d460d247ed8f7b1c9a34946cb8e7517da0dbc3038f911b0e35fc187926d1cba3f248668e151e4e285c7a7526d979e082c8f0536f979e) (q (ReplayFast.packedGroup 6 0x17648d153d98d9e467c8908b8127b2333c58f8cdb1a12485c7ba830b226a2e2a9dad3b517fa39749b1523d990638ba92bcc85234a13e45dc8e7924ae48f25d1cbfd16762d048be4f5b9b661b5420e8ecea03b44846d9861d0682387c64485ed10a640744f78f5b1746190c7678f1d12c228947194da79b66343c6d34d07a3f2155c683508da24242348664f5ba3ce32244cb8f5a9ae34dec8904feda3423a62592c8af2145334e62e912119a62c945638d611f7a183c8728d7d1fd946866d78daa96c700340d391129c1b2ff4706523d97fa391c7388e0b2479409e5fe8c0117fe409a94fc87b1cb54a8e6af8f7a9b9f2ff45fa8d291802409a733cd5f1ef936ce1eb9120998328748904bf785c644828f3c83922413f1e2669120997303c489051f995024482878c7212241307e0b59120a33f098c8904b5d8f7a448285bcd4f1e3543765fe90dca01333fc5c18ba4a2771dd42fd913a9f57394c9cb4b8b97162e043de8f551f563fec4409009216e2d729f3cb8727cd45ee66b8b1f22f54b166a68f1a9f3b493c4af8fbca2932fcc8a44fb797fa48b25f4c9f11b552c3620e83d701e2285c68984f31619346e68d8bf51f0d346e5fe8ec91a362f9e5f38be91f6d2f3e6ee919908e2501a9d8cbfd18c642ba663ce2f1c394e961be93a4996f44845408e9919064b746d54daf98d236ba5fecbfd196e110c70c8cc727622f3c7ce8e53258a467c60f90f123f239748668cb90c9239c47138fc71f8a46c45fb91e6983f331c60f8f9d1ca62f3c65b84431c3246648788cc0a58b331c60f8f9d1ca62f3c65b84431c322dfc8cc92c4a33f2ff46638c1f1f3a394c5e78cb90c9239c465b84431c32467c6d990f11c4e33048fc8fc7233239747e290cd1cce373c6638cb90c9239c45e78f9d1ca643c47138fc71f8a330460f8cb7088638648cc8bfd23f2397486692a317ee479a6e7cdcf06022fdc8f34e6797fa32dc2218e19198e467c9d88bcf1f3a394c87891f91cba433460f8cc1233232e43248e711c4e399c5408e991b664a7c89291231b9e2d8c09191a11b5d2ff66638c1f1f3a394c5e78cb7088638645fe919921e233025fed3b117fa46c445791e697fb331c7ce8e53179e32e43248e7117fa35c48788e2697fb3e747298bcf21e2331c65c8649276239c47338a81233e389c7e38fc5206a2ff494f8301231a479c1ad8db097fb4ec47338a81247232e43248cc7198237747388e2717fa3e748558bcf233e36cc6278c4b1b9e43547518e9d20ea276495191e71e1e48647798fe11a7e319c9be52a396fe4ec47338a811d320a04892912319d2339c0918dab18d24a8c6d74d71a762399c5408d711dfe48cc98a4bfd97fa331c60f8f9d1ca62f3c65b84431c3230845bf924f1bdd4b168788cc0a31b4ec47338a8109d24a7a5feccc7197219249d88e7117fa389c7e38fc5183e32dc2218e19198246647ce8de51cce2a0474c919f18c23ef438f88af059e36c48f38dab231a46c49624bfd9f3a394c5e78c21249d331e60f8cb70886386466391e714f62ff466391e70f7220cc8858b7d1aea3e74850909f2762399c5408e991842308c67f8ef1223a36ac6bc82cf22ae196a663d10b16fa4ec47338a81198e321c60f8cb7088638642628bfd22162df49d88e67150205ac65b84431c32467c6d98cff1df232f488e8dcf017a37fc7758dc90bf62f82643cdb1190e33fc6f44c87983e4ec473387bd196e110c70c8c871cc63f242fd8e1502ce01cc866923b1ce52ff66438e630bf638525f0ce151cb9331e8858b7d183e4ec47338a811972331c75b8ef9197a2d32885cc1f2762399c3de8cb70886386465c8e630bf6442c7e48e1502ce29ec2628073219a479c73991b124763adc6638db0a2174ec4733816b183e37ac6434e63a762399c0b58e169cdf39bc73151a3a346398a75aceb51cc532ce6598e62983f2f3c9d88d4f186a3e747338263233e36cc60f8c231e361e0c88591e717c22d245fe8d851cba331c6e48dff1b9e42b45f08b49233e36cc9d88d851cba37246ff8dcf2216479c5e78d4f1e361e0c8128c351cce1ef46128c1f27364d046918ecd205a2cac6af8d6322024d9a9cdcd851cba37246ff8be117fa442c8f3919f27364a4c8f58d8b1be542b66d88bef215a30bc8ae8cd91a464e6c94991eb272237ca6c2cbe11b0a32dc2218e19219a31849dc4be1a216479c5e793b11a9e361478d8dbb0f0632dc2218e191cce467c5f08bdd1fa22d2c6dc8e6b1b7236145f08bcf2762353c78d8dbb17ba3f447338cb7088638648cf932b1f3a42747298ec9179e43c4922851d1a394cae8668e5d26564eac7ce8e5321e22f3a9d5d3ab23f139ae7358b9d1cba433488791ef1f8e4d3c7e29035199a36c493c8b211b5e4dcc6338d91226d36e66c28c351f3a32dc2218e19183e308c6dc8f211cba43345f88c6121593c865e78d4f1e362bac790878307924b3c7ce8e5318423b148f04db9979e353c78d8aeb1e421e0c1e492cf17c236ec5ee8fd11cd636e47e3934f1f8a36c473f8bcf1a9e361478d8cb7088638647e49023219939fe72e91e09cd72f3c7ce8e5321e1442e5e78d4f1b0a3c6c5758f210f060f247ce8e53196e110c70c88332216433472e8b9d259e43c48f04b9d9b9237fc7ce8b9d23f239ac73f919f1f8e4eac81a510b98c220cc5e793b11a9e) (ReplayFast.packedGroup 6 0xd0c307898d24a6439470d88c11afa3dec6c78d871ebd44b689690dd1ac23604642860f131a439484a8e1b1afa4ef471392371ce22dfca0c8649197e387c6f88d4918ae020c7bd8f7d18d638cc6c78869177e44dc7dc8d9117ee39f45ea8e46a25b3e846f886491d6e39c47138f3b99fe3cea5eacbd502463fb2902c7951bda36fc9c293a586864e9284bcac71ac2311c6a990971ac236043ca8e530f26481462e8f7b27f601fc87250979b5244144af8c5d1f7a0d0c307898d2816409487290971c363dec7be807f10d244b46348e74a40b37b41a18fa098ab37fc5638ce31c3e46648668649283237746d48ded06863e829d6cc5527593b867e290df1dc2382c91b8b49240a49743c191c49dc33b845a4920516763fec5bb8e1908864cdc6cf91a52402405c5df8fc71776356c81b501796924814900879316ee38642218ffb16764cdc6cf91a516fe391c7708c9b1fda405c81b8d5506923dfc9514fc7946e4b0a80bcd01146e38a25bbcfc519d3387c3248e711c16437a7fdcee11f8a437c7058e710c9222bc6f84ee196763b847fd8443266e391c642828123622dfc6744ffb9f8a437c7058e710c92386470f4ce9a24a448c6748ce702463fb406a8ffb16ee405a770cfc51dc23f1c5a492051f8a2e3470c8443190a437c7058e710c9237c497e8eb3206d2e367e28e1f17193b8691b8e0b21bd3f1e7e28fc7246e39c43248ee11ce219245cb8e1f1c323b5c2214ee19dc2370c0b38f1c9dc3110c70c8e1e9f8f382c86f4ca99efe31847bd84730b52439476b4dff9bfe43726aecf332709452642b9148a74b3f8c7de502197024f52878c0271fd930ce6968c651865338e76b8b971b8538de756923f0f2a337e6f6834319bd2f0e0108fbc96c72eec98b92252225370e76b8c5d22ca301c6a58b5d186a48947539113262e2eea603d0dd180e383c7138e710c92387c8ba8e47172a3b5c8b28d43197e370c5ca8ed722ca350c86e8c071c4e39c43248d4f16c5370e8d28dc3083a2f0a6a1cc5d186a350c94287831c6e4c5c6358c551d4d2f0e67e84a900723b3c7b48bc319c643c47f64b639dae317469691651b0230d47bf8d6116c63a9c5dd925b2042457c8729161274a26cc6ae4b639dae35847bf8c5d1a5a30d46f88ea71f422eec3078de51d022fac8af8b6317ea32a292dc8ed0b523dec7be88691ce94e969d290e49b8738646c08dc2980b317423990e0980f17ec70b4dc380461b547118dc3190941f683e8c07180a496a83ed07d18022ffc92d4e93972e3b5a8cbcd611c6d2e464f88ecea2cf31748b34b8da1be4bb63248e711c153dfe2c08ed69f4316046308fbd0b0235846968c610ebe0b3c5dd8d591f4133865a0933723623be2608c007045235842c08c5d182243829c8c151179a3b5a6eacdf10b4237527c0cd691f013c6647d8ed696bb0e9c76b4f5980563b5a8bdd1a5196e009c6d753e7855a4412804ceb71cf246646f88f1d1bba020c2548e2f1c65423691b9239197d4ed684693b4983f307c804513b983e44ea8fcd1f927cd44868bd9120961b2c348904cc199823d625acd1f916b14f365ae93cc994f47e4653520197fa480275ccb5d1d714bf697e9120a6232d7498852f397fa4bca91cd1f924714fc65fe93f09d672ff47594d7b983e35ea7e4cf191f912f265fe8bc8a8172ff4a054ef597fa3bd264fcbfd193d48b65fe922c97972ff45e54e17983e385a96ed1f925b93be68fc8ef8a2e72ff48b952bfa57e448268ccd1922414dee9bd9120a77f47e49df4cfba242167467d82630e424e446708f7ea4ef2ff493b5361a3ce4d82906cc1f241950668fc9418a7872ff49e153bd983e4ef29f7cc1f27dd4f065fe93c0a7d347e49f4526396ba498a9eacb5d27a94f8e9f19120a2fb2ff48be536d96ba4db2938d27122414cee8f3933a9e77307c79d52efa5de448292ecbfd24b9494e5fe9252a56b47e495a5343a6864482989d313224149065fe9240a33f467c9765315a3f24c52961d2c32241398660f8e60a1332ff484c51f5a3ea44827fdcffb22413c9e7938fc897ef2fdc5c68b911b1e05448cb4ef1a3f23bc2714d1f91c5145d65fe9174a19b43349da4f1f9e3e4ed27eecbfd1fb940be5fe902ea15f2ff48574c5197fa31427e5cbfd1f95403e80791209dab307c76a50f1a1e23a4a739ce731f91385670a93b49c6b2ff471a50df97fa437a8c8cbfd232146ee66091ba9bab3f1c6ea5017a02e4482766cb5d1d99375e5ae8dd6974b307c5d24db39b663b82648d1f919213a5e5fb8e969bd7307c6f54c8fa1e2323a728ccc11ca144968fc9124a24747e4891511da3f244728c2cfc7230932e67e385589d9f36cc7674f6f99823dba798cbf71e613da66d98f689ecb32e47b24f6399723d8a7b0ccb91ec13d7e65c8f5e9eab2d747aa4cd79f8e11d27a7ccb91e9d3d2e5ae8f4a9e5f2fdc70f8f1d1c663cbc66b83cd19362f1c74b4e9197463a427c3c8e10f263e1c69f8c5aa62f00349d893169b3f44846cf8cb71b5e009c5e84ccfa3f22ff46818b7f16b2367c70f86491ce2382c58f93af199d2c7e5fe912117a248b2667cc9b266e31a465b4e1d97fa31748174fe3859e3f8a73ecbf719d2339c73e4e2f9b66344c279841d1ed14f969f291209f933f249da4fed9fda38ba5ead1f917a9446e8fc911b2246340c91e8e1d0742)))) (q (q (ReplayFast.packedGroup 6 0x48c67f91231c1e0a048c84d819ae643c45dc8e710c92387c5da9097257e38cc6b18bbf17763dfc6e18c071b02263470d8c5721192ed66b990f11efe425c92a93371772370c60392371ce2192470f8e19236232147018bbf176a2f1c5dd92311ac236041a1860f131a33dc8728e1b0f4635f40418c571d82335c65f8d9d12ea102c01c8b271c46323c2dc92529b0343c47bf9255059e3ef267bcbb91ce2192470f8e3321e22efc9188d6117764cdc6e18c07246e46c46428f7f1c320d0c4c68e1b1622315c65f8cf71b02363c0d88ec112ea388a6c0d097177239c43248e1f1c66285c5e38bbf1b8636047978e9724a6334489d8e0f22e5380e64288af1b0235cc8788f7f1936357c9188e031a5a2e646ac93371b5e391c7f692551772370c60392371ce2192470f90a31e76383c99d8d5f0f464fcc4a98f7b1d821ecc47691551a72352473a8e591f320a9c7cb533ba7f6183c3dc8fbd19121d7c4198643267641e47db8b4921f943c67238bb91b86301c91b91a521e2425c8d28bb91b86301c91b8d0316ba3b545bf8e0f16b22c7a5aece47234a2ee46e18c07246e340c7788feca1e306dc8784d739772370c603923722ea307c7074dc39dae361c5cb8dc31ae646945ae8bb91ce2192470f9097246e340c5868e33171e107436a84f91eca2eac7674b8f990a4e9445781b7004e3fb47238b8f16762d045a18b45172637545a68fc31ebe479c7954f5f8f7232229d2cc5d274a36a484653a58f2a37b46df93f3274935ce5638d531b02425c602924f1ae631746b08c47177239c43248e1f1c3236a465f8ca921ca35f44af8fbd0686263470d8f7d1ef636744348d8f1c463d7c5dc8ce3246e16e42058c8e9ebf05d49298f5f23ea123469a8e329953183c97d925a980b35846238ded180a48125dccbb91b1e32a45e58e0b21be3f1477a8b391f86425c4608f64977343746548bb9277a389c70590df1f8a2f2c77a8b391f8645d492a8ed71182361c7a74ca9a1ba2ee49de8e271aa632a4705917524aa36046cb8ed7188e3584902924f12be3ef4307898d27f6386c8cf8f7a995338fc84b4f4f958e354c6b091b91afa3d3a8cfcd8f1796382c86f8fc51dea2ce47e18bb9212e1e8c0a88c8522e64bf4916810f233d2f2e86e8bb9277a389c84b92ef179632a49bd8ed716ba2c0c70590df1f8a3604902924f220e40d44af88cf19a641f48108c9ea40b1e547298793205e38746b090e527f6481403f8f7aa6f7311c76b4ca99dae43745dc93bd1c4e2d7484b92ef17962c9c5818e0b21be3f146b08c05195237b48839035119e0d249bd907d190a3b3464f4bb99c16425c5dc8f61190a2c0c86f8fc526f6327c7498b8127a940d686f926f206a40cc59a8faf1c693d8684b85a1234a107436a848d1ec12ee68d29097083a382c8ba8e471772382c84b90df1f8a3bd459c8fc31d7220cc83e4bb9990a1b545dc8fed06822e4259ccb39167e48b27b1c8c11ecb3d9426c8f629d2720cc83e50979d26425a896d419197d34d63d18c84a53f1d6c62b8d490e9234d494f50979bfe36046e48dc31dae34b484b8c5d074e44b48d2841d1a1e35141508da90f2a0f546f68dbf1d3a30246ff90971dae0e9c6878da91bda0d0c1ea8e9d1b7e1e541508d45225a469462e8d2d1b86410c7178ed7212e0e9c6878da91bda410c1ea8e9d1b7e1e541508d45225a469462e8d2d16fe340c5928d13194e3c9c6bc8ca11eb622bc6424e2fa33238647198e2f244a3282717d1a509e610747178ecf19ce32cc4578fbd266e32141678be91d3130268668df11c323adc5bf8d03181235a49128ca1201e0d0c62e84f91f7a32147018fe2a01f329c7ad80bd036a321480786430f723222604ce191a5a36049fd8e331aca30247178749194332846ce80d11cb63ea47118d2f0bfa2fac8138fce964b13e44578c849a1f37fc6e1912d1b92343c6ff912d234a22bc64286d51b862c9420e90971dae0e9c62e8d811b92369c4578c85225a31a48049419196e32fc99b8e0b1d2140266ff8ed71aca370c89691a5164a425c1d38c5d1b0237248cc8e792012377487384a922aa38bc3668e329b4f2eec1678fbd0c1e369c73c90091bba43942548cf51ed1343e6f886491d6e39c46ee8e0b247245ec74893369b4f50646d38cbf1936382c7484db3895238ba592cdff1a0633f473c8ddca25b425c76b83a718ba36046b0912d1aa62c947bd87a321222eec1678fbd0c1e22bc9fd4d139a2613cc6d95097a77a383c74890dd266e370c84b93bd1c4e48dc6878c69196e39c43248df10c1e4e14272912c9a1f437499b93bd1c4e39c43248df11b8648dc64d88af190a44b48d891a51a06343a84bced71b86425c91b8e710c9237c479d8e0f1b8e42546e19097246e3cec7078e710c9237c476b8c691f4232dc7489336a12b3a4499b8c9b115e3e8464291a522f6343e36a8d0f1b65371e6e19097246e3b5c73886491be2340c7d091a4a12f43749de8e26a25b37fc86e8ed718ba370c6e48f7f225a3b5c6b08f7f18ba370c6428d53212e3dfc91b8e712832192465f8df11b52371c7d050979c16425c84a8ed7190a315470c8f7f18ba370c84b92051bfe354c76b8d611efe31746d491051ae6257c7de8cd30c1e263464f93851c3633845dd8f7d1cf225d46ce8ddd1c4621dc0f78c8ea12b4814882895f1f7a) (q (ReplayFast.packedGroup 6 0x2b5c67d8c9e9777059c6ca4f599bfe3d646428bbb1b2a37243248eb7283237746d48ded06863be48d28fa11dad3be66ff86491ce2382c6428bbb1b923adc27c8ef89eb337fc6428bbb1b922ee47ac8fcf1e3a46943248eb7192239c46708e0b193d40a692e87831e352fae8138beb236e40a27e7cac71dad2eee76b8d4b186a2eec9d68f1a9777365476b8c651a9630d46958bbb1b2a3b5c6328d4b001a394c6f2910512be3ef25ddd11324860fcc0d38bbb220a35943ca8dbf236e2fac7408fce9cf739ec6f690e29b2b43745dc8d95234a3b548518f1f1be23c643248e711c16389c5b18cb7068637b46d48f7f199d32de86e8dff214637c46e48d95234a3b5c76a86491ce2389c5b18eb71c162ee478f8f1918ba3ef416784c514f632dc642933709f2341c5d150a3a1ba2ee46ca91a51dae3b548518b631c4e39c43248f1d1e32387c7078c3518ba34b46238d431d2232fc99b84a91d32476c1a1860f1cf6502c5e48f8117d6303c5fa90b9204a00e470c8c351a5a31a46b291611b56457c79983171a9a45ac647903515d2388a85cd0b91775476e86e8bb91b2a469476b8ed521462d8c7138e710c923c7478c8c5d1f7a0b3c350886314f62eec6d58c851aca476c4f8901d21c12d8e61a8ed718ba311c1d38d4b1d4e2d8a851cdff21ba36548d28ed71daa37245dc90a3246e36548d28ed525ba45ec64293431fda391c8ba8d95234a4b748bd8c8526863fb472384f91dae2ee41d38e911c1639c484686491b524adc78e51759c1e45d291bceb7246e3c747058e271e324adc667cf39206945ee6ca91a525ba340c5bf8ed71daa45ec6678bb914f63c72667c6491ce2382c748517ba66e391c8bd8fed199e2d6495f8e33163e382c70783a72749428e86e8d95234a3b545dc90a31bfe3b5c62e8d951b922ee41d38de30f2a394c6f68dbf06863ef48158fe31b0e35949c490e51b2230546be90f9230a13144198b931e3a321499b8eb722f64efa6f1ced7074e2e5c62e8bb91b52378c4af8f7f1f7a3c743078ed7074e31747c0902724ba40948b291b9234a36a453d84c5190a3ccc87c934320563ef41a18de51cf64cd49c48bbb1936495c748908d1c15378e76b83a71b522ee48828de31a6e34ec8738f7f0cca3c72873cc5d1a5a438487390e9131a3ef43af8fe320f24e2460a80e921e5428e7138e71246e192478e90a314f63212851c4f9277d3dfe6ff8dc90c923adc7388ddd1f36382ca038d55946e327a7a5c6011e95365676b8dff1b2a35547bf8dc91772311c6b08c5d182239ec8518c85179a428c6ca8c111c2631746b08d551b863dfc3c985a91c3637948748fbd20563f8c69093851aba03a403f9212979b2f349c8870d1c2a3c7478f93fb1c6619246548e71250a3adc67093131c1648b2851cd9521462c426cacdff21ba3dfc6e48bb91b2a3c743248e711dae2e5c8b38eb71dc237ac7134d959b2a29ec6424d95a1ba370c7bf8d951a52424476b8c5d281a454476b82cf177635643af8c5d1a5a370c7ec90dd21223b5c62e8d611a523dfc6df8e1b21ce46e43f88f7b19e6352488f912d1c4d3f662628fd8a2a33ef41a191511bda44b48dc8e27266237ac73c540d9bfe43746948ed7172e3dfc6e48bb91e3a192475b8e711dc237ac7134d5da04a35727ecd0f31fb145466b0860f131a37948128f811c363ccc62b9151177542466238ed69a533b5c8b3cd4f186a370c7bf8c471a5a358462e91671d4e2eec6948c471a8534a6654915f270a26cc6944dc39dae43746e18c851efe31748488fbd059e257c3af8863177650349f78795249e36646798d49225a389c5be8ba49b3337fc86e8f7f18ba42447de895f059e2eec9f78795249e16a4431875f281a361c3508d991ac2370c6428b491b922ee47bd8f7d10d232246b08f7f18ba42447de82cf17764fbc2d48f7b1b1e257c3ca924f177e361c6e18c8523764cdc72391b11fda35a45e34c899d6e466491b8f1d1c3232247058e270e1a388c1b6936124124642848d40b068542de1a18e7b216d4fbe9c28c152055370e6e18f7f1dae358462e90a327de14943d1909127f62eec30792faa7df43746b08f7f17723dec6a98e271ce2192453d8f1c9b873b5c76a91a51b86355c7308b7d1ac231745d28deb27de33cc7424dc386923b5c8518bcc9ad33b5ca058c109bcf379c7bd511f8b1a447a989c281262544b68969236a71335948a8502b9dae317469682cf0ebe2eec6ac902aa56f31741d387951ca637b46df9025204e3e041a18fbd1fc629ec6b28f3322a146e68dc8d531ac231746d491071952066c87251b99aa6358462e8f7b23721e4c33292b69dc337fc6a98ed71ac231748b28bb91e3a48143248da91bba32a4a0c93fb190a1e8c8518f7a97472e8c77e4b379b9237fa59ecb3d1c3e192259ecb3d1ce2382a59ecb3d166e48b286bcee121ad36966d28bfd2711333e66790cc9df337fc6e48eb71df2324464f525f9ad2497a5dccd871772370c60392371ce2192470f90971ae6391c5da8d811fda380c73e8d7321e2360464d8d5f1c06391c7f68bb51efe425c92a93371772370c60392371e6248dc2d491611b223be47788f0319fe383c64f4f319c962f1a73ece33142e17442918e7d1e6239447b78cc116660a045ec8107223a43fc5b88b6f0b4e32e458e8b46978f2dfc77c93bf1de2) (ReplayFast.packedGroup 6 0x352c156923f27ce337c82e53e793ce4f9a61acd4b186a385c70f864924d2377467e93ad266933f667e90cd18ca417492f8db31e4d41766a587950f064172934cc351a9649a49d692f6983f059c8664faba4d20a847d5800c9c2f385c60f8d2a9c2f385c8cc4dbf9d8a233c7298dbf1c8623840098be69a57385c70f8b371d4e3adc6958d551906082c70f8649262a39c47058d531c2e2cdc75b8e911c3e19247388e0b1d32354c971879507aa394c92e8e9d0f264a7c72987931c3e19247388e0b1ac23dec5bf8beb206a1c346024b7f96fe501c8918ddd18ae36aa94fd02f253e2fac9e19035119e357c7c383491e4e1c346fa8d191c294a7e5bf94072246377494f8daaa5c7387c3248e711c164b8c6d78beb20693a467489035119e4b8c7298dbf1c8623840098be69907320c7508e1f0c9239c47058ea7171238a47298dbf1c8623840098e91206a35444678be69c533a9c9718e9120693556695871f21992e2670f86491ce2382c5c490351aa2233c9718e531b7e390c470801317cd2e265c48d011aaa38a48d191249aab255c6aa4be797ce469c7e54e9197d63a4298ad315158e499a98ace17262a382c8838e3f0f2a2e6481753159ada387c70b8b371d6e4c546a98beb206a233c97187951ca64974470879327864d2466353159b364c5271fce3f256e3172883cd53220e499c3998c5ca62b387c3248e17166e3adca038ddd1c7e4c546d48e530f260f5474e8ded0f2a435c6088e191abe40bc6ae929f18d54c5681a8e919d222dfc6808f9b262a38a464f92c325fa1fb48278660a6930d249a44daf9d322dfc70f8649280e448c6ee8dab054236bc7628209262a40d25f5cf9b1aa934ae7538d2b19063a8470f86491a5639c470b8ea717d6435c70f86491ce2382c75a8e17166e3adc77e8b87219a37fc6d487951bda49741a193c118c23ef445782cf2672446a891c12311ea448a695cd2b1d4d375e5c3829d1bae0a745c38f549baf375c64f4efda1ae387c3248efd1c1a4fc45b54f5588e23d52695ce171a56435c70f8b371d6e19247388e0b20fa361c9e64d2ba1ae387c70b86491ce2382c6ff820b1a552fae86b8e1f166e3adc705907d1bfe2fac70a8da90f2a49749e0936d00e639ca9e6cb2316fe4f3464f93e508e23d2c6d24c5d98ba35846238d531c7e48146d49105225a32a44af8cc727f63ef43d18de697d741f414e8eb916464f346d293e5193d34ae8668d531a5636a43ca83d51ca63a743c98beb205e21ec94f8e6697d749746b08c6518ae2fac6ac8c6a9bff387c59b8eb70c9241f46ee8dff23f2327a733ce6718d5468e10491a29c2f385c641923d172e499a91ece1f0c92385c91e92431bfa2e646a18d7a9c2f490c70b8d4f179e490c68d90351a0a2df45d24d4f8bf638525e7d2431c2e2f3c9218e1f0c92353c8148e0d1dfa385c6cb920d206a1c346bd9269001a1e0c5758e1b1d812f3e2fd8e149a37353c96283790e1a00345758cad1a35386659e8e9299d33864674507d967a41f26ffcdff1c322f3a80dce19203535ee6bd8dfe97fb38645fe8b08a33338648cc8dfe9e4f365479350cd9c32433276fcb3d1dbd387e70c8e1e9c4f389c86e4e739b2a39ca70ace191c2936966d28b3d1f8537766ee8dfe9ae335c49ea8c9e9d4f386486e8e1f0c9239c47135243a1ba386470f864924863a9c9218e191a9e387c32490291e364bca753ce711c4e320c7538b9724cd3a9e6a590291a5648f46cb8c351bfa2e6462e8ea71cde359498b8beb22261e543078bc322093c6e6cb8d4f1e36353c6959029186a311c6b08ead1c3a2faa78dcf1b1c6e42bc0064ead8f2a3ab492d5243a1ba386470f86492486386470f86491a9e40a489092f2a487320c7388e2724862e5c9335243a486352c91e8c351bfa4eb499a5243972a352c8148d2b247a30d46fe9243247a37f46a5800d1ca63794882895f1dd1490e92191131cde35946318beb0f2a0fcc8824ddf9c3237fc70f86491bbd4486890820b1a49448610590d71a9e448473d93351c322cf46d28e15219a00343c18aeb1ca6386c75692e3206a4ed47e190af177235847608f7d1b1e21a47b2854b1f9139ee8908d4f0e66441c729800d2669448670c8b3d1b4a353c97b90cd1a56435c70f8649205249dc7068c351dfa44846a792f7186a39ec00393351a5600343c18e531d5a3ce48578ec11ac2185c6e7915ea24338548908eb91f853c76857800ca06b386470f86491e3a40d2890cd9522424bbc6b88f271ac6328a692cd251a9e30d4729924f1d5a0fcc8899197215d34960069334a32f31948cb4d639ac63494725915f0b513c767388e0a9abf358c7254ec19ef63b046af8d6118d617bc8574b3d9c322cf26d2cda51c3338646cac443177343745dc8d951e3a19247388c85234a3d6476a8e269b2b059c6ca4c859bfe2ee46428dc9216e3adc78e8d9518523b5c788860f1f4142de6ca8ed7216e3e8292dc7831a9e49a49c0925a990b32144578d94990b32147ac8e0f19fe2e0c5d24c85990a3f3c8d88e91266d3f3e6428d951f9e33846424fcf9f9e4ad42ab828122fa46a295ad0dd1eb236545dc92b50c92059c78e4fcfa1ba3d646ca8bb919fe389c738864902ce3c7277ccf9b1aaa4c52a0cc4e908e2327a7accf59115e36525ddc5cb193d3d665dc8f5917763c7267dcb812622))) (q (ReplayFast.packedGroup 4 0x327e70f92ed193d3b7e70f92eca0372ffc80d8edf0c9249dc7e24d23983e348c8a44c7b983e31ec9049241001a35347698b371cc2377a904cb49166e387c3249277241249ba63dcc1f17fa31ea59bce1f166e3a9c75b8bff1802355c60f8d4b204e1e5484c8fcb2816490470f864924ee3f145cc8c3317e6433476a9397220a38547388fdd1c16314c75c90a517de41f276acd4b001a0fcc7694c33983e352c920800d0aee3b4a5f9cc1f1aae2fcc6198fdc96932d2460f4bff97fe307a6abcd57183d30066008c1f983e3b5470b4c1f983e3bf470f86491ce2389a77ecefd1ada385c96e90d7247213e401391a1198e387c3248e711c162cf474952399c3e192491c8ddd1ce235141508e0b1df236fc81a4efd9c2e3bf46818e1f0c924fa47388e0aa7d34fa464f9419164249c260fcb95183d46868d08e98983f387c59b8ea71d6e307c86b8e1f0c9239c4705905d1c2a3ae477e92c525de40d2962cd4b258a233c0068aeb1b763b246568be6a5df385c20e90d725de11e47b18da49d733ae45c08d711b4941762628efd20ba2e0486b8e1f0c9239c47058fab1bba333c9318cfb1b4941762ee905d247e40ba67dccfb26222eea667c02b199e394c0069334a4c7385c93193e327b2327a60fce1f166e3adc60f8e15186a48fc78e9334a47f) (q (ReplayFast.packedGroup 2 0x1e5492088e10d0a354476288cf05424722600cea718022d2463d8e1f0c922ffc5828ce9203639c49378e0b1a024fa25ffcbff1802307c5a490270c1e1e5484c8fcb160a406c70a8f39037200ac6284e159c2a43346008c7b160a406c5918edf1bad43368668d23193e31ec5c384e912de446c1058c611f39) (ReplayFast.packedGroup 1 0xcff18022e946008b8318f533fe6008cff18f530066008ea718f6307c81a8f9b1692327a60fcc1f204e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10006040000020000040180010000004000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10006040000020000040180010000004000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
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
  exact peel_all [8,34,47,58,66,103,106,114,134,160,175,176,186,209,234,241,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b67,b80,b87,b88,b93,b104,b117,b120,b121,b128]) rfl
