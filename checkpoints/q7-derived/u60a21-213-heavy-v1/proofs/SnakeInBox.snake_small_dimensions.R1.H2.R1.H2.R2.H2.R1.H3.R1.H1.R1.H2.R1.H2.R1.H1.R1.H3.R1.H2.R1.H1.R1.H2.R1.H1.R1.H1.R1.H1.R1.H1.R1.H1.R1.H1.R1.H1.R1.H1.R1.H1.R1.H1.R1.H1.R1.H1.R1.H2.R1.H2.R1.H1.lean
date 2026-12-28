import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 56924943)) (leaf 99513654485013)) (.fork (leaf 137997233119323) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 51809779796) (leaf 4522493)) (.fork (leaf 86322065793051) (leaf 70926084087889)))) (.fork (.fork (.fork (leaf 53332286906393) (leaf 435857973953)) (.fork (leaf 1188499817268455153417153937504) (leaf 132506789388489))) (.fork (.fork (leaf 66527500754985) (leaf 89619526868995)) (.fork (leaf 57088803) (leaf 443777786579))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 57731273269289)) (.fork (leaf 96214716899371) (leaf 53689057392))) (.fork (.fork (leaf 65427854778423) (leaf 140200551833775)) (.fork (leaf 4407703) (leaf 85221748859011)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 48185458718)) (.fork (leaf 55530505150469) (leaf 57072417))) (.fork (.fork (leaf 4571573) (leaf 812149115899473287231209766920)) (.fork (leaf 4522491) (leaf 66528305913909))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 599)) (.fork (leaf 53008689) (leaf 136905775325399))) (.fork (.fork (leaf 56367819) (leaf 1158778375661147563935220793428)) (.fork (leaf 767577834835439090877182820374) (leaf 4424089)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 476799378221)) (.fork (leaf 583) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 886434585716887172541300916262)) (.fork (leaf 35737953542169) (leaf 4506057))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4522465)) (.fork (leaf 4325697) (leaf 4555259))) (.fork (.fork (leaf 55531042021381) (leaf 134702322065461)) (.fork (leaf 48934106603603) (leaf 4243781)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 139103053717709)) (.fork (leaf 1059748007188411278803332268172) (leaf 55630449))) (.fork (.fork (leaf 4276505) (leaf 43354087511)) (.fork (leaf 1188499817268446144018875940960) (leaf 931005867666333557036501762104))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4456953)) (.fork (leaf 70926889607261) (leaf 4407687))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 68725987057741)) (.fork (leaf 72019286728707) (leaf 625)))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 4243821)) (.fork (leaf 136901614297269) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 67626206978075) (leaf 4456929)) (.fork (leaf 443509318355) (leaf 43433863536647))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 67626341195803)) (.fork (leaf 99509359501333) (leaf 123709622395033))) (.fork (.fork (leaf 450892194535) (leaf 55990941)) (.fork (leaf 57645927) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 4538837) (leaf 742796666782183246296282071052)) (.fork (leaf 4432411) (leaf 140204444672215))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 125906229502117)) (.fork (leaf 4456879) (leaf 132507057823917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 671)) (.fork (leaf 56187573) (leaf 70926621139033))) (.fork (.fork (leaf 131404458746027) (leaf 4243789)) (.fork (leaf 124801482793059) (leaf 140204578889967)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 85221614641283)) (.fork (leaf 935920755438411884356153589818) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 4292909) (leaf 4334095)) (.fork (leaf 136904835801289) (leaf 58384705))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4325655)) (.fork (leaf 437334549187) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 57056031) (leaf 4522489)) (.fork (leaf 98416693764227) (leaf 53332287234073)))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 1208304440598833875863278518376)) (.fork (leaf 437603017411) (leaf 119311307448473))) (.fork (.fork (leaf 57662313) (leaf 4505987)) (.fork (leaf 70927023743073) (leaf 657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 140204577906811)) (leaf 1109271653573455062324326301760)) (.fork (leaf 44) (leaf 116008879808643))) (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 55777923)) (.fork (leaf 792339658304644129070137081888) (leaf 4342039)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 39033669476355)) (.fork (leaf 96218744217647) (leaf 95118293082253))) (.fork (.fork (leaf 140202833862871) (leaf 139104127590573)) (.fork (leaf 123710025179351) (leaf 4268551))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 53582199)) (.fork (leaf 31339638497305) (leaf 66524816023605))) (.fork (.fork (leaf 59930162520133) (leaf 62128917192721)) (.fork (leaf 53778831) (leaf 4563499)))) (.fork (.fork (.fork (leaf 54139323) (leaf 1247920940039705221737177612408)) (.fork (leaf 4276533) (leaf 56154801))) (.fork (.fork (leaf 62125695672361) (leaf 54319569)) (.fork (leaf 629) (leaf 99517815234611))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 70926889394241)) (.fork (leaf 4374789) (leaf 460154348287))) (.fork (.fork (leaf 4587983) (leaf 100615582834823)) (.fork (leaf 35737416605737) (leaf 4538831)))) (.fork (.fork (.fork (leaf 4407763) (leaf 15976151900248694787)) (.fork (leaf 56908557) (leaf 26))) (.fork (.fork (leaf 4276601) (leaf 41743278143)) (.fork (leaf 4530727) (leaf 125909316690019))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 72018749874179)) (.fork (leaf 52212482138) (leaf 53385567))) (.fork (.fork (leaf 40132468775) (leaf 1193447346517305449837751713954)) (.fork (leaf 70926889607285) (leaf 121510330736797)))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 66526963769417)) (.fork (leaf 635) (leaf 438945358537))) (.fork (.fork (leaf 647) (leaf 139104933028021)) (.fork (leaf 4407799) (leaf 70926889590881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4596271)) (.fork (leaf 14844279480323) (leaf 467671458581))) (.fork (.fork (leaf 119311441764505) (leaf 46732801155093)) (.fork (leaf 55401045) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 4399639) (leaf 5218911)) (.fork (leaf 56628540153895) (leaf 140203773255855))) (.fork (.fork (leaf 130307497500845) (leaf 58384657)) (.fork (leaf 4440573) (leaf 4440525))))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 14844816416771)) (.fork (leaf 4506093) (leaf 54712833))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 112711552966797)) (.fork (leaf 4587977) (leaf 72018481422339)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 452771472107)) (.fork (leaf 458812007165) (leaf 4522453))) (.fork (.fork (leaf 44535388905489) (leaf 66527500509225)) (.fork (leaf 4473241) (leaf 1105924))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 74225826193411)) (.fork (leaf 136905775308983) (leaf 4465183))) (.fork (.fork (leaf 106115288719541) (leaf 128107668906121)) (.fork (leaf 53331750395977) (leaf 15971647750865510403)))) (.fork (.fork (.fork (leaf 4489629) (leaf 38655893521)) (.fork (leaf 130) (leaf 139103322218709))) (.fork (.fork (leaf 47834058006599) (leaf 26941055115281)) (.fork (leaf 4260161) (leaf 62129454243913))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 55433817)) (.fork (leaf 123709622509721) (leaf 478275953455))) (.fork (.fork (leaf 44964896879) (leaf 64328208916533)) (.fork (leaf 965653078595662189055595044870) (leaf 812149115899509319876720754696)))) (.fork (.fork (.fork (leaf 4260137) (leaf 62128917192783)) (.fork (leaf 123709622493385) (leaf 127008827564131))) (.fork (.fork (leaf 140203907735727) (leaf 58384719)) (.fork (leaf 111610833232003) (leaf 585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4489665)) (leaf 131407143362735)) (.fork (leaf 1247920940039705221736103870584) (leaf 50467438656))) (.fork (.fork (leaf 55450203) (leaf 57731139051561)) (.fork (leaf 4309265) (leaf 4440571)))) (.fork (.fork (.fork (leaf 135804115935383) (leaf 4391281)) (.fork (leaf 100617059360903) (leaf 101717107974297))) (.fork (.fork (leaf 42682916941) (leaf 62129856700463)) (.fork (leaf 105015105675311) (leaf 124806046703747))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 25839664226311)) (.fork (leaf 53823291506) (leaf 43433863553039))) (.fork (.fork (leaf 4571523) (leaf 1188499817268455153417690808416)) (.fork (leaf 645) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 673) (leaf 990414902064898750246649135120)) (.fork (leaf 4506001) (leaf 66526963769429))) (.fork (.fork (leaf 53205321) (leaf 56335047)) (.fork (leaf 51944013910) (leaf 1228113899115955198962762645616))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 20 6 (by decide))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 911196409186092209084383756336)) (.fork (leaf 4571549) (leaf 85218258280459))) (.fork (.fork (leaf 106115691307167) (leaf 4440517)) (.fork (leaf 434515632827) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 154) (leaf 70927023808625)) (.fork (leaf 83022322917507) (leaf 4473337))) (.fork (.fork (leaf 54663675) (leaf 4440549)) (.fork (leaf 4342049) (leaf 464584073995))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 732911280207620468745741565960)) (.fork (leaf 4588027) (leaf 42280214599))) (.fork (.fork (leaf 4538769) (leaf 4456897)) (.fork (leaf 98) (leaf 4440501)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 53002939)) (.fork (leaf 52883652708) (leaf 140202833862863))) (.fork (.fork (leaf 457201197817) (leaf 4538829)) (.fork (leaf 931005867666333555936184696888) (leaf 7129))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 841863303177095435342177665044)) (.fork (leaf 50601672770) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4473289)) (.fork (leaf 4210967) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 56351433)) (.fork (leaf 112711552868493) (leaf 4506059))) (.fork (.fork (leaf 107211712913411) (leaf 732911281978507899821858521096)) (.fork (leaf 53331750412361) (leaf 66524279119897))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 1129071441495734758279361364040)) (.fork (leaf 4432411) (leaf 56695539))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 44025258081)) (.fork (leaf 99509627953173) (leaf 55040553)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 61029808365607)) (.fork (leaf 48933703852101) (leaf 76424849481731))) (.fork (.fork (leaf 70927023349823) (leaf 96210421866511)) (.fork (leaf 4342043) (leaf 56515293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 53331750412365)) (.fork (leaf 443643552467) (leaf 475188568873))) (.fork (.fork (leaf 140204578889951) (leaf 757673105447744466510940487698)) (.fork (leaf 54303183) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 52828443) (leaf 136905641074869)) (.fork (leaf 4497955) (leaf 50064736314))) (.fork (.fork (leaf 4276503) (leaf 57252663)) (.fork (leaf 45631544647683) (leaf 1158785629363652716749034913876))))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4211047)) (.fork (leaf 1228113899115946189564484649072) (leaf 53331750363153))) (.fork (.fork (leaf 70926889525313) (leaf 70925010083873)) (.fork (leaf 40669405231) (leaf 4473303)))) (.fork (.fork (.fork (leaf 4563499) (leaf 681)) (.fork (leaf 4342093) (leaf 1218209169838954549289179250796))) (.fork (.fork (leaf 4530727) (leaf 47782756376)) (.fork (leaf 55958169) (leaf 4473333))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4555257)) (leaf 990414901474535384244131266576)) (.fork (leaf 140204578660475) (leaf 134702322327605))) (.fork (.fork (leaf 435992208065) (leaf 66524279119913)) (.fork (leaf 54532587) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 4473225) (leaf 35737416605713)) (.fork (leaf 16079734143533146123) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4342033)) (.fork (leaf 4260193) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4456945)) (.fork (leaf 4588017) (leaf 4555249))) (.fork (.fork (leaf 55530505183301) (leaf 70926889590897)) (.fork (leaf 4506061) (leaf 56875785)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 172)) (.fork (leaf 105015105871919) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 4473321) (leaf 62127843418185)) (.fork (leaf 436126442177) (leaf 1129071441495734758279226654792))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 136901614280857)) (.fork (leaf 35737416622125) (leaf 96216999387271))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 53401953)) (.fork (leaf 1010224360840251973481320841240) (leaf 58219437)))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 55827081)) (.fork (leaf 46734143692805) (leaf 139105067032699))) (.fork (.fork (leaf 130303739125805) (leaf 84122371432583)) (.fork (leaf 136904298930377) (leaf 137997098901595))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4309293)) (.fork (leaf 631) (leaf 4522393))) (.fork (.fork (leaf 138003407790235) (leaf 451160662759)) (.fork (leaf 57731273482279) (leaf 53025075)))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 698225385127853240133640929290)) (.fork (leaf 123710025162959) (leaf 4489713))) (.fork (.fork (leaf 4587981) (leaf 38521659407)) (.fork (leaf 4399639) (leaf 458677773053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4571537)) (.fork (leaf 139103322218653) (leaf 48933972287513))) (.fork (.fork (leaf 16079800114231795843) (leaf 4358465)) (.fork (leaf 4522421) (leaf 4292973)))) (.fork (.fork (.fork (leaf 54860307) (leaf 4506063)) (.fork (leaf 473577759523) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 56548065) (leaf 4260119)) (.fork (leaf 1084509830362490931464203714614) (leaf 99509896421429))))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 46440415236)) (.fork (leaf 464449839883) (leaf 137997233135739))) (.fork (.fork (leaf 4391269) (leaf 4440565)) (.fork (leaf 46732801122309) (leaf 48934106112023)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 5021748)) (.fork (leaf 35738356211759) (leaf 807196750615330164414538596358))) (.fork (.fork (leaf 4334095) (leaf 55810695)) (.fork (leaf 673482905652376172523805573128) (leaf 54499815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 139105067180253)) (.fork (leaf 58022805) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 94018647187587) (leaf 56498907)) (.fork (leaf 62129453998121) (leaf 4571575)))) (.fork (.fork (.fork (leaf 4276485) (leaf 1109271653573446052925511303232)) (.fork (leaf 4243835) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 453979579121) (leaf 120406925860891)) (.fork (leaf 4276521) (leaf 633))))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 767577834835439091427274276886)) (.fork (leaf 4538777) (leaf 70927023743041))) (.fork (.fork (leaf 96210421899303) (leaf 470624609051)) (.fork (leaf 911196408632676376074215096368) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 58384681) (leaf 475322802985)) (.fork (leaf 69826572574767) (leaf 4538849))) (.fork (.fork (leaf 127008828317795) (leaf 4243797)) (.fork (leaf 56628003282983) (leaf 109410601984131))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 47832447000599)) (leaf 4596271)) (.fork (leaf 4243795) (leaf 124808731320451))) (.fork (.fork (leaf 56630687899719) (leaf 4235779)) (.fork (leaf 56531679) (leaf 72019286745091)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 35736342700049)) (.fork (leaf 62127843385361) (leaf 55974555))) (.fork (.fork (leaf 55614063) (leaf 1129071441200555326253214793800)) (.fork (leaf 4309253) (leaf 53331750412305))))) (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 455590388467)) (.fork (leaf 127007083520135) (leaf 455858856691))) (.fork (.fork (leaf 139104664330421) (leaf 133)) (.fork (leaf 457066963705) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 127008828055651)) (.fork (leaf 4473315) (leaf 4243717))) (.fork (.fork (leaf 623) (leaf 1010224359954776731096469012504)) (.fork (leaf 1158785629363639204299945443412) (leaf 4292941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 123709890928845)) (.fork (leaf 911196409186092210184164016208) (leaf 70926084087873))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 70927023825007)) (.fork (leaf 139103053652125) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 58384713) (leaf 96218744414255)) (.fork (leaf 101716972740661) (leaf 451026428647))) (.fork (.fork (leaf 4489697) (leaf 51272843340)) (.fork (leaf 439079592649) (leaf 120406926254107))))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 54680061)) (.fork (leaf 4358441) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 4506083) (leaf 466194883345)) (.fork (leaf 58384717) (leaf 117110136348821)))) (.fork (.fork (.fork (leaf 4506097) (leaf 4473223)) (.fork (leaf 66527500755017) (leaf 43431850270727))) (.fork (.fork (leaf 4473239) (leaf 29140078338053)) (.fork (leaf 985462536780692576485103419406) (leaf 127005338427527))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 250)) (.fork (leaf 117111747322053) (leaf 432904823479))) (.fork (.fork (leaf 57285435) (leaf 136903761928345)) (.fork (leaf 940910596906454227163330347068) (leaf 53221707)))) (.fork (.fork (.fork (leaf 472101184289) (leaf 812149115899509319876720771140)) (.fork (leaf 655) (leaf 78624276406403))) (.fork (.fork (leaf 123709622493337) (leaf 4505999)) (.fork (leaf 1143928535060736335292688089166) (leaf 643))))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 89620063739907)) (.fork (leaf 136904298930329) (leaf 4407683))) (.fork (.fork (leaf 122) (leaf 871577492225609515379708264480)) (.fork (leaf 68725718556749) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 125907840344261)) (.fork (leaf 70926889525345) (leaf 57990033))) (.fork (.fork (leaf 106115691372719) (leaf 476665144109)) (.fork (leaf 123709622509769) (leaf 87421711769627))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 54122937)) (.fork (leaf 45636067449) (leaf 62127843434569))) (.fork (.fork (leaf 48934106603593) (leaf 1228113899115955196763739390064)) (.fork (leaf 5014110) (leaf 96211495673871)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 827006209390692394298373619726)) (.fork (leaf 64327403610181) (leaf 124807791796355))) (.fork (.fork (leaf 4243837) (leaf 822053845287203942044074016780)) (.fork (leaf 4440557) (leaf 130304812884013))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1119161876109595754168954421316)) (.fork (leaf 68727597867061) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 58384765)) (.fork (leaf 134702322458677) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 4227393) (leaf 1010224360840251973481186525208)) (.fork (leaf 68727329169461) (leaf 107212249784323))) (.fork (.fork (leaf 575) (leaf 1134023806189564056888371396682)) (.fork (leaf 136905372803301) (leaf 4587999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 8 3 (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 841863304062557166928214392852)) (leaf 42336097181701)) (.fork (leaf 4276565) (leaf 452637237995))) (.fork (.fork (leaf 110511187370119) (leaf 43085619283)) (.fork (leaf 4424161) (leaf 43435608825863)))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 1064700371882249584611865968782)) (.fork (leaf 70927023611969) (leaf 441898509007))) (.fork (.fork (leaf 53565813) (leaf 463107498759)) (.fork (leaf 56171187) (leaf 4555261))))) (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1138976170883411369896696709196)) (.fork (leaf 69827109511271) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 48453926946) (leaf 478410187567)) (.fork (leaf 29140078370853) (leaf 4407755)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 58384727)) (.fork (leaf 138003407855771) (leaf 45099130993))) (.fork (.fork (leaf 4210971) (leaf 4456911)) (.fork (leaf 4210999) (leaf 89619258433539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 56138415)) (.fork (leaf 131403384741935) (leaf 679))) (.fork (.fork (leaf 62127843418129) (leaf 42414448713)) (.fork (leaf 68726792233005) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4522391)) (.fork (leaf 4424129) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 58384665) (leaf 767577834835439091427274178582)) (.fork (leaf 53332555767885) (leaf 54843921))))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4407803)) (.fork (leaf 56630687948871) (leaf 4391297))) (.fork (.fork (leaf 4325685) (leaf 4424081)) (.fork (leaf 124808194449539) (leaf 4505991)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 26941189365777)) (.fork (leaf 35737953558581) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 55528894341157) (leaf 472235418401)) (.fork (leaf 58383297) (leaf 85218258296859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 61029942616163)) (.fork (leaf 1079557465668652625655670014100) (leaf 131404458745903))) (.fork (.fork (leaf 4325659) (leaf 47245819920)) (.fork (leaf 24740152582149) (leaf 136903762043093)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 54335955)) (.fork (leaf 4211023) (leaf 466060649233))) (.fork (.fork (leaf 120407060602907) (leaf 4243757)) (.fork (leaf 4587989) (leaf 57629541))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 125909315919971)) (.fork (leaf 120406926319643) (leaf 4309289))) (.fork (.fork (leaf 4571585) (leaf 442032743119)) (.fork (leaf 464718308107) (leaf 4342101)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 14844413698051)) (.fork (leaf 665) (leaf 53286355050))) (.fork (.fork (leaf 58203051) (leaf 54628696190)) (.fork (leaf 461765157637) (leaf 1188490447982663666200514658400))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4440493)) (.fork (leaf 124805644050563) (leaf 96210421899279))) (.fork (.fork (leaf 43756789853) (leaf 4571545)) (.fork (leaf 58186665) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 132507191861423)) (.fork (leaf 140204713140347) (leaf 52642485))) (.fork (.fork (leaf 4473317) (leaf 950815326183454880137596502112)) (.fork (leaf 4588001) (leaf 118207768879239))))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 41877512257)) (.fork (leaf 76425118900227) (leaf 48934106603545))) (.fork (.fork (leaf 44535523156041) (leaf 4391245)) (.fork (leaf 52822711) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 124805778268291)) (.fork (leaf 80823433846787) (leaf 46574649350))) (.fork (.fork (leaf 464852542219) (leaf 226)) (.fork (leaf 53942691) (leaf 138003542139035))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4456849)) (leaf 56892171)) (.fork (leaf 58384725) (leaf 128108474425541))) (.fork (.fork (leaf 42145980485) (leaf 4211015)) (.fork (leaf 80814775779332) (leaf 4358445)))) (.fork (.fork (.fork (leaf 55794309) (leaf 57269049)) (.fork (leaf 58399683) (leaf 43891023967))) (.fork (.fork (leaf 31339772813353) (leaf 817101480593356630685620125706)) (.fork (leaf 4588031) (leaf 58039191))))) (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1084509830362490931463398277174)) (.fork (leaf 1005271995260933923337441165334) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 4440523) (leaf 54483429)) (.fork (leaf 4505993) (leaf 577)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 55024167)) (.fork (leaf 101716973494325) (leaf 70926621089889))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 5014111)) (.fork (leaf 454248047345) (leaf 4276569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 25 8 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 53332287332425)) (.fork (leaf 57105189) (leaf 62129722662957))) (.fork (.fork (leaf 54352341) (leaf 66528037642343)) (.fork (leaf 822053845287203943693542785036) (leaf 2163392811492445440261135065858036871672676356)))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 4325657)) (.fork (leaf 59928820162629) (leaf 58384753))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 55417431)) (.fork (leaf 1138976170883411369896697167948) (leaf 47380054034))))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4301323)) (.fork (leaf 1158785629363652716749034520660) (leaf 4440541))) (.fork (.fork (leaf 134702591025205) (leaf 4243813)) (.fork (leaf 4440531) (leaf 5021876)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 467805692693)) (.fork (leaf 455456154355) (leaf 970595771292620742025836265480))) (.fork (.fork (leaf 4522423) (leaf 66528440148023)) (.fork (leaf 62128917192777) (leaf 1262776220732490710621275799678))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 95115071070253)) (.fork (leaf 99516339658901) (leaf 4538781))) (.fork (.fork (leaf 62125695672337) (leaf 56711925)) (.fork (leaf 4309317) (leaf 822053844696854088489839919116)))) (.fork (.fork (.fork (leaf 56728311) (leaf 673482905652448238364382052360)) (.fork (leaf 53959077) (leaf 70926084202577))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 136905775554793)) (.fork (leaf 58006419) (leaf 53762445))))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 139104127393965)) (.fork (leaf 4456905) (leaf 4292929))) (.fork (.fork (leaf 95111044505613) (leaf 35738221977645)) (.fork (leaf 4497955) (leaf 58384737)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 117110136316053)) (.fork (leaf 136905372803273) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 113811198697607) (leaf 4260121)) (.fork (leaf 4358509) (leaf 4260113))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(monoC true 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 473980461859)) (.fork (leaf 1143928535577249675705230868558) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 96214717030447) (leaf 80823165411331)) (.fork (leaf 4407759) (leaf 4342041)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 472369652513)) (.fork (leaf 58384761) (leaf 85222151577731))) (.fork (.fork (leaf 51407077454) (leaf 12645390409731)) (.fork (leaf 46843117578) (leaf 70927023824991))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4506085)) (.fork (leaf 4506031) (leaf 4456951))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1138976170883411369896294056012)) (.fork (leaf 139103322218701) (leaf 86322064891931)))) (.fork (.fork (.fork (leaf 54696447) (leaf 96217938927759)) (.fork (leaf 1228113899115955198964373258352) (leaf 14844950634499))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 54893079)) (.fork (leaf 653) (leaf 473711993635))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 55056939)) (.fork (leaf 95115071037453) (leaf 123709890863261))) (.fork (.fork (leaf 53330676293657) (leaf 53746059)) (.fork (leaf 732911281978543928618877485064) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 4489677) (leaf 4243739)) (.fork (leaf 458543538941) (leaf 39058595863))) (.fork (.fork (leaf 4424177) (leaf 734096635537178628)) (.fork (leaf 45501833335) (leaf 119311441272983))))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 470758843163)) (.fork (leaf 57613155) (leaf 68725987057749))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 136904835899593)) (.fork (leaf 827006209981051255601953816590) (leaf 1109271653573455062323789299776)))) (.fork (.fork (.fork (leaf 4506029) (leaf 4325717)) (.fork (leaf 48934106505241) (leaf 62127843434573))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1242968575345848894931856703606)) (.fork (leaf 53330676293649) (leaf 62129856897071))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 871577492225609516479488393296)) (.fork (leaf 68727060930605) (leaf 54155709))) (.fork (.fork (leaf 476933612333) (leaf 713101823203226734181224775696)) (.fork (leaf 139100905971885) (leaf 53332287348821)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 43488321625)) (.fork (leaf 55073325) (leaf 4358523))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 53188935)) (.fork (leaf 955748349207967563039883952259) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4268551)) (.fork (leaf 110511187435657) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 139105066262651)) (.fork (leaf 134705812644067) (leaf 4260209)))) (.fork (.fork (.fork (leaf 4243787) (leaf 62129722466349)) (.fork (leaf 970605443289509498214958530568) (leaf 67626072694811))) (.fork (.fork (leaf 136905641205941) (leaf 99513654517813)) (.fork (leaf 96214716899343) (leaf 106115288703129))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 452368769771)) (.fork (leaf 4456839) (leaf 26941189365801))) (.fork (.fork (leaf 4456857) (leaf 4374825)) (.fork (leaf 615) (leaf 16084304263614980227)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 62128917192781)) (.fork (leaf 99517816021045) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 7194383321030331514884) (leaf 1119166712108022117865006071876)) (.fork (leaf 639) (leaf 4465183))))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 792339655980340863884071403552)) (.fork (leaf 29138736029701) (leaf 72019286777859))) (.fork (.fork (leaf 49796268086) (leaf 39192829977)) (.fork (leaf 54876693) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 53598585) (leaf 65424633258007)) (.fork (leaf 473846227747) (leaf 118209782145159))) (.fork (.fork (leaf 96214716899367) (leaf 4473271)) (.fork (leaf 140200686117039) (leaf 732911281978543932467369508872))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4473301)) (.fork (leaf 4235779) (leaf 118210990497927))) (.fork (.fork (leaf 25841275035655) (leaf 4227345)) (.fork (leaf 54494462076) (leaf 649)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 57731139264581)) (.fork (leaf 4555201) (leaf 4440477))) (.fork (.fork (leaf 42334217707533) (leaf 901291679798411096616602468428)) (.fork (leaf 58384685) (leaf 437468783299))))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 110510650499207)) (.fork (leaf 53331750035473) (leaf 16084238292916330507))) (.fork (.fork (leaf 4440533) (leaf 136904298930389)) (.fork (leaf 4522397) (leaf 4366867)))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 66528440164439)) (.fork (leaf 132507057627309) (leaf 4227369))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4473299)) (.fork (leaf 134705544077493) (leaf 62129722695761))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb7a509ca0d0bb528460ed823d05be0d4422786da941f0e5c250833e941b1f942a54925924a04ba493c92700f524f6345893c92831ba44a04a0b8a861c9a504c4f50465281e315838e940b03143654a03886205e2500c2db004927fe3f8855493fb0a4c34349fb87ee04ea4fcc73f095d27de0f485e093eb0d1404449f38f26142a4f8c39f01b527be174803493db1ef429549eb84da19924f4c3c9020d279e388847a93cb070c2d449e3863e018a4f0c42102d1277e3fc855e93bb0a8434749db8e8e12e24ecc1f30bd9275e1ff893093ab050c49849d38e8a24c24e8c4b51261273e0f78930939b17a449849cb8a8611ca4e4c5430b3d271e498832f099927164988075099923a64748930938710b449849c1804224c24dfc7ef126126f6148893093771a1449849b9827224c24dbc21b126126d6498860d126526ce4988373126526c64988167126526be49882c7126526b64988011126526ae498829f126526a649885d10999269e3b18930934b135c49849a3842e24c24d0c5430dcd267e2a182ee933b150c1d782b8933715e4499499985e624ca4cbc7c1126526561398932932724cc0138208932324cc2ab8208931f1e54499498d8a1a24ca4c5c249126526263248932930f0e84499498581ba24ca4c1c18712652606175893292ff24c42b0893292fb24c4151893292f71a444994979926610044984977926617bc498497592620d54499497392660254498497192661e74498496f92660944498496d92661f24498496b926607ac10449699266178c1044843908624ca4b3c35d1265259628c893292c7097c49949618a8605ca49bc93701bd257e321821492bb0ad41ec4929925210dc1224959927a1a2c497495b8db6145c2038957089e0d444ad892911f6252c134835b048a0aa421b81f101ca044c4ac495b847a0b7c122495989ce253a4abc8fb090e25424aac8fd0b6a02ec4a74953890e23f44a8c619129f21b4172494b924a1f94445888903b604bc2a5892a929b20e44a688cb119e252c260494d919a1e9a4a5c9470ab607143cb84490f7d25263a384b903fd251e3b68947101e204437d83b700ce0dea4a3c9230d7602d430980670df620541db4945927a1a2c49749439196130249ec50f0316250633481c50eda24fc4a08811102a24f24a0c941044216bc3348271038a1e9c03388a3076d250605a837b0d76248c40786fb113622741db87a709ca09c42d7493f9026205c49ec7d912461bec49dc6130d7524e611e82df06a124de1a48297019217243ee8463013a1d5405886b4926b0c941db49318ece24c2499c4dd1263171c199492f91961302496c33f110e176a495c33f122a176a494c787124f1cb4492c7e5050d248e2a1845c924304d4209491f8e62104a48ec43d0825246e0d784129233104c1068152922f104c3568152922b104c15d81529227115c266491183321332487c5890999243617f84cc9217011426649098fa21332483c6070bf524161b785fa920715a42fd49018bf6130c1b248ff8bf607f41b248fd8bf6026c1b248fb8bf61ea41b248f9882605b405248f788260b2c05248f58826005405248f388261fec05248f18bf6180c15c48ef8bf60dac15c48ed8bf602ac15c48eb8bf61acc15c48e98efa1332473c2e109992396266802b0411238e26687b30411238626681ad0411237e15c80790bf5237615c87850bf5236e15c84fb0bf5236615c823b0bf5235e00b80a491ab02943d186a891a7029412d86a891a302940cd86a8919f029418086a8919b029402386a8919702943e986a89193029430482b8918f02941b882b8918b029405782b89187029435b82b89183156426648bf852a133245ec689099922ee15c83f9014922e615c813d014922de15c8741014922d615c84b1014922ce3fe82b891630a9415c48af8d260ae2456c2b901da0002455c2b90de60002454c2b908a60002453c2b9032a0002452c2b90b020002451c2b905f60002450c2b9007e000244fc2b90f96000244ec2b90a6e000244dc2b904f6000244cc7b702a5225e2918152912b08440a9489386d2054a448c1531012104a447c1530ade104a446c2b102a5222e0a98201082522260a987ad0825221e0a9865d082522161958208910701bc104488189de082243fc22f041121f6313820890f713541b2487986da0d9243bc41b06c921d60a4836490e712fc1b2487186ca1be42fd486f86ca116c2fd486d86ca0cc42fd486b82a6039c354486982a61bbc354486782a61144354486582a606443544863822e0822430c7190411217e246820890bb0724104485b8b72082242cc3290411215e3b9820890ab13ac1044853845a0822428c61f0411213e10480590999213626882089097082410784cc9093082420b84cc908f08240ab84cc908b082404f84cc90870d2c10448418d5216f4052483f8d521ddc052483d89da1aa241dc6a90c4a029241cc6a90186029241bc6a90fd6029241ac6a9076a0002419c6a901e20002418c6a90dee0002417c6a908b20002416c70f041120ae0df820890530c6c10448278002018435448258002136c35448238002086435448218912000240fc5b70001207600086d50571206e000843905712066000865f0571205e00087030571205600084690571204e00083110571204600080550571203e00087590571) (ReplayFast.packedGroup 6 0x13641574a1191162224508495593be073a59ac86f12d225dc59a4a819322031c42981a0962b2c54540827496470bf41be4951915a08544a880d91112222c2ee8b2312a625542ed8a0d15252c8e591855092b302c44ac4b3b917e24340a7827514e20592581c7b916052ce62e189af0ef52cde3df8480966b1a7c4ba815d12c20fb41144b338f12166c4264b3188ce0ef2597c3bd08ce195a596c9e308f9255649c8952925709144568215113e253449585a7072e110c3fb80870f361a0c4aa86c90e9a1714531c6550fa925364a686b514c60322595c5c50d912ca642181a6924f249c1224a51810e1714528495592aa15f436d4b2793e223b4477823692572224445892a964b24343254957890e0e041548097033a0484118801f095a1b8432185dd042a15444ab8b238716101c24a851706052c8605a837b0d761bec40789229423284458fc9391425254645688fd129e085415480d90bba15441c584950606145c1ad840704d223dc4a84b1d8b620c1258dc44303792c6643789690fbe03e43c486c30ace25844bc869e92970e5c43288691112222c4a5892b09fa081c041899702a9299e533849a916727b43e688b308a9250e3cb855b128521e64218878962f210c0c0898d034d2c564d484d300bd2a8e1228aa312ad2c4e43f82d3016d2c4647489e70d3928564a58a1504892c3e0c18478961b25140a54b0b91d2279c3a74b0980a225dc339492d9232245c492c1db124a28344964a638162298a583ca570d692c161d482c4960717341be4b01801207d40718aff940a24340fc87c495fb281448681f90f89296e52d833695f72bc4510894894670afc519894895f3276c42a844502452bde386860495eb076c27e4af391d212f2578c8eb11da065a577c1270f012bb64f388e90d3929e615a86a492bf09a453f819d024208c400f84ad0dc2257c2ee895b14f124e648a833f12720912524ca490d492b164f388e9158a0f82575c9e711d20f7c0fc84090f8a2ba65238008927b0e4449e84c095cf25744024ae588ce082a47bc6db089e23dc1a84ae38bba036247bc91911ed2b864d286f109e523de47b88870bb609145068adf85be076c11e4add9332202a56dc3970676128433c892c955f21b45574ad9847e001c4464ad78d82101a422c84509152b5655a8351089e1b6a4a7c8fd14ba253a569c9f510152b463fb8092959f100c0ad4acd878e1812565c957080d2b2650385ce958f125431481b6950b2a1436d4ac5946e12f2561c6b50c16103a560c083067e249427e4abf939e153c5254abd892a0e2c2a881e500ba021c3f685a30d061b243918a6f020210fc1098357011e2aca55dc953080d2ae61cb85db156f19e419d4ab587d6076c11e82df04892a961c08aa5090d2ace1d388e501c1295e20f8a5692b305444ac4a7d94fa0062494c929096d29fe53f81fa94bb2974273492b87d624aa54fca9f0da52ac63cd87f704892abe47d82e50db6091405d87f70b6a1e6c2be4aad842a2aae22185a695530ad421f489993fe154c44c8176954f0cdc168830a954b091436d8aa385be2a12550c68306852a0654085a4953f176c33c85d2919327cc4644a9d86ea12640c24a9b856a145254cc39712570cec25086791255292e4d48a4a952f27bc2c34a8b8ebe2a2a54ac2b50ee928465088244952728441224a918bd61902547c2350ab523de47b8244951b0f6c1c54a8b9352275c3408a4a94e715445394a8983ea1e82543c57d0b692a161a8844e947328e43aa4a83938e1b5a540c639089924ce4f1893292631e943ea4933864216ac49980e9126129fe4008a7d844e29760898a5d125207c2537c0870d0629bc3644a7b8aa21772534ca69093529e62a8830314ef12541c54a7594921452539c1e500b9249e16f8927010529c63a4864c94df1254391838b0202154453581e504260172536c4030a7529ae3da89b50a4129a602786b501ee182c207835e94cf0d7c07b804e91ef245c19f89398db6249449c844e9193232447888f702b1299605d874c94c71d54530c5c9013a118c3ee4a5f8c32101a52ec0e50db5296e16882aa9497017c3e68a4b0b492966502837c94af131c4acc7ab034a151c19a895894ab1f6437d492f927a0e442e487dd08c602743aa80b10b4e060c22184790c16103c1af80f7009e126c11a855b0f2e11244978713127e1e9c3df81c5146a0852529c10100ba1c8c1a18a518d921a0a527c969130a21e63ef887908c929361fe898508c9292e31c825694930ad43764a478752038a522c8bf029d290e0e98a418d6a057c30586a29173223c18948498d7a212411148b5935223f447d82ab0aca09543cf86530876267445a88b911cd25164a283910b921f74231809d0eaa02c435a4a3f94361e9a51ec5c90d6a1f7405884630eaa027251dc89b076d28e605886b4946f0afc07a86fc926b281425d87c4927f206449a893e925f14b422487970ab624ba51ac8a1114e251a519c74902c928a645f88ef11d61d4c51486ea946318e43cc4a2f82de1afc3cf859107c128b6168833694571d2415f4a298f3218e44034a2788061072512c63902fd288e2c886fd0f3e1d2435f82bf02de26bc25e4a218a2a0ad40074a1f858a0ea40044a1d8f2e112250dc7bf0389256621989589433227c452894692a3121c4a84a17867e09144928a15847a)) (q (ReplayFast.packedGroup 6 0xe0450d4931926209a24afc95f04ba09a2546c10114fe2a32552c2150b462a9416c8ae2925b085402e892d0e76036258dc2150c0a2c6c52b4a7b842a29ec06c4c7b898203242ad4c798052130263bc33f0106128431a4a9f953e0cfa55bc0830bb62adc31a4af595ea020a63ac58b0789248e2d1805d154a248a639c5a300ba22943f6834298e3168c3f68086960f2c1c14785a29543017455088a492531b6c3208929089d2a1e54386da98df1b6c01d806a98db00bc1c08562955700bc360869a959b2aac566484d8b6211b442649618b620e0c4b04c6b8b620c5a634c5b10cb525ee23382c912f5319e23380bd12c1319623381a898c7119c3e34c6188ce078262fc4670369246e07a86611235317607a880c92070ea40b1890291cf0ea406788e690370ea43b5881a933b0ea42f8899c98b70ea434a4c59875209da62bc3a90b2531561d4834698a70ea41a64c51856a0b0c4814c4f856a138c40d4c4d856a0732625c2b50bfd312615a81e2988f0ad40464c45813208a44b04c438132147a446c77f0d5e2232620c77f0e0e213261fc77f0a3930f63bf8262936f10640e089b6987710640a2899c9873106439e4b6385a2006c5b14c3785a211ac48d4c3585a2184440d4c3385a20fa2618c2d1015130be168874a985b0b441a04b9b8a0611d45cd483d8a06072c41e4c2b8a060a6a614c5030a0d309e2818314984b140c1e54c2388de0af44464c2188de004c4bd4c1f88de123c41e48b988de06cc45c4c1d88de1b0c4b04c1b88de17f260cc46f0405305e2378530982b11bc0774c1388de1d82608c5f506920e8a4a0c5f50f2e2502590c7a70a360bc40864b378f4e146c59b8b20981f18e4382891a981b18e40068902981718e43b289b6981318e421d88e6980f18e43334c058c720d9a601c639028d300631c852497ff15cc45c4bfd82d625ea5fdc1b110992fe61df884c97ef046c41e4bf587aa20f25f9c05312c12fc61c38b6297df099448d4bed8782246a5f5c31d136d2fa610f881a97cf05c43a64be58d06021a5f1c0c9052d2f861a480de92770f3449d4bdf8e2624ee192893a9633276c28a8357001e103257dc9ed15f52cd659a8b189453276c5144b13940a2c4a4fac9ff0fb52b864ef8ae095bb27d456e4bdd93ee18da5edc9f500052f6650287c497af28142994bd5940a0bda5e9c9ff050127c64f8823697a327c41c94bcf93e21b325e6c9df0f192f2e4ed87529793276c2624bc793b61a825e2c84f0de92f0e50084f0978327e408a4bbf93b619ba4f1c9e3088d2ef64ef863c941328241f24bbb93ea0f0a5dcc9c502dd2ede4fa8662976b27d407f4bb393ea099a5d8c9ff0a892ebe4ff8670975b277c1964bab93fe0f825d4c9ff0fb52e9e4fb80c0974b27b40cb4ba393da01025d0c9df09e52e7e4f684549037206c1bc4b9d94121f825cdc8710b412e6650484c8972f28240504b9593be034a5c9c9ff02ed2e464ff842e971f27d40aa4b8d93da01c25c5c9ed0ef12e264bf868c970f27c41a74b85940a02da5c1ca0508492e064ff855296ff27fc0114b7d93b607425bdc9ed09252de64f685c096ef281430a4b7590de1a7a5b9c9db0e492dc64ed83dc96df276c24b4b6d93b6048a5b5c9f109652da64d4805e96cf27b42c14b6593b6053a5b1c8910fcd2d364c88b4c924b23a44924a8193ce2a025b0c85b10f1252e4fa894a95e327b45784af393ce2bca527c85b149d29ae4fa8a6a9673277c59c496192d2258245cc99311712c265048b0892f327d43558979082921265028848962f21441fe8b16955f2abc1834b5f93ea219443482ad12ce10525aec8e9137e24925adca0504e92d6650087de96af27c43c8870b02f612ca5aac84313161f7a5a9c1010e461b225a8c3a909392d3e16b899e969b279c02681d508bd2cf64d28b3c928724fc22488ad128608d40a54b4b93c6191a5a4c9e307392d1e40288e91249254e48686ea929f253c154851706b6101c13488f712a52d16402881d856a177a491c2d903c928ee3078ab294ab0f14364858b0b89205646688cf12922bec2b5899d05a2194a58ac681140a244443789d316292c86272822106f62c8440a881114a92c8651d8b2095df17dc32c830d15dd24b600f8aa58462048453fc19d14fe025c1548aa5047a24b41c08923090d295e52b86b494370aa41ad495f8a7a01cc21583f5160f1424452c8a506322c1a4abc10515572aac4ab8a1112bd248e5088268955723dc4ab48a58066169c17388a4928b25142d38443115608524a2c9451152052a452cb0d0429229e4538aab1149229e4538214914b2514452814a927724ec4914b439686286c40e881116812d0e40c8aaf0f4d2d063ec8946961b22b45864aaf955e2d04052871f05712d065a086a90cfe02925a0c0010e720ae2557caaf1682000425482b896831aa414680a4955f029408e82b8941b129c0ee865b125f2144421874313061192551ca09040924fe51a81c51156229c29687bf0e2624fc3d3492593ce12f259fc8d1167e09a436d8925047a2a8c20387a50faa17143648683010e24ba592c8ef11d62c92497c8cb115a22ac45386b5029624bc2604b3f919622b4444833f11161ad42ed8b3f141a1d342508397155d2cfe46788cd0caa1f542e2814b0d9213043418087125d2cf64fa88f111d603ac4e886629527) (ReplayFast.packedGroup 6 0x34de5428ab50f621664508885f127e28744568a8f14ce2b0c23c818317ca2cac498893b19321ccc5b7493b95962a14214828b163e2b7a528c8d1156a2a145618acb08f224c45288182946b23bc475890d0c9522ae4558a3511422c865908813102e206449d4d3580162fca699cc7f1586299a698c8fb1a012686456893f18222a4c57788cb18f12bc65448c55114226845784d2f92b60c0c5868b531991286e2438d2d11f6286a696cb0d14c62cac6644bbb91e223ac4ea8bba9a5732e44038bc699e323ec6784d2990da297a693cbcd18c2195a5d3c8f111da2e9a417ca11090d20d641a882f17b534961ef8c8e933b233c466899c998730446614acd959a2b0a524cb9714922d6a584c2b70d4e3414293887f161224e41258a129a4712ec5ec4d218cfa05d458f4d1f95422cac46889309a33108c1098ba514d618fc4644a53919624f2452c8a50016102c5294ccb955a332c6678d191472298268cc8cb127925ee6308b9512f60acc68c4d1d930a325268dcab1150d346616a8ca09a2f2c7468acc950baa2efa689cb1d177d27ce4cc89f29a232d4c5504d0f930e2e52665cccb14722982495cbbf0baa22de4c28c94969f04fc64a4bf1918232e2665cccb143932b653b8be518e2315c5f98b5298af29dc5f28c7100162d4a686c813102e1f645ef495f91a2257a682c7cf0a4e2dda5f9c82d12ce2fca4a7c517129e284455d4cbb97ca2cac1818c7514ee2d4c5638c7114e61d440bd81b916f123ce5b188e386162eba46bc8d71196247447188f311be236444f88fd138224942b28805159e301c6078c0b1892257440e89d107be342465d88f31196333c50e88ad0c1e34146868a85156a243449489c1123a23cc4928565181e237c46b88e311b2302c4bf884f13f6341c49c4d059a0a2cac5f28aad1472298463d4cbb997623e40fc8c5704a62eb465681890da22fc262bc9c1123a235c46589c511a2237c46c88db11ba227c47e860f18ae270448e88e511a2227c47e860f124a00242b28b05148e31545e28c0f03f22d3a62bc925001215945678a4718ae31645e28c0f181607e41ef848b116e1b945eb859717e1343647989c1123a24942b28c0f100a20741ef8abb1a12254423c8d0d199a29844958a409a1b232c456893116562f945568ccf143a28e45308c7a9a1701dc5e5492b925603f44974d0991be236c0668b489a0f0b4c5ff4adb87d62b6a682ccf519f2340c5088930969f25245a78bd69a0723f4680c86d15c527ce5ed8add06c227ca67fcced01fa24ba67ecbe319f728e45304ccf913e2d0c6678813102e2f7a67cc8fd090e286e4368a1a99ef23f46784cf5913e298c4af8b2b129a33265f28a6899e32a1c6784c2d801e25742b58c2d1346232c4aa8cc919bd33ce47e8cef19e321b45324cef950e33b66638ab099d731c43e78b0299d3335c41c8ce1199e339e60888cb18f133964eb805b08462ed2671c86b10ca282c6384ce19282232c5474ccd907233344658ccf127929a60c18aad08f229a44a14cdf93462e8266cccd9142d337666b8c7912823044547893f19b7299c53d8cd29583222c4448af51582336648a8a12999f22a466748a3959a2b0c5338a1d199a298451c8af712a222764658a8e966f2cdc44e851b0a5a043244ec89d1146251a66bca930c5e2bbc5338cd592a2334e23c8ac299a331e46084ccf947e2862666ca1d1997232c63d4cc98f1e32b2505c11110961c5a557c83b10722abc2c7819f1415331e445888907d62a62662ccc511962a3a662c839143a330e46788cd147e2d02660c62f18f22f8441c8b371642287450c8a8e945f20fc4e28a2e949721bc4f68a4a9447279c4748a2294171f640258a0a958b27fc5624abf93da21bc55f4a8b90de2424545493b80960edc37d851b006e24ea5bac99113ce0b7422f4b03940a22045814aeb940a2baa49ac90b12692a0e44780f50f162a0a5e2c3a904b22f125c4c2b50fea2e225dcc83f083208945dc496d92da140c01e853492d725ac237856716e932fe447863907322a0a65ec6390aba2e2265dc63907662f1265cc83f0c721afc5dc4cb7911e01f45414cb5911e14045414cb3907e185c5dc4cb1907e02e45dc4caf907e0dfc5dc4a4d9086216452648c5918a27741234cad918a277406b4cab940e04b2654c843061d329e4218594994b210c3ef48f593fa23d40454ca393d61b72650c9e901592a5e4358a96993f277441886b0993b27744188600993726444f3804c993326444f38308992f210c3ef4c9590861192649c99113ce0682648c99113ce117a647c9e711d21022646c9e711d21d3a45bc9d9116e0f8a522c9db148923e64fd88f3021127be47789ef11f217ca645c8ef13de23e40fb49f393e620d43d74bdf80960edc37d852d17bd27264f488eb1391272e4f488eb13953226427877f07ae16fa643c84f08de12442df4c85909e1c742df4b6990de0ea423b8b68990721bc15a81bb16d1320643786390b4a2da24abc6b502be255c26c856c92b31ad44ac815e95271ad44ab8a92951f052c54784c0927b24f40a54aef95de052a63fc14b046a0a5a63ec14b07220fea568c24515a2190256fcadf0489295e122829d049d286e172802f0c321a6a52ec2e504d2297450d4ae385ca00bc52e856294bf297c1724a6594ca0b9253ec269005e29f41ad4a7f84d2))) (q (q (ReplayFast.packedGroup 6 0x20fc6b64afd967a249a40acc7f16a6299c5f28b0f961e2b0a6c2c92f148135461268129159623dc25d8935164e1b945f74d6d9ada34c46a88d6d1a62361440a8acb1b0a2b0c23c818317ca35b445e8d3111ee256c1818a77150a2ad410380a315fa36246c18cbb13f2224c56688f513f608740598b3f142e2d4c0fc83df12ca2b746468751001229cc5828a47129214e45eb4cbb9ada22f46988acb15fa360c6c48d85158611e40c18be516562a1455a80a3035623dc4ad830319762b2c6988ac308f2060c5f28b2b117a23dc4ad8303150a2ad43d881ab15be214c4c38989169a32445ba8927142627944ab81f9137a0334479818918ea35cc0598b5312ca19ec6874cbb959a35ec10e80b3167e2d4c0fc83df12ca32340048acf148e0eec5eb8baf1402062465d8c7505ae19ec6ac4815953a2b2c4948881158611e40c18be5119623dc4ad830314ee2a1455a86a715be33ac42b8a73102a353c5668bc505f20eb45a9892719a224e450984a51a092f165658929117a271447b895b06062a1447d8d7b043a351459f8a170a9a0f7c4938c8d138200244028acf160a2f1453c83bb179626cc5d74d51917a232c56588f712b60c0c53b88ef11d635444948847158635fc23c8d4f03062b345058c70908f232c49f8a1d115a299c547482790a6261445bc8b700fe3242505c60f147620d66c081ec9aa3232c56588f712b60c0c53b893f143a22b457e8c71030611e45618a67151d311e47688eb188e270416b8d51168d2dee4408acb150a2ad435388571a0933464cb888106a615345ff49b38512248447389b31545353e5658a85156a1ec456f8d4b127e353c668489393f22f9456588f712b60c0c53b8a85156a081c3d88adf10a635844c38989169a249c509857f075a24e45a98a73112a25943a88adc9ae728bc5d589b5034629e45514d899ada36144658d4b127e36245658ac308f2060c5f288f712b60c0c45e8d311b062b1c5958a77150a2ad40518d7314e605ec44989f904a609e40c9892718ea2d4c0dc875116f5224e5658ac308f2060c5f288f712b60c0c45e8d311b062b1c53b8d7314e605ec4d18a85156a081c1b180a3145e27ec10e80b31a8a2cfc50b8b53112607e44428751106a282c1938827108e20b40cf87910e16362c5658ac308f2060c5f28b2b150a2ad410385f90f622b7c47b895b1312249c5c3897513022b4c4ab81330a82033463a818911e52e1e6488b7513ca04dc4ab8b87019a27f44794d8b959a2d740048acf148e0eec5eb8baf1402062465d4d8998f2304247ac8bd1196360451187f3049a2f4c1c488f503f20f7c5eb8c8d140200242b28b05197225244d385391975361e1158bca95e32b2c5428ab501fa00b45aa4d85919622b449f8a1d14ce2a3a40ac8bd159623dc4ad830314ee22b44508ceb14e61944137881499d72b2c494885711ee256c1818a77150a2ad43538cea9afb1a9c07e8a5903be329a6bdca231755311e45089c1124a2d1c0048c47160a267c4a44d738ca209bc57d4b7b85c62dea6c1cd6300ee04a45138bca9adb34c46b68d831a6235cc6b68d7b1056277c5658ac308f2060c5f288f712b60c0c53b8a85156a06ac2cc88551afa29cc6c280cb158e2bc44fc83ad05f2249c5a9898f12ca2e526c2c85515962a1455a859916f9360e56588f712b60c0c53b8ac308f2060c63888ef11d623043078d83156607b45678bb9135e2b2c5428ab50f622b7c57e89291a9e24945664d839a9635fc465893f18f2304253aca75173d36065678bb9135e24926bfcacb11ee256c1818a77158611e40c18c710c1e230447788eb134632bc6298a3a9a7b32443998bbe95e32bc42308d3c9afb20ac0ec8b7c9af7352c46588ab18f22f826bccaf108c22eaa6a7c8611a9d35d6252854d163d35de5658a85156a1a9c5c288771705351655a89fb043a02cc50b8b53110a35126b9cacb1ada2a1455a85991ae620ac6bb892910c604ac5be4d779196352c49f8d7715962a1455a8599105621546ba8bbe9aef31e46084d7590aa2b2c561847903062f945428ab50f6223dc4ad830311da23bc4ec87330c76191456384bb17a204a43948acf14e22d745ec8acd109e2644648897317f135ce6a588cb115631e45f04d719182183c51a8d6f98a632ba6b6c93f143a22b453388cb151d35ae646821d1ad30f7c59f4afd8c1e23044868a3503da17945dc8a71136a2bf45418b3e9a7b2ebc5d586e5043a2cfa48bcac308f2060c5f28b2b1262245c48c8d3c9acf0fc41698b1e9a9f261c6a74d3d87e20b4c69e4d3f9a7e355a6b2cc7f1821332628b8303161a2b1c6644d6391da23bc03b8b709ac3214c4c38c9a92a722fc47788eb12a5357e6a987289a4724346914d55914624fa6a6cd4d1aaa2b0a6aecd4b17c2232c63c4d5b85f22d4a5a2cb4513c535665ca898f124d26264c48b4d1936284c00e89389aaf24c45618d55965611e45f281829aa729c45ec4d5195362e7a6a3c8ef11d6351a6a7cd211935353650888f71261352e4568a9315dd2dc625d8bd096df2dbc4238b709a9334b46788ab519da2a145618acb08f2060c5f28b2b1262245c48c8ada9a8f2acc6384d4593322ffa6a1c88517fd35064c580fd10a221e269fc919122e2b7c50b888714252d564288b549a7b284c5074d3b91de23ac486864a9a7334b46788ced14a1) (ReplayFast.packedGroup 6 0x60c23c8c9b15862704533892518fe0024582894904de2bc46084a2791262edc5a38d6d159623dc4ad830314ee31c45838183193627044928009160a291c5a88a27160e29dc6b18ac7072a31cc16b8d86944f24a427c8ac700ee22f45e54a29917e2b2c47b88ed11de01dc5148bcb122615ac5138bef145a1a645e84d8796b62f5c4728d86976f2d1c4498d6d15962a145db8ab3124e23dc4ad830314ee2a1445688ef11d62ffc4608d4f125215244558be118fe299c56184790306262455a884f12262cfc50b83df132a3234683800913f6314c6a349898dd607b45678d81191a0c8c6b44bff950a2b7c58f88f712b60c0c53b88ad11da23bc6388b07030611e45618a6718fe2f8445585490f0624a456384bb17fe2f64126818f159e28b4646838517a1353e47788eb121a1bac0f685e5159e29c4646861b17b12ffe55a884f11ca242c59f8a1707be26546468bff0aca27ec3278d4e9567224c5db8b471ada2b2c4e089250012314c5238ab311ee256c1818a77115a31c4583818308f22b0c5338c7f17c222ac33a85490f0631cc4948ac705ae2622559c8ef11d62acc4fd88f712b60c0c5428ab5115a23045a683230ed21bac4948a17109e152468388ab133220545f04b0f961e299a4c4c4bb17ad2ede5a388931ada2b2c47b895b060629dc5428ab50f622b7c58688ad11de23ac5db892713122bdc566818314ce2f946388c7f17c222ac2a4878312522b1c48684bb17b2113451888c10dd52ede5a388931ada2b2c47b895b060629dc6a588cb176e060c6388b4d125215244558c7917c12d3646088ef11d6243437585e514e22f640fc8b3f139a0c8c54149b5960a2f1a5a3cb47159626d449488571ada2a1456f8d67156a23dc4ad8303169a22646b2889911262b2c4da8929168e2d3445e88571ada2a1456f8d67156a1d5c47788eb138224940048acf18a62e0442b8acb150a2b7c6b389f91a6e24e443f8d7697032e044fd818d109e35da6b2c9271612268645e893f115a27e403684e90d8a26845a98be51542060c23c8afb158609bc6b24899959623dc4ad830314ee224c638818308f22b0c5338942969b2d345668a67128534de0028acb150a2ad43538adf11ee284c5f782fd139a21245008b96969b215c6b68acb150a2ad43538adf169a031c09b8a13162624e25a3cacb136a24a442b8d6d150a2b7c6b38ab5168e34dc44c89fd11262b2c4da8929168e34dc44c8d6d150a2b7c6b38ab50eae23bc47589c1124a00242b2880518a62a545d38d4317ca060c23c8ac314ce250a5d3cb8113f62aca4fec927161235b456588f712b60c0c4fc86c513422d4c5f2818308f22b0c533894296ff257466f49a1918223c447587691b020e6c5354d43918227e46a18d6d15962a1455a875711ee256c1818b2b16a6029c39780bf13422dfc63a89a313fa32e45d383230da22cfa44ccacd14ce250a4dac893136a2b2c47b895b060629dc4a98c71030611e45618a671285354e4858a16963f1fa439a8b1e99372c3457b89851935254e4868953145217941158d52936b224c4da8acb150a23bc4758b47121a230444c8893136a2d1c460890d11de23ac4e089250012314c3754899924e22644fd8d8103da063244cc8cb1ada2b2c5428ab50eae23dc4ad830315be24fc50e88ad113227e427486c5172623c44778be516a61da455e4b93830611e45618a67151d226644c8b8114261fa449c4b4791262b2c47b895b060629dc638818308f22b0c5338942936b24fc50e88ad119634dc5668a67151d34de4658d6d159623dc6a58c7917c234dc4554bb788f22b0c53389429367242c49dc9cd197d224e5658d6d1ab224a444988f712b60c0c45e893b086a26cc6c18ac6927724ec44988bd159635b46ac8929150a2ad45db893b112622f45658d6d1ab224a44e089250012314c5808acb150a35b46ac8929112622f449d89c1124a15944da8acb1ada3564494893b138224940048a4705562a1455a875715be2d1c4fc88991726284c4fe81f907be2d8c07d8bd6968f2b2c6b68d591252224c49d89c1124a15946038009148e2c145a38aa9117a27fc47a8bcb188e08ac4d18bd9178a32e25dbc9271aea285c4858cd1176d26ce465893f143a22b45f2818308f22b0c5338a8e99a327ec4da8d81196e15944d88924976f35b45658a8515be2ad46ba89391426232c3ab88f712b60c0c6a5893f113201b4362894318f2299c6088ac313462d7423c8565030628945f28bb716a52c065928b0111e526d64fd85111972285c4da890b197d2f1648588f8967b2cf45a94d4f9972269c5a9493b919622b449f8a1d12762b345338a8e9a87269c3b488f517720e6a49dcd6d15962a1456f8ab510a624ec5a68c9b018e25dc50989390a22350a449c8cb1a96224c4558c7917c12ede6b68acb11ee256c1818a77150a2ad43ab8adf11e223ac59e89271aea24e450b8a1313aa2edc4fc86f111320ce45394c9b9ada2b2c5428ab50f62214c49d8c9a9ab32b2c5428ab50d4e2b7c24f8d6710ae22043e78b849ae728ac65948f386462cfa5a6cd6d15962a1455a87b1127632626bac511110a1fa46ba48f591e223ac4d389d1176d224e6b68acb150a2ad42cc882b10aa1cac5be4d75932a2ffa6b2ca671ac92dee5658a8515be35d45bd4cbb944e0eea6c4c19316a5262642989889adb)) (q (ReplayFast.packedGroup 6 0x2f94539865115962a144ff89a31a8a28bc5d588e508c2291c53a8b5a977724fc50e88ad14ce2a3a6accd31079e2a3c5338ac3159a11e44df8925030600242b28a73148e29d46034b7b92522dec4408d590256249c698825313862a3c5338ac308f2060c5398bbb159a24940048a89173e28046be48f998f230425ddc6a70f6234845c28241026e25cc64948e3958e28b63228b6c9aa7352c4558c7917c1301e5658a85180e354c5ad4a75956a03f450082d7192e26344934d4595962a1447b895b060608746a28b3f142e07e400e8a75124d2c9e5658a85134623dc4ad83031aa212ec5dc821d1a8a2cfc50b86e5003a2c9c4938a2d04a6238a6bacc791821245e48b8a1a961f2a3c5338a5115622a446a488810f7216643538a5907de2db2675cceb161e20d2603cc07144a268c4478d75167e32e40fc88e517a92bf657e8b5300ca2eea57ec751084e2e2a6bacd3115962a1455a888f1aea2bf447c48f191e223ac059819314d535b65658a85156a0d8c47b895b060635d46b68b3d124d20d649f8a1d115a2a3a6b6c751110a0d4c1934b0b917e049427b8bcb02ca28ac5854c9b9196326c6b68835161a22fc6a58d2d19e224fc50e88ad1ad234fc548885718f22a3c5338d3901fa22845338d390d4e03f449f87b916de00244118b551821228658f88a11822262c43c4d3f9ada24fc50e88ad142a34fc5338a8e96df215c6b68b0d117e23bc4758b0518a62d445e586eb16de01dc4278cc90c6629626b4cd6d1ad22c3241acd6d106a315424f8d2d19e224fc50e88ad1b062a4450a8d3f14ce2a3a6c1cd6d106a315421a8cc9193622f46c14c559a5a33c4558893f143a22b462a8c9b117a20d44138d6d1a9624fc4cf8a671a9a294450d8c7916e628cc6a08c10933f24fc50e88ad151d31566a48a67151d355e468883b1aad2dce6b68d2d19e22c7c0bd85cd19922a4462a8b72914322f44138a3396ba09bc5194c55904e22f45ae8009160a342a41acd2d19e22ac449f8a1d115a20d46a48a67151d30b64df88bd070a074c6168bc696e72dcc00488bd160a252462a88a1133d245e48b88810d4e215c3e78b8491e7214459ac505166920d641a8c9b1ada34b4678893f143a22b44798a5115222a3c44086a71ada215c4d0800916a22dbc0168a58934303f44d048f3927e28744568a67151d34ee47788eb0646244c3254b019316217419e8c9690472d744134b4793722d1a41ac827193620d44118b011a7632344d783df11e5208e6b688bd1b063324456893f143a2a3c41388d101fa208c0048b0512922d5c0c18479158523ce4798b24906b24fc50e88ad14ce2a3a4d0c85714ce209c492897d1372255c3a1802d16512dbe47688ef14061614664807717a1208e5338c8d03a624bc4ab4b578bf20d8c6b68517060629dc4568b57163e09bc6a08cdc96e7209c45e8c8d124a0f7c1c289b1167e2f2c485821d160a32d24a1c98d0bb2325a64dc8cb1936250c6b68d5d11561cac2a48d2d19e224fc50e88ad16e62a4450a8d3f14ce2a3a4a1c8cb1aba22ac6968cf11562250c49f8a1d115a1664547885516fa35b45338839104620a40cf844516dd250e6a4894296e735b458688c11ad1250e533894292a70fc41698ad89a77243441388c1124a2bac0048b3f18a60c8c69d4a0b87e20bf45c2483991a220e264dc8cb1ada326c50d8d4d14ce250a64dcc9b1416254c6b68d5d11562dcc6968cf1025626845488a5114cd268649f8a1d115a2a3a4a9c9531937326c5b9c8cb16e635b449f8a1d115a26846968cf1156224fc50e88ad106a35245338a8e9343286c6a68a67151d2dce6968cf1156224fc50e88ad16e635245338a8e96131b8c0cf4a0b904e230447788eb1415254e6b6893f143a22b45478a671a9a254c50d4d699a9e209a41ac5991a5a33c44a98d6d1aba22ac460860f1286299c5288a9110c620d44158b7c906b209c6b688351add254e4138a359182183c6c081ed1469326e6ae88ab1a5a33c45588c9b12a616646b68b0d1aba22ac0658cc91ada2154586882b1ad227645df49539a92254a64dcd6d161a34b4678893f143a22b40958a91142a34fc5338a8e9453263457a4953927e28744568a67151d2dce1b185991ada2c346968cf11aba22ac415885516e62764322894314ce23445288cc91ad22a444408bf912622cac5f2818308f22b0a5fcc86510d6071a4b9c97312e22fe26b4c82711da23bc25d8bd102521ca45678a71191a24d46b44d5f91ca357a578c98719212d5e28b830314ee2d5c5f24a51942a34fa41cc8391aad2a661f581750cfa2a626b7cb0d11de23ac51d4b0d8a2e0c0c53b8b0d18e229a2592c8c11ade2c92413cd551a5a33c4465893f143a22b44138ced14a2299c5474b1f8a2e0c0c53b8b0d14e629a2413c0fd0f62209a5abcb2b1262219c41c883b10d6338c5ab840b033d29d647688eb04a60b5c53a8bd6944f2b7c145842919b12ede30788c1145d2d1e0e98b109603002462988bf1601224e3a88bf29adb35b45658a85156a23dc4ad830315be224c5a38bb7144e249c58f8af112a628a4494885709f22b1c5f28183193626845844af1915a2b2c47b895b060629dc4498c71030611e45618a67127e28744658a8e944f224c5db8b471ada2b2c47b895b060624fc4568a27117e254c49484f907ce28a45638be51542) (q (ReplayFast.packedGroup 6 0x26d40044cfb955a33ec6678cfd182133ee67d89409adf22c45d64d6b955a35aa50dc3fd005a329a6a6c8c111be236446e88fd11d200242b2880511ce32e4605891311ae1da45c44d3192ce34c2573c9bf03a614a45888ae712a928be460860f145d30d606a81d718692c3650e8cfb99f631f26b5ca3d127934c61568c1c92572154495873300fe2efc68e8b31009122ae4c08b7497c30a145a5492b9052261442a8c9104c231a458e892a9a97259c6a548ef848630d26a5c2ad183a03e443c4d5d992223e62ba8c929a5b2b446374d759a1a28fa59bcd0d166d339e51e8ccc960f145c1818a77160e31c459588d1126233345308aad1471335e66b8ce69937326c6ba8d2d11f2299c6ae8d2d11a2256c1818a7711f2299c6ba8c9b1a9623bc4758ac308f2060c63888c118f22f844558715090634c45668d6b03da28ea6aecd5d161a353445588c10e2a120c50d8d551ad607b46b74d2d9aea34b456588f712b60c0c53b8a8515be35d464d8d4b127e28744568c79151e2f846088a671156268c6bf8ac310aa34c423c827f079e060c5668c711182359c56588f712b60c0c53b8a67158611e40c18c711182326c6bf8d31079e353c5664d679252359c6bb8b5d10fe15945878a169a5b35744558c9b1a9634b4678893f143a22b463c8a8f1822299c69c8d4d14a235f44d18b0d1182183c6578c531add35f650d827f1afa326c1e78d55161a23046a74d7d952200b407e859910aa35f4653884b1aaf17545b64b0f864632e26bacc9b1a5a33c46ba8b0f13be23e45338ab11a921664468883f1182355c58788f914ce2b2c561847903062f9447b895b060629dc6968cf1156235242cc89df1aea326c6a58c7917c222ac38a8483105634c4566860f1ae228d4418892910c604ac5bd8b6d14e6209440f819f1af234d46ad4d579aba35345288d57107222ac38a84831056286c6aa860f146a2a44431812b16da288c6c081ed17a6299c6968cf11562352407e8b0097a72c7c6bc8bd31a760be459f8d2f0dca34d45848cc89ae3299c5428a351252183c561847903062f9447b895b060629dc6968cf1156235240d58d7113be35e44fc82f9075a2d4c4938965131e2ef26b8ca7316f7299c6968cf11562352407e8b00961f35d464d8d4b1a5a33c449f8a1d115a2c3c6ae88ab16f62c3c6ae88ab1aea352c49f8a1d115a35c463c8a8f1822299c6968cf115623524051859914a22a440958863105623446ab88391182183c4d18cb1155223c46978bf9163e1d443dc8b6d17e62de4410819e96f731e45478c1114ce35345288a1b079e35544df88c113462dec4608925001215945238cb906462bfc59f4b7b95222dec65c8323167e20ac64d827f079e3554440886314ce34b46788ab11a9216645b689d9137e2bcc0048c5914ce34b46788ab11a921a9c07e83df005a325c6538a5912e62784501884496e3002c5f94b7b8aca2d725fcc60f118228ba6b8cd4b127e31e46b88c10961f35d464d8d4b127e28744568acb150a2b7c55a86a7161e2fe45878acb1aea352c49f8a1d115a2dec4948881025631e45478c111596299c4318a8515be230430789a3197215946bb8d2116ba2b325fccd3104fe0f3c63c8a8f1822299c5668bf9134623045ae80090aca291c65c832315fe2cfa5fcc9291102218c6b38b8510ee2e0a517c9ff0ca2268c5174b7b9a9624fc63c8c111ae3268c6b84b0f9a9622ac63c8be09aeb34b46788d7511f2299c5588d411a9135ae5678d6b1b0123e649f8a1d115a2a3a6bacd4b127e35d447c8d5d115620ac6968cf1161e2c7c5bd88f9161e2c7c6ae88ab10aa20ac64d8d2d19e223b44778bf9156235346a4859916e221546968cf11562352441588ed11d619446a98d55137e2b14492800915122e7c50089bf01fa087459f8aeb10862d64653884f17a12dc650d827f079e35544df892500122d445b689d90c8a2dc46644bf9927e28744568a67151d2dee5bd8a51156235345488d49110204ac1b18bf9122e04ac6968cf115623524440885511da23ac3288d531aaa2d740048a89173e28046be4b7b927e28744568a67151d2f460be89729aa734b46788ab11a9203f45264b0f91f235744558855105634b4678893f143a22b40ec8b0f11f2357445581d910aa20ac6968cf111da23bc6a98a67156235242cc8b6d15f227644128645199212ec5e881290b962b3c5128b7b1a5a33c45588d491a9a326c1e78a1b11e2234441c8d2f1126067a5bdcb5d1aa9354e49f8a1d115a2a3a47ccd4b127e23e46a9885510562b2c47b895b060629dc5428ab515be24fc50e88ad11da23ac5bd8d5310562b2c5428ab5014623dc4ad83031936076441a8ceb14ce2b0c23c818317ca301c5658a67158611e40c18be510562a1455a859910aa076447b895b06062c9c4df8925159e35444714b279596299c561847903062f944158a85156a166442a81d9159a2db456588f712b60c0c47688ef13b2191456384bb164e357c5e84c079a620f3c56689bf124a268c0048565148e28946038d6d14022bf450b4b7b96f6215456588f712b60c0c53b8a85193624fc50e88ad1ab221544158acb11ee256c1818a85156a16645dd89bf124a2b3c6a88d45158611e40c18be5158e032c3228b6c9a8b24fc50e88ad14ce2a3a5ddcacb11ee256c1818a7717762b0c56684790306) (ReplayFast.packedGroup 6 0x24c46b88d0f0c5a0c0c53b89db17ca2cac4f38851131629bc1818a7714f611e466688bf1316279c474862d14c2276c4b1847f179615ac403816514562d1c520892f187a1cdc1d2852f01022ef44ee880311de31d462784a3059a2c444d68d7a94df29cc657852f010229bc49780f918362d7c5a98d7f117e201c5e54a6f860629dc53d8479199a22fc3168a6114822d1c0048b051795343e57b898710a6043c687830317ca29bc30e8b530c5a22fc5e58d7f100d29be4fc8853130e18b41818a7710ca21a445f896317ca2cac5318a7308fe2f2c403800f153629bc31f8a21174627a4269821314022d4c64b80fd01f233bc60d8a6513362f6a537cbe51656298c5378aab19de03f45264d0f9a1e261c316830314ee29ec23c88bf12c62cac23f8bcb0ad6201c0078a9b1a4e18b445f8bcb001e2a6c4038a250ad630c423f8ccd14c221944348b2b14c631dc520892f01fa03e46778c1b155634641e98b53144227a44bc4d2798ea349c4978803187a1cdc5de4d27944a28c46188ccd14c22cac5318a41050a349c61789871322226c432886912c625a44098d4b01fa1bfc07c8c3d18d233bc4b68c1b0e6e2ff44bc8bbd133627a44ee8a65186a24444f786ea9a97214c4c388789a4f2d4c68c8aab19de03f45264d0f94e621e431688bf060603e460d8b5f16a62f2c6bf88069aef145c1818a7714f6332c5f28b2b1a9e35dc57b8d0f161e0b3c429898712c6203c47b8d27193e352c3844d0f8a2e0c0c53b8a7b19962f945958d4f1aee2bdc42989871a7a11e44b18811160e29cc4688931199a29846b88d0f08fe18b445f88f71a4e29044ee875d050a313c63a4d0f9a1e352c39b4c778c5a0a1423f88bf0dbe313a55bc3eb1116222455b891518ed32be65783a49af730244888c0c9a272b0c533889c93572b045584d4b987a21e26bbcb071a7a145c1818a771022332c5f28d771ae2352c4b18851131626ac595830314ee29ec23c8ccd0c5a22fc23f8b65001e262c0b28a2b1536201c2b58a6112c627e449289b9148224bc61e8737179a27743ae88ef18ea303431f8d1293572e5439b8c3d10f1352e5398b0f0c5a0c0c30e8b53117e35fc4038bca9aef332c5f28b2b11a224c2587c96310a2262c5ca8737195f30f443c4d71919e23346ba89469a27134c5d24d3d907e145c1818a7714f611e44b189691022203c6658be51656353c69e8517060629dc53d847912c620446658be51656298c58388d1126233345618a6114ce21444c58d13135e26e4520892f01fa03e461e8cef0b1a1cdc44e8b37105230744f48d710e2a32bc5554d719022227459b896317ca2cac1818bcd172a200c63a8d7117ca232c5874d13860629dc53d84791586299c666898b10a229844b18be51a2635dc0928a43125e233407e8c3d19821cdc6a58b2b14c61c546778aab0c1e23044d5860f118227e46bd49ab977a200c63a83d31af5352e5398d4b0aca24926bbc30314ee29ec23c8ac314ce21445f28b110aca35dc4658d4a9aef0c0c53b8a7b08f22b0c5338d1317ca29cc4658b110012262c428830314ee29ec23c8ac314ce258c59588cd133a330438a8d7713561cdc61e88789a7b2bdc4c8898710a6234449888891586299c44e8b37090620a469e8b95179a1d7461f8b7d177e1ccc1f785d50c762bc432280f304c20ee432b8c27185231ac4b0884d1ae2327c6518875190e25ec3ff84df173530fe429853f0b1a309c61f8b75193d34f64298737094e30fc58e8d3c99670ab45af8c4500ad32be460860f197232bc6588cb307a2314c62d899d0c1e23044678a3b0aee2384488891313de314448d81d70fc610141ef848a913b227450e4b0f93f2304c4b18b2b14c623346608829183a2efc3228ac7161e230430782ed197216444fa4d4b931623346bf8cc116a620a46a54a6f93f228946028be516560c0c63a88c90cf62d4c2118a6e9aef214407e8878935723045888805103a15946668a6114c633bc555860f197226ac6bb89f907a62ef463a89dd10062f845204d13931621446668a6112c62f946898d73024a290c4978a0d119a03e461e8b95198216346b84d738606232c6be8cef131621444b188cd198220a46b98d171729344e5f28b2b14c635f4677898b10a23334530896310220c0c53b8a731a2604941c2861b14862a3c49788cf119a287407c8c3d198235d4609858d0e6e20a44a38bcd172a2efc60e880313f2191463a8ac70c7e212c5874d139196262c42888cd198220a468b8829131621444b1880f1656298c1818bcd172a27e43ae8c751a2603e461e8c13183a16345df8645158e2c3c3078aed05da28dc5d44d7190522df416a8c1c9ae723045958a630ee218745558b530c1e2bb44d38d729097183c17689f5154f2a9c5e74d7d9316214407e88789a2f1cdc2538c3d1a2d2c3e55580bf10da32826bbc8c10c1e35ea6a7cce711a224c2693c853130e349c5e6807f0e6e30f464a48b790a203e41dc88b691df1f8c4774a21917e11fc31f8bcb14422e92624c8df11b6227c0e989b9168e2014624881d16922d2c04288c49a330be468c4d67972a2f343ae8c9e939335fc4e485769a2721544978c95193e175468984709aff23044d387691971313e31f8b65189e003a693c9871a4e324267eccfd178d23de4c28851125e2cbc5ba4cfd960a26fc0048b10936b))))) (q (q (q (ReplayFast.packedGroup 6 0x30f40858479199a29844978a4118ce293457b4c6793462b9a602c96317ca145c1818a7719de331c4208b07105a21546028c670a2e0c0c58389351656298c38a8aab10aa258c4168a25183a03e45de4935931620b45168ac710aa258c4078b2b14c62df4395812b155624d460e80f90bae16746b34c6794e607642058c670f862a746714a259656298c4f4800b05822d4c53289a705f202cc4eb8bb5073603445dc891b11ca2a0a6b3c92f1acd24d65958a6317ce27a400582c116a629944d382f90166275c5da8c6f0db203445688a47126a246a602c58d187a2ef2613c97518cd2ef64c58878966b102c416888316692556416800b12ce307261ac10b186a1c844aa4a2d90aa032c5164a6f927a28e453049e7955a2c326a6c93d14c22ab451c4bfb90aa2df45df82a70baa2fec5988c949a7b2ab45864ccb9376332a579c9bf15e5335e56a87b1142634845404ccb8a522552583cb071996335c69e88d11a9934f64688d3c97432e845ec492b930624aa6a6cbe51656353c4988be51656298c4a88479199a33cc07e8a6119ee33fc52089bb149a2bdc5a389a31a992ede4d18bb6949f03f45274ba195d2323a495c74316512f6e2c68c3d11ab0ff42208ca69aff163461e88789a7b332c5f28b2b0a2e0c0c53b89311a7a331266bcccb19ae332c5f28b2b11a6234469e4cd791a22f94595893117ca2cac5318cf301fa333c66b8851131621e2660c8a911963302657cb950eba2f3241bc98b10f1345642a80f90fae345269ecccb17ca2cac28b830314ee29ec23c8d131a7a353c583893110220c0c53b8a7b08f22b0c5338d7119d23334530883717ca2cac6578811060629dc53d84791586299c6b88ce917ca2cac5318be710aa20a46bf88d5105221541818a7714f611e45618a6719d227e45ed8af712560f3c4c28ba106062b0c5338ce913f226144148855199a29844458889101e2cac53188b113ce2d4c4d28a6f19de2aac2118bbd175a26c44dd8a4105ba24bc37f80f918862cc46128c270cd6195c6498bab0b2230145128ce517662ed453288c913d223cc43e89f7183a16ec64e896f0c622cb2495c30314ee29ec42a882913f22f6c4958af691ab23546598b53023203ac63a8bdd0cea31bc4a18b8d0b3203f45b685d50882329a5eeca7714f611e45618a6719d220a46598b5301d6064c43488671656298c5558cef0996040c5ee8a87012226aa46ac82910aa0c0c53b8a7b17b62bdc41488551656298c18189851256279c53783cf16a633bc4d28aab08462eac2c88a2519ca21b45324d7f90220c0c53b8a7b08f22b0c5338d7119d22f945958a6314e635fc46a810b060629dc53d89f91aee2bdc1e7830314ee29ec23c8ccd14c22cac5318d0f1376290449780fd19de28bc5554d0f9a1e2cac53189f9021633bc5bf8aaa91ab23545618a6719d2042c414885511122194434886712d22cac5318be71aee1944378851316a6259c4a58ae504fe32144bb8971171e081c3ad84cf18362c744b0838d16da05845c8863b1882322463786c7156e295a642c8291656298c5f38c8510aa166407e8b6d0baa3252642cc6f12ce20a442a886510d2295c55b8997171e1d6c2678c3d163a2db42ea8c9495cb346c55548d595ee0f3c46a86510de2144c5558b5312ce252c68d48d594ee29ec23c8ccd14c22cac53188d51376290449780fd19de28bc55548d582162cac5318d0f19de2dfc5554d7f9656298c6bf89f90ca21bc42898b5311aa259c414885511122194434896912ee25c45c782070eb6133c5728cef163a25845558b7d177e05842a4863b190a310246ac8291656298c5f388d518de259c414885510ca21a452b8ab7132e2e3c3ad84cf187a2c745df85d5192935fe53b8a7b102235c408588291afe26fc66f8a3f04f935fe4958af6995f2cdc45f85ad0c5a32bc1818a7714f611e44088d710c5a16b445f8ccd14c22cac531885116ca003c4ae8cb113f219443788b5312ce35fc5198af7130a2cbc6254d7f90ca21a45558cef01fa081c5c7897710f132be5e38a73001e25744288cb113f232bc45f8bc7100e33345308cfd148624bc6bf80f916a6306c5af4caf95ee261465788b700722cbc52089bb0a52268c4aa48b7999a298445b88f7183629045af89bb0a522aa247cc2dd11f22dd2554cb53134a2552625ca411376312a597c8f70aea2cba625c95d0a52268c4aa4b2f90a20b744978b2f192528ce45f8a32996316b46668a6108f2298c5f38cdf167226fc4e189bb13ba1eec57b8a4118ea31bc16e892f0e8603f437f8b8d184a179c4994b8d956e295a4a1c9430bb230f40218103171932ce4b38cb2974320a442a8b2b14c60c0c4f38a6f16a633bc4d28aab177a2e842118b3913621eec4608cb118962aa44648bb2977b29b41dd8b2b14c62aac2118baa94df03f443c4bdb90ca21a46bb88b117b626fc4d28bad1afe047a5edcb53055a259c4f3896112ee133c5ed49e79a6203e443c4d0f81fa29325bfc8c10c1e2dfa6bbc9bf19be09f45158af2947f28ac5794b7f93462dfc65848d590aa166407e8bbf0baa3252469c517060629dc662893111a623545a08d751a2629ec23c4d759aea206451f4cc5998a299c5618a7b08f134f66658be5165634f441b88d1126134f65838d3d0a2e0c0c53b8a7b08f220446658be51656353c6898d7711a2) (ReplayFast.packedGroup 6 0x33cc5a78ce890b7216c5de4b4f90aa03f441b485f90be26145a748f9979a23444988b2b17ca2ab46678a1d1472298463d4bcd91962f324c0c98111f12f365e68517060629dc6b089191262331453d847913be20ec6898d711a9e2ab45f28b07172a33744d185ad117a11e46668a6114c60c0c3168bc7001e05944ae8a2b199632c45798a4115ee260c5978a251b1234725cacd6112322f344988a631a9e20ec28b830314ee331453d84791a2635c45838aad14ee2e5445e8be5134e18b45e3816514560f7c64649a795ee269c5128c2516a602cc68e4c25930e214c6128865101d277e5838d61179a145c1818a77123224c46628a7b1a9e2ab423c8d1310762cdc4ef8cdd19c635c45318a9d10aa2f9453b898518c228945a98855105a21ac4338c6716d61bc45168b7d158e3474372869903ae02cc5538ba899c7268c48c8931107611e46898d711a9e145c1818af7137e0f7c588880512ba2a7442a882d199a298453b8ce3137e2f940858ae115ce2d4c62b8a4112ce34c2671ca7303b2102c67187c3184e2efa4efc517060629dc6b08919179a24c466289df14f611e4689883b166e35c46a78aad160e298c59a8cef10aa2f94416886b10ce29dc5fd898b180a2aac6158a73145a2dac5638a5b13222bda52dc6e50d32075c1ef8c8d14b62f3a5e6c8cb179928f651e8940979b2cac5f28aad127a28e45304b45968e26e45a24caf8a262afa4f9c35313e534ae45e85ad1a552dae4f580d516d62b1a407c98b12c6203c0878b2f195e2f346488c9f00fe2e943844c2b8b1a30f443c49d393a632025bec72b079e2df25b5c0cb0c8a28b45b58c2b0a7d318653981d90816338c5dfc2f5187a21e268ecd1d19da03f452649919322258c2418bbf18c201225fdc963105a1c543958c6100922df25d2cc3d174934765438aaa947b28f463e4d61919635825dfc82d10aa2efc31d85d512d226145fd8d1c9ac335844698b2b17ca229c4a28b4113ce35d2442c885112a0c9a455c853115529be2138ad29ac335844088a6f0a2e0c0c53b8a7b08f2344c6b88c351a9a18b42d6847901fa234445e89a312622f1c666800f14c22574665892f148130d628b830314ee29ec23c8a6f1a26204459b8d4f155a2c1c6a68363153a30d45838517060629dc53d847914de344c4088b371ac235c46a78aad1a9a2f9441680fd0b32145c18188d1134624c46668a61125e28b452089bb158d30d653981d90816338c4688930937726ec29482851869358628b830314ee35346be8cdc966b145c1818a7714f611e46898811166e145c1818a7719ba215407e8bbc94df2cac5f28aad14dd35366a688d316562f94453894513ce359e6ba8b4098bf215c50d4c619662318462f880f1316359a6a6cd4d10222cd45f28b2b0a2e0c0c53b8a7b08f2344c6b88d6114c62f9c5838b851112222c6378a57153e268c45e8ccd14c211e42d68be5105a0c0c54e862d178e34ac007806512ba2d4c62b8ccb12ce34c45204b85966a2f9459588d1126134c6698892e98871bfc6218953090a2e126b0cb3517ca2cac6b08811166a2f945958517060629dc53d84791a2635c46a78a6317ce35345838889111633346638cdd18de295c54f8d1b0a2e0c0c53b8a7b17ca2cac6a78b0708f2311457b8be51656298c5f38c6f0a2e0c0c53b8a7b08f22c1c54e810f12c60c0c5878ce500ca315a68dcd1b043a27745308be514ee23dc602847f14e5277657b8b95134d35864688930972b11fc6028a72934f18b445e8be51a56269c5128b52988b258c6668a6117ca20b453b8a9d11ee11fc539840b06723112602c40b12c620b4428898b183a3012622cce3188a15ea47bc62d117a26d4520892f01f225545a989a700ca34aa4a3cd75128d2c3e429898712c62f945958ccd14c2331c316830314ee2c3c612886511ee2e545e68caf14e63584520806d13ba31d423f8623050a2e3431f8ad113662fa2612c98b0e6e30f443c4b0f8ee22c3a5d2c98710b2325268dcd1b15552d963168b64926b18b45e44b35955a28f449e486584c231a443c49b58c5a26d45a34c0581f221e25fdcbfb1a63307407c4d4d9a9a2f9459588d31a9a145c1818a77102229ec23c8d13166e34c428b830314ee2f9453d84791586299c5478c05128233bc445888910d621945838b3517ca2cac28b830314ee29ec23c8ac314ce2a3c60289411022344c6b88d4f160e24d41818a7714e6042c42a89a317ca2cac5318ccd14c233bc663888b111221ac4328479105a28b45638ba501aa042c4d18ccd14c22cac18189bf15ce075c5208743125e1bfc07c8c2512aa2d4c570866d04fa28ac58889e5059a206c4ee87bb1266050463a4ba595ee2e9469689a317ca2cac5318be713d20b0462b8a650de2275c6378a57153e01944878bb515060342696ca2516a61bc469682f5187a24bc68e8a4113c22a2a698cd4d17ca2cac4688930966b102c0ec885513462cac531882d17ce2cd45328c6f07fa110452b8ca7153e03e461e89d3182e34c4021871716a62e2c460805b064627e45dc839b17692a2e4dd8529186934b65f385b31102220c5328a8b1a5933964168c1d01f229325d2c82d145a2b1c06a810b134623045128b530de2084c3b48ba517720d62512c95501f2293249ac81117ca2cac28b830314ee29ec23c8d131ae229cc6a78c678b1a)) (q (ReplayFast.packedGroup 6 0x323242ec8c106462a0c2f2857699e32ad46768cf0929319444a44cc398fe330a680cc111ae12526534821d12922eac23f899d08c1252645e821d17561184582894895c7280448a83b10a9e22ec56f8a13112e0fc433e8ae31a022c3453488bb142a0c0c55a86a71102217458d8a5917ca1b3c563821d127724ec4728bab1976342a49dc93b0b222eaa680cd0117992b8e534854f117628541818a77156a1a9c5008ae314f62c82571c54f1176245456f8a13156a1a9c4408a011646153c1d8849f15c5285650a886d14b92b8e5e6886d15c62c3610e8a1997560eec5678a86964329a44408af7126e217452c812b166e2b5c454c89f11522c8450c4a7f94c624a450a8a7e9acf29a45568b0d1acd22ee45d8bcc9123224456d8ab091072f3444088831252297a694cbcd11fa24a46944d6f94d2268c4ce8d6f19bd2d0e5e68ab5150a0fcc4368a5e907b29a407e8ab519da33c41818a7714f611e45618a6719b61bfc41e8817956a21cc40b4cdb94d22ad46768cf1060629dc4398cdb168531a66348bf70fb235c25fbca6901fa2ad44398ced19e20c0c53b8a7b08f22b0c533889c902f227440b4c6981fa33b4409881118d220fc5fb48bb950a34a2419c91515722ac25b2c47f16c927fe4858b5a9807300c51889ef0c9527ce4938ac119e1222644489f2968b074c5a24bb793fe2eda59dc9db140a2cea591c857140a2c8a498c9c10e3624c24c0c853130125b6419896c991722ec64549ef917627ba494c929090d2a16542848694930fcc5244aef939e2bba695c9a31a55282e42b8a0a9a0b215c68248d590a2235250dc8571435326e4c588789a1326f46844cc39986326c40b4d71968635c255dcabb15aa03f458b4c33986630dc4e68caa97e3268c1918bf0979b29a45e64d41900a29e45cb4acb821e335666a8c109937304466ac8cb19a929a653488cb193529a645e8a691596350458f8949001e2a6c47688eb16ce280442c898512b6299c5588d4901fa329258fcb1f10b226144ad8a671a7203f42208c96959729a45658d5512522b2c5428adf1a42218456a86a701fa26140168b2919ae24e443f887b16ed35565348d4115962a146aa8887142e242c56a80fd123629c45ad8a0117bd35565658a8515be2b5407e8a131aaa28045ef4d55923607e45388bd694d329a46aa8d41123628ac4d68bc9070a323248dc165117a25224d6ca7111d2201c4928c8d135a0f7c48d88bd12162f640988c0894d329a45318929156a28545658d5514a2299c4568c7f01fa350449f88fb02ca23fc57d8d1f182211045aa4afb94562d7247dc8bd129123fe45e8d4111da23fc47588fb12922bec0078a9b189a2d9c1d88bc294d335546a08a69124a002458288bd1291256e49f88ad113935066a0826f12b60c0c53b893f115a21d45658ad501fa2c3440c8a73030620bc5268bcb15ed20be56a80fd11a321441fe8ca697972d740048a47160a28040168bcb125120665658ad501fa214446a48759a8209bc58f887515623524533881899e323446784a7d91a2145c53e882f18d929764688a5c94c72a445314ced99da298a66accd518f1246e468891a97db23445f64c3791a230da607c8d1181d29fe4688a7e95632ac4531495b91a2256a43ac85101fa235240cc93f115a22725e5cbd716b623941158bca97bf261442c8c9694d329a4531897d1562352407e8bde94d3299c5344bdf805a2a4a534c93f115a22726a0c8cb127e22b46a08a8f143935065338a6319aa232c5588d49127e31e46a08c1099cf134c640495f83a6323a495c851125534366868b969493273c4848a489657129417e8b76915f2f2c45789489527217464b4aef87e6270c5cb49358b5a24d2543c9c112492f664858bd8966f2d0c59b4ad7943a33045308c7c99e329fc542848694c7298c6788bcd150e2b5a66ac62f14ce33545498aee94c7298c5958be512be29a46734817902e204c3ec881917bd21ce5428abb915a2aec5e64d67914e25146b34d0d99021042583ca77160e334c6864b07928229ec23c8b0690872144421887310ea329c0be8b329083163461e885110f1336e66d889c998328e453d8af699a7287453b8cd2960f2a3c5618a6690b7134c2bb4cd3951e299c53d8cd29a1b2d0c59b883f1a1a216c41e86fe979b145c1818bcd160e33044208cf519e603f4667894d123a228a4a6ca77108233d467980fd113e25345348ce9185a29cc42888d499d3254423c8ac314ce210467a8cf3106e33a248ec98510b221e2616c26f117a268c4e288df11b2237444f88fd137e30b458880090aca20144738cb91816257448e88d715c22e22498c9d10da22a8a41bc0fd10a220da660c8cb19822f9459588d1126133065e68aad199e287451c8a6118f52c1e5e68b070a2e330446588f89983254423c8ac314ce33044208cf519e603f46678303169e217c4d189c51056254423c884119ea33cc2cc8cf7199a298444f894d14d2284446f88d911fa29dc4df8aaf113e25345348be5108233d46798b7116a626fc4d189c512a211e407e8cf71562333453088df11b233fc5208b470aca302c4e88b1715812abe5578af90e56076467c8a730ca22d745628cff0aca201410e80b31482290c605881d181e342465e485f9146217c4208cf5149e33ca42fc85f155d2d3e4a884791586299c660884119ea) (ReplayFast.packedGroup 6 0x334c3e78b0300d22cc41fe8ca6983733b460d83f105a6308a60dccd3093e215c4408ced1836144461182fd1886317a653c7b910ae329a60dcced19a6127c4408c1b1846215c17e8c4318bd306e42b8cd3110222e44bb8ced093e1f3c621802d16530ff45944c199832306c67883031562334c1f589d1139a2d4c507800b12ce222240bccf1060629dc53d84791586299c40b497f99e20c0c5588cd307d625fc4e889cd16a6283c1a988b898d3214c634898510f12b5e4e08d249657215c595494599e20c0c53b8cc1128930ee55a8c3a94d329a456b4cc194d23302583ca69160d34f65348d3c933b29a44ce4aa594d22a925e6cc6d1799340e6818bcc94f729a453d4c0d94d23032481ca691205297e52f8bcc925b29a44964aad94d22ab258dca69163520a65e683eb156a2ac4419882915ea0bf46698881150a30f454c82fd19a62204676849f1886325a54ccc6d04a62a640348b31192d2a6652c8b770b9a2a645868948987b2f345348ab5150a334c440883305fa30f452c849f18da2ac45bb8a990b9a0fac4148af519e20c0c53b896d179a2ad45428cd3110220cc17e8c3d14b2127c6368b771562173409583eb10522bd467883030fb220b464b80f912aa31fc4b18c1d121e0eb42bf88a4921f2f345348ab5150a1f6466982c114be243c4f48ab115322734678830314ee29ec5258bcd156a2a1466982c114be243c4f489cd19e20c0c50c8a870d7200244528ae316d1292e58d8b2114e611fc5718a4a98ff29a455a887319e20c0c53b8a7b08f22b0c5338c7f147a30445568b3717ca29cc5a983ad0d7229a45d58461160a22f4457899c92db229c53983ad15c625b46608944929329a46698cf1060629dc53d8ab510e62c6c590894914e52516530894492db27344e08b97000a2b3c4924c3d80d22cc464b482985fa334c44084a516ee01a45988c96997f244c65f4cd3979a29a46698ab5150a20a46368cf1060621cc6768c3d11962c1c460860f12d930f65348ab519e20c0c53b887318e22ab451c8a61119624f2669ccd3117a22bc5e688bd156a2a144148c6d187a2ac440381651456249464689af07be32e410e8ada905333c41818a77156a21cc4148b3119f629a458a8cd319e20c0c53b8ab510e62804016844114c6276c5568a3914c2294a414ca69156a33c41818a7710e62c544148cd316762804016844114c6276c6b54b3b99e20c0c53b8ab510e633ec5348ab510e620a46b580f918362ad4678830314ee2c5445e8cd317ca31c459d8bcd19e20c0c53b8c710dfe01a455a8b15117a21446698a85156233b41f58953128e29bc5078ad914e6244c17e8b6516ee201c43e8a3114be0c8c42d4b3b94c62cec23f8a73115e2c5448688bd19a61f642b5880702ca30bc5188a711332348c2254b3b99e20c0c53b8c71162a243461e8be5117a334c31687d916762914437880714e630045188999120a27224edc62d18e229cc23f8b3a99f7231c4958cfb18e2276c63e8a6114d2334c463892b19f633c41818a77162a22f44288c3d14f611e455883eb148629044da88b113c628a464b49db962a22f4669862d13b630f455889411a5616b41918cfd07be2b6a67dca69162a30f46698aad19f625642d689a315cd348e69189ee905329a4678830314ee30f458a8829155a2c2c6384829956a21cc51c8a6114a52c564658a69162a214461e8ab519e20c0c53b8ab110e60fac4148a1d1a7a31f46388a61182600242b28a4717e22b6c50788c3168a325c678830314ee31c461e88c3156a2cc44a38aff14c520a658a885119a61f644098cdb19da2cdc4148ca11afe298468a8bcd19e20c0c53b8c7119a61f644148851156a2a145ed884114e625c44ba898310a9345668a8a69187a334c678830314ee29ec23c8ab107d626344c18af51486290429489e3107e20f268ac83f183e20f468a8c9504fe355a6bfcab510e624f25a2ca69187a334c678830314ee29ec23c8ab107d626344c18af514820a1429480cd1689215642a8d7f14bd32865348ab510e62ab451c8a6112792c565348cf106062ad44398ced11962c1a4f1ccd3050a30f44dc8cf1060629dc6388ab51562323c402881d13c6033456d88bb162a2342609cb5d187925b661e89bf134632e42b28924987b29a4678830314ee29ec61e8af718d2293261dc54f117521be55a88438d0222ea537c3e7119934ae50e89411a562cda4ccccf106062ac41f589fb06461da45078b5313320ab44b38a6e987b2ad443988cb1472298449e4d7f99a61f6441488510b1a1f5c6bf8c3d183a25c4421485599a6042c42a87d912d22ac41f5886f1222134c1fe8c3b194e1bfc07c896d182630746508caf15ea265c4c68c20920f1d7c64049d39226134c4e94c3b979a2ad40168a63121a2a1455883eb10da060452f8af509a632ba4a3c2d310fe215c03487cf16ed231e4c58851192d22d6598806916ed26a64d488b49187280455a8ab107d600b4531890d15d227040c08af4962b33c41818a77156a00b42208a63162a29ca673c911139e339a574c1f91a4a2ba45ea48b58aca22d446188c71815334e5348ab510e633c418188cb19a635c2467ca69119d251655a887318fa28746b848a794d22ad443988a7128a34f44a348cd8f9e2122467c8cf119a30ea482c905120e2434558885d15b62bfc1ef824d159e))) (q (q (ReplayFast.packedGroup 6 0x302a505c49f110221cc55a86a715be282c5098915142e0b4c5898877170535f655d80091afa270c4928b4314c2333c4418a1c96872d0c681895108f221cc55a87b1129e0c0c53b8cc1130229045a18d0310e6289c42981e715762ad43d88adf130a33c46498a1313ca34226becb431a06079c4a7830314ee333c6be88c519822b2c4554d7d999e29845f18c1110e635f455a48c580122aec4e089249687002455d8b43138224925a1c8cb15762d0c4de8873118a227c4f2854117da32d46948857156a1ec46678beb1932324c4c38cd497d7253c1818a77199e28746608a6118f5231655d89bd138a237c46c89a3118a2fac4e68bec996b273410e8cb49687333c50e895108f2361463d4c9990e62b7c0ba867d19b123160f38cd2913f079c2558abb11be236c44f8b49169608e44624cb5921632d2455cabb10e62ad43d88adf12a211e44558853144e290464c89e5018e34245094cd395761504684495f9372257a55dc8731576249a678c873156a1ec451389851501220e4658c7a91fb21cc55a86a711fa220c5918d28997f0c8c65f4d8594c231a407e8d84993731a407e88511935272e577851301d6272a45dc571148e285448483f316b527ce4f98ab0991b0f7c64649a98d022d6a661c94f0fb2330c4d48a6712ae257c5664a15942a22ea40bc54f142a22ea455cc690f6222aa634cc69102e2ad4678830314ee3304530887314a5205e40b89c1124a205c55a8cd314c62d0c0048a4713fe205c4e0880514f200245238ab519a6298c5a18ab115b6247c5cc89cf1175247e55a8cd314c6205c5a1891f117624245ea4817902e03e41f58ab1162e2bd240bc81719b633b441f8c1e93ab275448584e113fe291c65a4cd39562334c1f58881153a1dbc507883316562ad4507883305fa2a743b780f910ae334c4408c6919e20c0c53b8a85112e00b45918b77093e17345e688a714e6231c4958ae2914f334c507883311022a743b7802d164604ac44b80f918d2231c4534b2b95ea149c5954a0f953a1dbc42b8cd3156a2a1455883eb141e24d42a68527111d24d657a8935156a2a7407c8c6910e628f4678830317ca2a743b7885719a622046b78cf1060629dc69e8a7318760eb455a8a9d01f2215c0168a1f15622b6c37283ad18ba1bf45d74a1f9176273c5cb897d165135be56386cf0b0a00b452c4a3d955a2c6c4e08925001220144ae802d118e28f41298d6e926b2f3424f87cf162534f66698a9d0ede215c44085cd0f721f3c52c48a7956a21cc55688a7163634f451e8b37124a287c49a488f953a1dbc42b8cd311021f3c5bb4a9d805a2a7442b8cd3110233b44478c2305fa2ddc0348b3111a1223e54e885719a6220444789770f9e2ddc0348b311651223e55a8ab1111e2b6c1f58d0515ea2a1460d8bcd128a2a74669888119e20c0c43988b913f60d4c4b4896b058205346b38d1117ca2b5c4bf8aa292d325a40348b31194e0fac55a8ab11a0a2bd45428a5f139e334c4408a9d11720d4c4fd888f15b625144e08c1b179a33c41818d1115463492653c3fd194d2a8e4e08805145629e437e8aa312422ec24b4ca9d10ae334c44087cf16ed341654e8cd3110234140348b31162d251654e8c1b10ae334c4408c6915620fac4a287d912d220b460c8af50a4e23344c68829141e264c4ca8b3311720d4c44880691662318c63288c7173a282427f8bc09123215c440824116ed23361f58ab118322bd42938a9d19a6173446680691662234260ccc6916362f944a287d919e20c0c53b8a7b15ee2a746698c1911222ad46348cf1060629dc4a28b1b14f62bdc54e8a8518362f344398571000a2a24536802d19a61734466806916622342536ca73075a30ec5368cd30fb220b44b18c1d13d222ca536ca3d138629b455a88731add22464488ab5150a306c5e68a9d10ae334c4408873075a30ec5cb89c3147a00b446387cf1169224653985cd0f7223340348b3111a1225e42b897d005a20a254ec02d153a225c42b8cd3110222442e68a5900d22cc462f4891953a224442b882907d62ad455884a515ea2a1460d8bcd18d225f4678830314ee2ad4439898313162b8c5398aad1ace229c58d8959147a14a41298bad04fa28ac5a34bad99a620b44ba897d19e20c0c5d689a5114a3072571c9cd19e20c0c53b8a7b156a21cc6698ae3075a2e5c0028a6d1572251457b8959147a14a40858b38957300145678924953b00b454e8c69156a2a1460d8bcd15622ae46768c23160621b452f83fd07d6153457a89cf0f9e334c678830314ee21cc60b8c3b14e62a846b38b1b105a270456b88950012201400588a518b62d4453c8d111436322c55189310dfe281c48f892114aa2e6c4f5826b13e22b1a60bc3eb156a2ac46768c230a9a2bd4542886d14be273c5818ab918362f346348c17156a2ac455c8a8518362f346348ced18462c0c4368a5f0f9e0fac2a68af519a633c41818a7714f620b444a89e90016344450d8b3100d234344e0894516362c84539847f0c5a22cc55f88e5163134364e78cf1060629dc53d8cd31a1a2e5c4728571000a2c145678d25128a2c6c5908b6514e5305e3ec8c171a812a7654e8cd2982f27044a24d4199e20c0c53b8ab510e61f646b3894514e62b5c1d68d40912b225460b8c1519a6220466d88850b661b3c54b4d11875a15fc6884b0390ae) (ReplayFast.packedGroup 5 0x242464089cb14ce326c6704d7d849a2b3c6be4aef942a2c5c4f98aef138a2d94497885111aa273c48488bb10f229345de897d1492330c5cb8a7312462dc456e4aef84a6285445d8aee948f291c5f648138016204c408883f0756214c4bb897912ce357443480c717e9255e5668ab512ad2986530893c92cf002c4b3493d919624f25ccc67708222e5c5cc862115912e860e984bb17412b762bf8a8c92cf259c1a98adc96cb0fcc50a490787e624345ad49d793ae241a694cb651a51233e40e88ce93b7276c5564d33903a34ca55acab5130123565b288d4977b2d945de489d903a227250dcb651435267640e899c925f2d944974b7196e231a25f2cb5317c931c66388aac9247248c556493d903a24f2606c81d1819240e40e8902962f2d9458b4a7394e62ab2547c81d151d338640e8ce0995b2ab46568c6890f32d9443c4b6196ca2d8256ec87315b929365b28a4c99532d94654497990e625e24bbc87312ee25d4569488d8a9e339a5f2cbe515592d764868b5b16ba0932529c02d14c5357655a8d5c955b20745568a3914c2294a524c3ad14912a164938a8497eb22345fa4873840e31a255ac7b118d12d9607e8c6896bb2b3c5ae48bf917e2d926bec9c1124934a64c2885910f1207640e8d291afa291c55a8a0116b635f4523887315be242c50b8887142607e45eb4ab590e62ad407e88d0903b214440e8abb10e62ad435380fd129e0c0c53b8adf199e237c46c8a05005a25444e3895110e62ad401688510d4e21fc3e78a58938f285c4e38915139a284c59182fd11fa213c4248c9919b2330458d8d0316522984638837712fa262c5f18cb71822268c4db4951805a21444398ab50d4e2b7c4a88a13122a285c43f8b771256207455d894f060629dc6678c990e02330458d8d0314c231c45f18a93131630441298bb6952721cc55a802d01fa2a4a5bbc7cf16ed25464958873156a1ec44438a1712a226145404951957627344e3881d129e0c0c53b895116362bdc63889371226237445485490506340c5398377075a2a0c37e8baa9503326454048dd9afa236446e88bf11cd24ae4398ab501fa00b44958851103a2aec353894f060629dc56f8951141617343678d031102326434b8b1b15ee2c845f28a7312b22b1c1d6893b0dca2ebc1dd8c3919a524ee5098887142e087449d4881910221cc55a86a70f9e2dda558cac1156133664398adf07e20b4c66c4a0b90ae282a40ec8cb103a254423c8c491b0a333c63d8a1c903b333c50e881d119631ea40ecabb138224942b282ab100a2074474895108f23612474cabb138223a446f88d91202236c0e98cd316962d240188c331346)) (q (ReplayFast.packedGroup 4 0x11e45b88be5042629044c182991951298e53d847914c62b0c4938a67131a2d8444e8b36925324a448682d715ae2d6c606844c925324a44468a5e917f22fc40381651456249464689b1197e303a446c88d139e153c5cc4d299a52232c58b886d18e2286c5428c711382240c4924a85950a249c5588a5f14c61a044f68b5c9a5323545394b5d96ba34a26b8ca691ae129064868a411372257c5d08aeb0aca300c2708c0e93db27b44218a7713b529a653b881d14d1330653b8cc114c134a6694881d160d2f966948be498e329dc6384a7b94ee29ea539ca7714e529065208a60995b34a46564a4394ee298453d847914852b5e4468ad6920700242b2888d1205323e53b8a0110da11045398c8f13622704542892714be294c48884d319061bb44d44c8f94ee110453988711402323c00485651206244444689d3124e303c5748a5294ef29dc694c3031a522c5c4f94d2994c223546948a391afa2bdc4968b65102e2854673844d120e286c53f4d7d96ca286c53f8a151afa241a56bc9cf173315944e0895f15ae2e625b2cb65143629fa5b2cb65162e27ca5b2ca1516ca24245ad8909139e2bbc53e8b6511aa093422686ed119e29e43ec8d7d18022b0c4ab8acd08f226f453d892d154a2e5c4eb89f910262a32600c44d18021bb453c8b65139e) (q (ReplayFast.packedGroup 2 0x267400489bf162224bc5214a7b998229ec23c8d3319363402660ccc110e2286c46a8a7290e321c46944a1b8fb2286c46589bf02162494402895d15c232b2465c8cb14f611e464d8ac31282299c5474a1b90e2286c45f87d910da24a45318b7117ca24344608a010302323c5ad89d507be291a460c8c114f6) (ReplayFast.packedGroup 0 0x98510f221646604985930a33066608d7114f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000040181012000000000040480000000040400820440000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000040181012000000000040480000000040400820440000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b4 : plus l z d 4 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j1.mp) (eq.mp a))
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ _s 14 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ _s 19 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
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
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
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
  exact peel_all [8,30,34,41,47,58,66,103,106,114,157,160,168,175,176,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b15,b17,b20,b23,b29,b33,b51,b53,b57,b78,b80,b84,b87,b88,b93,b104,b117,b121,b128]) rfl
