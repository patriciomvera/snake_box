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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 673482904471784551806394269704)) (leaf 35737416605737)) (.fork (leaf 4424177) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4563499)) (leaf 70927023743073)) (.fork (leaf 4506093) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1257824460501553204927940493436)) (leaf 45501833335)) (.fork (leaf 575) (leaf 53401953))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 130304812884013)) (leaf 136903762026697)) (.fork (leaf 4473315) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 451026428647)) (leaf 132507192058031)) (.fork (leaf 4358513) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4260137) (leaf 4366867)) (leaf 91819355463811)) (.fork (leaf 58399683) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 454113813233)) (leaf 4588001)) (.fork (leaf 35737416622125) (leaf 4587979))) (.fork (.fork (.fork (leaf 4506083) (leaf 871577492225609516479219892256)) (leaf 4506089)) (.fork (leaf 1228113899115955198964373258352) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 62129856716879)) (leaf 4407703)) (.fork (leaf 732911281978543932467369525284) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4243781)) (leaf 56892171)) (.fork (leaf 68727597867061) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 107212249784323)) (leaf 639)) (.fork (leaf 70926889607261) (leaf 54483429))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 132507057823917)) (leaf 4268551)) (.fork (leaf 665) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 57072417)) (leaf 134702322458677)) (.fork (leaf 58203051) (leaf 4473289))) (.fork (.fork (.fork (leaf 57285435) (leaf 53762445)) (leaf 53331750412365)) (.fork (leaf 101716972740661) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4538831)) (leaf 39035280089091)) (.fork (leaf 96214716899371) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4588021) (leaf 55531042086981)) (leaf 43488321625)) (.fork (leaf 831958574674898568059919368208) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 70927023743041)) (leaf 54303183)) (.fork (leaf 120407060602907) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4506029) (leaf 1247920940039705221737177874552)) (leaf 56628003282983)) (.fork (leaf 4391271) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 66524279136309)) (leaf 846815667870933741150711365654)) (.fork (leaf 990414902064898750246514917392) (leaf 4276553))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 66528305913909)) (leaf 46440415236)) (.fork (leaf 4432411) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 50064736314)) (leaf 95111849811981)) (.fork (leaf 1010214688548219814063071363096) (leaf 53746059))) (.fork (.fork (.fork (leaf 4588005) (leaf 4211031)) (leaf 85218258313243)) (.fork (leaf 70925010214945) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 62126769446957)) (leaf 47833655336967)) (.fork (leaf 443643552467) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 585)) (leaf 476799378221)) (.fork (leaf 86322065793051) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4506059)) (leaf 827006209981051255601953816590)) (.fork (leaf 47834058006599) (leaf 681))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 53332287234073)) (leaf 95115071070253)) (.fork (leaf 4260169) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4325753)) (leaf 955748349207967563039883952259)) (.fork (leaf 139103322218653) (leaf 55990941))) (.fork (.fork (.fork (leaf 122) (leaf 931005867666333557036501762104)) (leaf 435857973953)) (.fork (leaf 52883652708) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 45099130993)) (leaf 4522397)) (.fork (leaf 647) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 464584073995)) (leaf 455590388467)) (.fork (leaf 4497955) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 15971647750865510403)) (leaf 1188499817268446144018875940960)) (.fork (leaf 439213826761) (leaf 4342033))) (.fork (.fork (leaf 17043571204103) (leaf 52228882915351)) (.fork (leaf 69825364418591) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4456951)) (leaf 1010224360840251973481320841240)) (.fork (leaf 107211712913411) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 1109271653573455062323789299776)) (leaf 55958169)) (.fork (leaf 4358441) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 53286355050)) (leaf 70926621139049)) (.fork (leaf 140203907735727) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 135805726941411)) (leaf 44535523156043)) (.fork (leaf 70926084153425) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 139105067032699)) (leaf 48934106603603)) (.fork (leaf 123709622509781) (leaf 70925010329681))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 140204310323383)) (leaf 96218475782191)) (.fork (leaf 70926621089897) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 53221707)) (leaf 4522491)) (.fork (leaf 4325729) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 30239724199943)) (leaf 54335955)) (.fork (leaf 1129071441495703231432567619656) (leaf 4391285))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 762606125262424593148619816980)) (leaf 53778831)) (.fork (leaf 1252872095844639916863203786938) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 4506097) (leaf 5021876)) (leaf 990414901474535384244131266576)) (.fork (leaf 4227417) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 127008827564131)) (leaf 1138976170883411369896697167948)) (.fork (leaf 51132995575877) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 1105924)) (leaf 4506085)) (.fork (leaf 473846227747) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 70926621089889)) (leaf 965653078595662189055595044870)) (.fork (leaf 4276505) (leaf 47245819920))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 99509896421429)) (leaf 846815668756404478836625424406)) (.fork (leaf 4424129) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 140204578889967)) (leaf 4473241)) (.fork (leaf 53823291506) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 4440533) (leaf 841863304062557166928214392852)) (leaf 472369652513)) (.fork (leaf 1119166712108040132263515553860) (leaf 56629748359175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 101717107974297)) (leaf 4301323)) (.fork (leaf 7194383321030331514884) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 68727732084829)) (leaf 99513654485013)) (.fork (leaf 631) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1138976170440675999679115264076)) (leaf 62129454227497)) (.fork (leaf 58384725) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 89619258433539)) (leaf 732911280207620468745741565960)) (.fork (leaf 136905372803273) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 52642485)) (leaf 57731273482279)) (.fork (leaf 70927023349823) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 66528037642313)) (leaf 871577492225609516479488393296)) (.fork (leaf 56628540153895) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4424089)) (leaf 4210999)) (.fork (leaf 124805644050563) (leaf 437737251523))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 112705378295877)) (leaf 15976151900248694787)) (.fork (leaf 792339658304644129070137081888) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 47830836387863)) (leaf 99509627953173)) (.fork (leaf 4571573) (leaf 4243715))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 128107668906183)) (leaf 4571537)) (.fork (leaf 931005867408065628105368862776) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4440571)) (leaf 45631544647683)) (.fork (leaf 4571549) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 1262776220732490710621275799678)) (leaf 57269049)) (.fork (leaf 123710025162959) (leaf 48934106505287))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 62127843434573)) (leaf 4588031)) (.fork (leaf 55528894341157) (leaf 47834057990151))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 54843921)) (leaf 53582199)) (.fork (leaf 4243835) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 85221748859011)) (leaf 4407799)) (.fork (leaf 136904298930329) (leaf 4505999))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 127008828055651)) (.fork (leaf 434515632827) (leaf 70926620958809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 931005867666333557035696324664)) (leaf 68726792233005)) (.fork (leaf 4325683) (leaf 172))) (.fork (.fork (.fork (leaf 4227425) (leaf 70926084202601)) (leaf 48933703852103)) (.fork (leaf 29138736029701) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4522453)) (leaf 443509318355)) (.fork (leaf 34636696870935) (leaf 4243789))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023824991)) (leaf 1129071441495734758279361364040)) (.fork (leaf 101716973494325) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 58384753)) (leaf 46732801122309)) (.fork (leaf 851768033450251791294590943256) (leaf 55777923))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 443777786579)) (leaf 911196409186092209084383756336)) (.fork (leaf 53332287348809) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 625)) (leaf 4260177)) (.fork (leaf 1208302022488926717672722595944) (leaf 4456897))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4587999)) (leaf 673482905652448238364382052360)) (.fork (leaf 123709622493385) (leaf 53614971))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 99517816152117)) (leaf 645)) (.fork (leaf 58384665) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 23641312026627)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4210951) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4211019)) (leaf 439079592649)) (.fork (leaf 61029808365639) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 56515293)) (leaf 4211047)) (.fork (leaf 56628003266567) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 131403384938543)) (leaf 40669405231)) (.fork (leaf 96214716899367) (leaf 56711925))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 69827109511223)) (leaf 74225826193411)) (.fork (leaf 56908557) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 58219437)) (leaf 851768033450251791294591041608)) (.fork (leaf 127007083520135) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 95115071037483)) (leaf 69826975162423)) (.fork (leaf 72019286728707) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 132506789388489)) (leaf 53331750395977)) (.fork (leaf 4374801) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 72018481422339)) (leaf 134705544077493)) (.fork (leaf 56630687948871) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 970595771292620742025836265480)) (leaf 4587989)) (.fork (leaf 4243795) (leaf 56498907))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4276569)) (leaf 4522465)) (.fork (leaf 85214231748619) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 139103322218709)) (leaf 70926889607285)) (.fork (leaf 673482905652448238364382035976) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 42145980485) (leaf 135804250415303)) (leaf 56138415)) (.fork (leaf 112711552868493) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 128107668906181)) (leaf 454248047345)) (.fork (leaf 44535523123217) (leaf 4522489))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 109410601984131)) (leaf 70927023808625)) (.fork (leaf 4309265) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 140203773255855)) (leaf 4407731)) (.fork (leaf 453979579121) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4473303)) (leaf 4596271)) (.fork (leaf 53331750035473) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 58384671)) (leaf 4292939)) (.fork (leaf 53330676293663) (leaf 44025258081))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 7129)) (leaf 4391281)) (.fork (leaf 635) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 443375084243)) (leaf 105015105675311)) (.fork (leaf 4571529) (leaf 4440517))) (.fork (.fork (.fork (leaf 4587983) (leaf 4374849)) (leaf 1084509830362490931463398277174)) (.fork (leaf 130) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4571575)) (leaf 931005867666333555936184696888)) (.fork (leaf 4588017) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 31339772813353) (leaf 1109271653573446052925511303232)) (.fork (leaf 767577834835439090877182820374) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 48934106603545)) (leaf 124801482793059)) (.fork (leaf 817101480593356629586108497930) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 990414902064898750246649167888)) (leaf 111610833232003)) (.fork (leaf 4588027) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 43431850270727)) (leaf 58006419)) (.fork (leaf 99515801968661) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 43756789853) (leaf 633)) (leaf 463241732871)) (.fork (leaf 37934560485379) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 124807791796355)) (leaf 58384717)) (.fork (leaf 812149115309177476872504115208) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 51809779796) (leaf 58039191)) (leaf 4210991)) (.fork (leaf 458543538941) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 822053844696854088489839919116)) (leaf 4358525)) (.fork (leaf 69823216672815) (leaf 4424081))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 473711993635)) (leaf 70926621024313)) (.fork (leaf 4391241) (leaf 68725987057749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 28] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 78624276406403)) (leaf 4506061)) (.fork (leaf 1119166711812874212685653246020) (leaf 460288582399))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53025075)) (leaf 4456953)) (.fork (leaf 76425118900227) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4538849)) (leaf 53332555767885)) (.fork (leaf 1079557465668652625655670014100) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 450892194535) (leaf 54499815)) (leaf 41877512257)) (.fork (leaf 4424149) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 56154801)) (leaf 35736342749201)) (.fork (leaf 457201197817) (leaf 4374825))) (.fork (.fork (.fork (leaf 4456857) (leaf 18144022454287)) (leaf 4473301)) (.fork (leaf 55073325) (leaf 65428391780451)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 70927023808609)) (leaf 673482905652376172523805573128)) (.fork (leaf 25840603750407) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 58384767)) (leaf 38655893521)) (.fork (leaf 24740152582149) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 43891023967)) (leaf 62129453998121)) (.fork (leaf 4489697) (leaf 4227441))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 125908377215173)) (leaf 52231030431771)) (.fork (leaf 110511187435657) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 67626072694811)) (leaf 1084509830362490931464203714614)) (.fork (leaf 140204578660475) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 62129856897071)) (leaf 72018749874179)) (.fork (leaf 458812007165) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 911196409186092210183895384112)) (leaf 134705812644067)) (.fork (leaf 44535388905489) (leaf 4440451))) (.fork (.fork (.fork (leaf 435992208065) (leaf 643)) (leaf 54122937)) (.fork (leaf 99517816021045) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 673482905652448238364382052364)) (leaf 53330676293649)) (.fork (leaf 4235779) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 56924943)) (leaf 4522391)) (.fork (leaf 54532587) (leaf 4292945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 881482221023039860632889884708)) (leaf 52229017165851)) (.fork (leaf 767577834835412069279418597398) (leaf 4522493))) (.fork (.fork (.fork (leaf 4563499) (leaf 1010224360840251973481320742936)) (leaf 599)) (.fork (leaf 4473335) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 43435608825863)) (leaf 46843117578)) (.fork (leaf 131403384741935) (leaf 39192829977))) (.fork (.fork (.fork (leaf 49796268086) (leaf 458677773053)) (leaf 35737416605713)) (.fork (leaf 437603017411) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 76424849481731)) (leaf 1208304440598833875861399470184)) (.fork (leaf 136905641205941) (leaf 42414448713))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 836910939368709853920291733522)) (leaf 4456945)) (.fork (leaf 4555201) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 139104664461493)) (leaf 105015105904687)) (.fork (leaf 4456905) (leaf 4260217))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 55024167)) (.fork (leaf 822053845287203943693542785036) (leaf 4227401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1188499817268455151218130681952)) (leaf 128106595147913)) (.fork (leaf 67626206978075) (leaf 58384727))) (.fork (.fork (.fork (leaf 4456889) (leaf 4407755)) (leaf 85214231765019)) (.fork (leaf 464449839883) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 61027123585067)) (leaf 69823350956063)) (.fork (leaf 4530727) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 1158785629363652716749034913876)) (leaf 89620063739907)) (.fork (leaf 4506001) (leaf 4538781))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4473337)) (leaf 464718308107)) (.fork (leaf 822053845287203943693542834188) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4358521) (leaf 69823216607263)) (leaf 18144022437905)) (.fork (leaf 96218744217647) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 42334217674757)) (leaf 4276521)) (.fork (leaf 68727060930605) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4538769) (leaf 657)) (leaf 56351433)) (.fork (leaf 4342105) (leaf 140202699579599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 1238016210762704572061983604852)) (leaf 457066963705)) (.fork (leaf 4276601) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 53598585) (leaf 117110136348821)) (leaf 30238650343447)) (.fork (leaf 1228113899115946189564484649072) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 61029808201775)) (leaf 35737953542169)) (.fork (leaf 117111747322053) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 87421711769627)) (leaf 1119161876109595754168954421316)) (.fork (leaf 35738356211759) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4243717)) (leaf 53332690001951)) (.fork (leaf 4334095) (leaf 4588013))) (.fork (.fork (.fork (leaf 4407727) (leaf 4440525)) (leaf 473980461859)) (.fork (leaf 83022322917507) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 53331750395921)) (leaf 4456879)) (.fork (leaf 693292364427837485998026178580) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4456849)) (leaf 85221614641283)) (.fork (leaf 58384647) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 16084238292916330507)) (leaf 4407759)) (.fork (leaf 56548065) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4538837) (leaf 58384737)) (leaf 53332689952847)) (.fork (leaf 52212482138) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 140202833862863)) (leaf 4440573)) (.fork (leaf 137997233119323) (leaf 4571545))) (.fork (.fork (.fork (leaf 53926305) (leaf 1228113899115955198962762645616)) (leaf 792339655980340863884071403552)) (.fork (leaf 70926889525345) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 85222151577731)) (leaf 4440531)) (.fork (leaf 461496689413) (leaf 4424141))) (.fork (.fork (.fork (leaf 55450203) (leaf 4555261)) (leaf 119309428007063)) (.fork (leaf 655) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 136903762043093)) (leaf 131407277777123)) (.fork (leaf 1143928535577249675705230868558) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 138003542139035)) (leaf 96218744414255)) (.fork (leaf 56531679) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 70926084202577)) (leaf 57645927)) (.fork (leaf 4473317) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 62125695688749)) (leaf 4325755)) (.fork (leaf 4538777) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 70926084087889)) (leaf 136904835801289)) (.fork (leaf 53008689) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 127005338427527)) (leaf 35736342700049)) (.fork (leaf 455456154355) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 35738356146207)) (leaf 57088803)) (.fork (leaf 1183538385630951721292142985310) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 54352341) (leaf 47380054034)) (leaf 25839664226311)) (.fork (leaf 58384761) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 457335431929)) (leaf 985462536780692576485103419406)) (.fork (leaf 69827109511271) (leaf 734096635537178628))) (.fork (.fork (leaf 42682916941) (leaf 132507191861423)) (.fork (leaf 615) (leaf 713101823203226734181090525200))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 478275953455)) (leaf 139100905971885)) (.fork (leaf 1129066605497276867736515969096) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 54139323) (leaf 46734412161093)) (leaf 653)) (.fork (leaf 130303739076653) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 55630449)) (leaf 53331750412361)) (.fork (leaf 464852542219) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 118207768879239)) (leaf 139104127393965)) (.fork (leaf 121506572230797) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4358523)) (leaf 1247920940039705215139034103928)) (.fork (leaf 4227457) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4325757) (leaf 124806046703747)) (leaf 53332287332425)) (.fork (leaf 16079734143533146123) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53328528744465)) (leaf 1158785629363639204299945443412)) (.fork (leaf 45636067449) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 4473333)) (leaf 4506063)) (.fork (leaf 69826572574767) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4473305)) (leaf 29140078370853)) (.fork (leaf 4243837) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 470893077275) (leaf 121510330736797)) (leaf 55056939)) (.fork (leaf 123709622509721) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 46574649350)) (leaf 4530727)) (.fork (leaf 99516339658901) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 1188490447982663666200514658400)) (leaf 55433817)) (.fork (leaf 1059748007188411278803332268172) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 57730333745221)) (leaf 52822711)) (.fork (leaf 4473239) (leaf 4358465))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4465183)) (leaf 139105067180253)) (.fork (leaf 46734143692805) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 96211495673871)) (leaf 461765157637)) (.fork (leaf 1005271995260933923337441165334) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 4587973) (leaf 4555257)) (leaf 4522419)) (.fork (leaf 55401045) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 70925010280481)) (leaf 4227353)) (.fork (leaf 792339658304644129070137147440) (leaf 53002939))) (.fork (.fork (.fork (leaf 455724622579) (leaf 48934106112023)) (leaf 4596271)) (.fork (leaf 4276535) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4489713)) (leaf 44535523123271)) (.fork (leaf 44) (leaf 133))) (.fork (.fork (.fork (leaf 4571523) (leaf 1129071441495734758279226654792)) (leaf 4301323)) (.fork (leaf 101715094462601) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 35736342749209)) (leaf 44535388905541)) (.fork (leaf 113811198697607) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 119311441272983)) (leaf 671)) (.fork (leaf 4211023) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 461630923525)) (leaf 436126442177)) (.fork (leaf 58022805) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 44964896879) (leaf 86322065875085)) (leaf 44535120453701)) (.fork (leaf 4424161) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 1109252612881106658073752371264)) (leaf 4497955)) (.fork (leaf 623) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 4227393) (leaf 812149115899509319876720754696)) (leaf 452368769771)) (.fork (leaf 62127843385361) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4292989)) (leaf 4407743)) (.fork (leaf 57105189) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 4571585) (leaf 70926889590881)) (leaf 1064700371882249584611865968782)) (.fork (leaf 970605443289509498214958530568) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 140204444672215)) (leaf 123710025179351)) (.fork (leaf 4587981) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 476933612333) (leaf 137997098901595)) (leaf 1138976170883411369896696709196)) (.fork (leaf 47830836371463) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 30239724216359)) (leaf 58383297)) (.fork (leaf 4432411) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 53565813) (leaf 990414902064898750246649135120)) (.fork (leaf 4309361) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 53331750363153)) (leaf 812149115899509316028228730888)) (.fork (leaf 123709622493337) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 673) (leaf 56875785)) (leaf 136905372803301)) (.fork (leaf 4325697) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 69827243663455)) (leaf 1143928535060736335292688089166)) (.fork (leaf 1134023806189555049689116655690) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4374809) (leaf 62129454243913)) (leaf 69826438291503)) (.fork (leaf 138003407855771) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 26)) (leaf 54876693)) (.fork (leaf 62125695672361) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 58384681) (leaf 53331750412305)) (leaf 4424093)) (.fork (leaf 70927023611969) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 767577834835439091427274276902)) (leaf 58384685)) (.fork (leaf 56187573) (leaf 4243813))) (.fork (.fork (.fork (leaf 40132468775) (leaf 53975463)) (leaf 5218911)) (.fork (leaf 80823433846787) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 39058595863)) (leaf 4505993)) (.fork (leaf 130303739125805) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 4440501)) (leaf 42336097181701)) (.fork (leaf 4506031) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 1218209169838954549289179250796)) (leaf 4342049)) (.fork (leaf 50601672770) (leaf 478410187567))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4260113)) (leaf 56630151028807)) (.fork (leaf 4555253) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 66526963769429)) (leaf 139103322218701)) (.fork (leaf 4391295) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 57629541)) (leaf 4440493)) (.fork (leaf 30238247673863) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 53332287348821)) (leaf 123709622509769)) (.fork (leaf 66527500738601) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 140204577906811)) (leaf 136905641074869)) (.fork (leaf 940910596906454227163330347068) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 55974555)) (leaf 58186665)) (.fork (leaf 1104319288916514748262704726078) (leaf 5021748))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4342101)) (leaf 861672762837928402911926845468)) (.fork (leaf 95117218521101) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 438945358537)) (leaf 693292364427837485998026178568)) (.fork (leaf 1247920940039705221736103870584) (leaf 4227345))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 99517815234611)) (leaf 54680061)) (.fork (leaf 48933703852101) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 109411541508227)) (leaf 124808194449539)) (.fork (leaf 106115691372719) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 693292363247137775041065943048)) (leaf 136901614280857)) (.fork (leaf 53959077) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 16084304263614980227)) (leaf 629)) (.fork (leaf 136905775308983) (leaf 58384765))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 62129722695761)) (leaf 4325657)) (.fork (leaf 80814775779332) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 30 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 466060649233)) (leaf 68725718556749)) (.fork (leaf 42334217707533) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4243787) (leaf 86322064891931)) (leaf 61029942616163)) (.fork (leaf 1188499817268455153417153937504) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 72019286745091)) (leaf 4440557)) (.fork (leaf 911196409186092210184164016208) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 53332287348761)) (leaf 822053845287149898848545570828)) (.fork (leaf 35737953558581) (leaf 53689057392))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 1143928535577249675704961974350)) (leaf 66526426865737)) (.fork (leaf 53795217) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 125909316690019)) (leaf 31339772813337)) (.fork (leaf 140204713140347) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 649)) (leaf 62128917192777)) (.fork (leaf 99509359501333) (leaf 4456929))) (.fork (.fork (leaf 140202833862871) (leaf 57731139264581)) (.fork (leaf 139103053652125) (leaf 648721082183211673325238550535))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 140204578824415)) (leaf 5014110)) (.fork (leaf 130307497500845) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 55040553)) (leaf 53942691)) (.fork (leaf 70927023825015) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 1084509830141125496230477217846)) (leaf 4555181)) (.fork (leaf 127008828317795) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 4407775) (leaf 437468783299)) (leaf 125909315919971)) (.fork (leaf 48934106505241) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 65427989127267)) (leaf 98)) (.fork (leaf 4473321) (leaf 4424073))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 4268551)) (leaf 70926889394241)) (.fork (leaf 136901614297269) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 851768033450251791294591041560)) (leaf 51944013910)) (.fork (leaf 113809185431687) (leaf 451160662759))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243805)) (leaf 62128917192781)) (.fork (leaf 132507057627309) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 708149458509379421723259224078)) (leaf 66528440279095)) (.fork (leaf 51407077454) (leaf 4342113))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4260209)) (leaf 250)) (.fork (leaf 69826572574823) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4227369)) (leaf 136904298930377)) (.fork (leaf 53332689936415) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 58384741) (leaf 732911281978543932467369508872)) (leaf 110510650499207)) (.fork (leaf 66527500755017) (leaf 122610110881991))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 1089462195056333739222426124344)) (leaf 911196408632676376074215096368)) (.fork (leaf 4522423) (leaf 58384695))) (.fork (.fork (.fork (leaf 56367819) (leaf 4506057)) (leaf 57731273269289)) (.fork (leaf 935920755438411884356153589818) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4342041)) (leaf 140200686117039)) (.fork (leaf 31339638497305) (leaf 463107498759))) (.fork (.fork (leaf 55614063) (leaf 1168690358751333830316596461656)) (.fork (leaf 4522421) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 95118293082253)) (leaf 54494462076)) (.fork (leaf 54663675) (leaf 467805692693))) (.fork (.fork (.fork (leaf 42817151055) (leaf 65427854876743)) (leaf 131407143362735)) (.fork (leaf 437334549187) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 119311307448473)) (leaf 53332690018385)) (.fork (leaf 95115071037453) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4440523) (leaf 4309321)) (leaf 4407803)) (.fork (leaf 871577492225609516479488393248) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4440477)) (leaf 98416693764227)) (.fork (leaf 1242966761957119472988094644342) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 66524279119897)) (leaf 1143928535577245169356555534414)) (.fork (leaf 583) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 2163392811492445440261135065858036871672676356)) (leaf 822024830477183337389646970892)) (.fork (leaf 4489725) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 4489665)) (leaf 55827081)) (.fork (leaf 732911281978543928618877485064) (leaf 58384687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 990405230067978467210733617168)) (leaf 4587977)) (.fork (leaf 53205321) (leaf 4235779))) (.fork (.fork (.fork (leaf 54696447) (leaf 106115557138605)) (leaf 123709890928845)) (.fork (leaf 100617059360903) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4555237)) (leaf 4260161)) (.fork (leaf 66526426865689) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 106115288703129)) (leaf 812149115899509319876720771140)) (.fork (leaf 68727329169461) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4489645)) (leaf 56171187)) (.fork (leaf 57662313) (leaf 4325687))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 58384705)) (leaf 470758843163)) (.fork (leaf 55530505150469) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 577)) (leaf 66526426882133)) (.fork (leaf 4342091) (leaf 136905775554793))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4276563)) (.fork (leaf 66526426767385) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fde5a980950c092bfe57f8b5297eb155c5a94bf3805a2d4a5f8c9bf16a52fbe1a78b5297db20645a94beb83122d4a5f4c2ad16a52f9e5a9877716a92f965a9846116a92f8e5a980e716a92f865a981c516a92f7e5a9838516a92f765a9801116a92f6e5a986bb16a92f665a9835d16a92f5e5a9882516a92f565a987330c092f4e4918b5297a3183c5a94bcf85562d4a5e6c69b11292f2e34d83ba97931a6c2588374978f0efc5aa4bc593222d525e1c68316a92f061908b54977f2d54019829a977b2d5435b829a9777257c5aa4bb98c9a2d525dbc2ef16a92ed63e08b549767128c5aa4bb182422d525d7c89116a92eb62bb8b54975707d45aa4ba9876e2d525d3cb530d7e2d525d2cb5306c22d525d1c82916a92e865aa851916a52e7e5aa875116a52e765a9843916a92e6e5aa80c116a52e665aa896916a52e5e5aa865916a52e565aa82f716a52e4e5aa899716a52e465aa827905352e3e5aa8743053528de51b8b54971b2d541468b52971711145aa4b898cce2d525c3c30516a92e1634d81ce9707257432580d29703191428485550e4e094c436814d102e227c211807896b32d640914b7f8f760a9a5bec00f16f70dc42744b4b9696158c1744b778a1e25842bc898f16a12de644486650a422dd42bf843316f22d2c5898b6b0626110c17483650ac609fc095816116ed2de616d83a905d12dde30f8b6c96eb2c4c2dc8b6e96e71c7c0798b6c96e316e458a8b6f8f0a2db653283b096d72d1c4da8a8f151a09840bd86a716992da647f85ed05212d9e4968b6713de27c445584bd010a11aa5b3cb4510b203ac3be8085115627d425e4b659436143c4b0857916a2263c11f808515c212f25afc65103f62d8e3f8823f125a2d845b189f113ea2d7a5b1cb6305661c643f8831f047e25cc0428aaf09792d8e075846b10b22d144f788ab154e2aa425e89730c360c7c38c4b6193e627dc5afc9a9168a22ac5aec77d10b12d6e16d83a908652d66214835702161cac4d68597019e243c072885096af0fe425e4b5392522d4a5aac61716a71ca42074b5194322b7c4b94b4f883e2a2c39c4b4d883e2ccc39c4b4b929a2d264728b47936a0d025a2c69b0b212d0e355852e9683203c2974b3f830214ba59ec8e90a5d2cee2b5852e967308a42974b378a5e0a740d84b358a5e21240d84b338a5e0ddc0d84b318b161812597c20f0c092cb6376860496570f3c3024b2980ba1812593c9a10c092c964c4876496471fac3b24b2189a61d9258fc7710ec92c7622e876496371b2c3b24b198eca17e42274b178eca0a3c2274b158eca03342274b138eca25dc2274b118eca1f542274b0f8a5e072406c4b0d8a5e0e1c06c4b0b8a5e005406c4b098a5e274c06c4b078eca1dac1ba4b058eca115c1ba4b038eca03741ba4b018eca21341ba4aff927e181257ec3ab0c092bee302803905352be6302898105352bde302830b05352bd6302822705352bce302807305352bc61ba809f0ec92bbe1ba894b0ec92bb61ba86350ec92bae1ba82d90ec92ba61c580d895cf007406c4ae593b60362571c0d90422211a570c0d907a2211a56fc0d900be211a56ec0d91346211a56dc0d90ee60dd256cc0d908be0dd256bc0d901c60dd256ac0d910a60dd2569c6b90c092b461aa8604959f207c3024acd86ea143406c4acb86ea064406c4ac986ea23e406c4ac786ea178c06c4ac590ae0dd2561c54106e92b0600b8374957f27541ba4abd86c60dd255dc82d06e92ae61ba813300012ade1ba88a100012ad61ba858300012ace1ba820900012ac61ba86e500012abe1ba83c700012ab61ba805700012aae1ba899900012aa61ba868d00012a9e1ba832d00012a9644381b0954726140d84aa18ce606c254fc30f03612a7648c81b095370a840d84a998ed206c254bc45503612a560d889e70a5d2a4e0d886d30a5d2a461b781b0951f06c4149852e951b06c44bd852e951706c43ed852e9513101414d4a87811a0a6a542c62705352a0e161829a95031e5414d4a7f923e113a53ec60d089d29ee152844e94f31db42274a7788b2113a53ac0df089d29ce427844e94e314dc2274a6f834a113a536c5f7089d29ae3ad844e94d3113c454876494cf113c2c7876494cb113c206876494c706c4096884694c306c444e884694bf06c4101884694bb059c14d4a5b91a20a6a52cc5bd0535295e123829a94ab1c8414d4a5388020a6a528c9330535293e311829a949b0b0414d4a4b8f1a0a6a524c29b00ea1812523c6070535291614d829f0c09290e14d84510c09290614d85310c0928fe14d81b50c0928f614d89e50c0928ee14d86d10c0928e614d80d10c0928de215829a946b14744234a33833a211a518c5f1108d28be1428846945b10f44234a2b818a211a514c96d108d289e32f8846944b211c04580d89447211c49b80d89443211c3c980d8943f211c07e80d8943b211c2a880d89437211c1ca80d89433211c01480d8942f211c28180d8942b211c25c80009427211c09c800094230a6c18b8604941f230c14d4a0d846e0a6a505c3ed053528260008925108d281e0008613108d2816270800094070e340004a01804200024ffc00110fa0dd24fec0010aca0dd24fdc1e3000127e600087e106e927de00088b706e927d6000859d06e927ce00083e506e927c6000807106e927be000891506e9) (q (ReplayFast.packedGroup 6 0x308c4cd8abf0b09324e51b8c929aeb28dc0f68bb9044135ce5ea860b00f533be1748cef16e935c6541839301dd35be57f8c1d1075312e5b58c4b05d135b60f785aa9ad72ab463d81a69ad301ac5cf8804969f2cdc59a8b4784c22d1c6218b4e9acf304408e877f1001359664d88509ac730dc3434d6189560e0a6afc44b17c224426aecc1d177a28b451a85929aa330745de8d509ab71cbc2374d598f66182408a4d5780120a0c0948d5598762cac14489929aa730ec59582891325354642d8bb30b25353e6a28c5516d131a61be8c6916d1334e6158b07160232b44d58cd303d135366088a4f0ae605c26a5c8c10edd352613086369a8f2bfc2fa4d4596022c0c1054d4397f2119c59888809a8305cc4a24cbd86e2210a5bfc313198a084c0b782c70056177c4458b7f0e7a2de465e4d3f96662d6e20f8b5b05d134f61ea871b060d322e64588429a7733443ff4c6d983a2bfc63684f09a73307457f84ef051214944c98d379912002269acb7b13bd344660e8aff08ce3442586c8890afe2c342194d33872202ca586cb37161934c65e8889f0c552c365868a8b0e720ba46218d2f8752098416d4d2d978e27a2694c4fb1a5134ae24684171a5317444058b4e9a4f30941064cf994ca33e2692c7270201348e16e80071521348643085209a3f3404219857f11112db658a8c9f16d9347661589e89a37146c0dd4d1989aa1dba683cc3b1a0d345e5ba85209a0f19dc6834d15987a1cc2689c5c30f3208ba666cccd111134462788c6d98da17d2687c8510eea14aa686c0ab083e2d1c31b4d0b980a1abc6474d098e1e2fa2683c5d5159532c62e1847f0d6209b403c80af137a1c2440b886d11b632c40a6856d054610ec05d8cfe9a0b2dc42904d03891a1ce440584169a0313ec13082db07520ba2678c47319e216e2676cc470b7211cc1b2866508861484189886119da1c7a67fc4a915f6049264dc53b19352dde0d68b769987330c00f4b4b969617a2662ccc50515327e64f861e99fb0ba43db83a90e952d3627d8b4c99f7259c4e682e899f32c4c1d8888905d203cc4e6871f12ce1b8267bc2a719eb15c43864cf386e215b2551cc350d662a8c0ec4cf185d22224677c3a9199933b659a841f05d222242e886e1091a27344b34ceb902e108a664ccc90e1533a6275879895b730a456d4ce788ca171c0f94ce586e21982671c48d169b105c2e8880b16993386141863c991f2f546474cdf984a1baa66ac91d19a933761b88934988f311c1744cdb988e0ba266cc74b0f6d2c3658682e899af13ac23f4cd597aa303440a8c8e99a71eac37b4cb58d6232d2668c28312dd333e370871e999b10cc2bf4c7198e2243a665cbf9110133263d5857c96ab30645aa4b5392e226925aac3f50e2a2d540978b52998f30b40f24cc593ba330e15d8c9f82c2327c5a5827e996302bc40b8cb110d93306358873c997f10a41ab82d1195732ac2e44cbd8d620f4c65dc5c308fd32e66458660996f2dbc41b803e996b09b403c4b4987522d240554cb392021f2a658c5c311b611fc0a686b1195a09b41518078995f146c3494cad93062f9c3384cab80d2214409f87750a56111a654c447027e01a2653c39102c52c3659a841f16b722245a38b5b0afd2b6e56d8b07161a06da652c0f3120d328e39580cf0b2e26b2650c7850a41327e0958888991f01ec4cd8c8f0e15327661d846e993717f45bbc979043e1a842088b76993326a44554c97829a01e446d8423192b21b440b4c93935e29dc2cc4c918a222ec42cc4c8f8f560bf2646cc590d89322e1b8889a991312ac0944c8795a206aa642c257190721440de8775108131ee63d89ef115611ac5b284850e5626b42cb80cf121e03944284c8195260f9a565c85d14820ada563cbd5162a2c4c1b486c505f625ac3e8856717922b1c5658afc98ff282c608833b18fb05c4514825498f72d1442c80eb16ca121439589ad0b2e033c48780e510a131e65af897298ef2f4c0e64c758e5621444d680e50b2e243c0674c73954e12f2638c0e510a131be61582a3113e2f440a44c6d86fa04f44564b57987617cc4c94b6193f22d5c5b04c6b955a2acc5b34c699202070a633cad11662119c3e34c5d95a22c14580890d18ba2262632c7ab12c5318e0e6885f12d61bdc2784c618722104a62fc90106f931764b187ab13c5316e28d853898b31eac0f44c578dee22b44b5890110be0df40e68bdf0be931563308371001d314e1c184ab001131464b0857896bf263c11f4b778aba2ddc43a819316bd2dde5bb81a7047e313e5558ab116cd2dbe2dc8b6e989b107c1748b4718970b6c1d44c4998861ce2623c26105b60ea4219857f1111311624685d1083d310e4da86a6968f2d1c0bd4b49969202825b1c89716c5310634d88de987f18c41654c3d8f3a120261dc10710e130e62ad81da986f0e840184c3593861ad2619c353103930c6285818c985f23dc2f04c2d84e21d02615c425016930a64ae864a984f128408f4c25876a011a611c98d0cf9308618c87ec983f135c0aa4c1d918a16b260dc23b0e2530661f98080982f14f40e34c1593a21af2609c35f104d304647f85ec981f0a043a74c0d8a2a2d4a605c19916a5302647e8b52980f179c5a94c0584fa2d4a601c74916a5300634d85a297ff1a6c1164bfd8d361c125fdc69b07d12fe65a9840b0c09) (ReplayFast.packedGroup 6 0x1b5c1b9897f028e08944448b4705b633bc2908971134a1c9c4368817015e07bc46085ab08460d3412980610c6e2c4c5b986e11672167c17d820107b60eb432986cd155a27bc5b28c6b047e2adc559876f1b3a2ae46b581ef11821dbc2d58cf9091a22245898b730dc22ab44f78b6518d608fc55b8ab31886174420f8851034e121465f81231afa2d444c784a519fa36bc0138dbc9b5f33e42468c430ba2107c5de8daf0ef236ec54487089b5f33e42468c430ba2107c5838b011b5e2a246db8a9d086e05346dc8cad015630bc5da8d8a99fb310c2e8841f05d20ea43a58bbd160e2c043db81d5150636ec67e8a9d18ee10dc0a68db9195a02ac61783c5176a13d44ac807898ef2c145808cff0e11367639c82e910a20ea43a581a7090a32fc0918d7d16a2263c2528d9d10a22ae46b588c10ede20440c28dbd0f6d36766ce8cc89b672ab44f78b65157212140d34d63978a0afc27a4dbd815636f45748d9d10e6293461d8bbd0b2611b4334890d146e26bc15e8d629b7b36e46ce8dbd185e0be43fd875d099e216c5c4883905c536f661a84f09b7730c40748c81178e0532694cd29082d36d65fb8ae31672167c17d836911122ae46b5870d00861914284855501261a546d683130606241c67c848d168e18dc16d8cef0a4225c44d2872710da205c05781ef118220dc01f8db51b7630c42d58417155a27bc5b28c6b047e36f455c80af03de16ac55689ef16ca31ac11f84fb188625fc489873910a2069c2428cbf16a2263c2528db29b7b174420f8a8b0e7221444058775044a25fc0d38485197e1cac4d68b510b2e263c06784a5108236f460e8db112122fc43238bf30eba06f405580ed0a4602246c04dbd90a22efc3b782b5149a36740334db38c2a36cc6d88bf117e61d7405580ed01120e7a6d9cab91ad602bc0f788c10ede2ef415a84831b3a1bd26d8cc1d0be936ee6dd854f137636c26ddc41f0ba2310c39c88ed068e36c63b780ab17e617d26dacdb5157235ac38680430c8a14242aa80930d2a2b8c6d68313060622245a382db19de20dc01f852112e22694393886d102e02bc0f788c1120e33e431b8b390b3e0bec1b48bf71b622ae46b581ef118233e42468bf71886174420f854f13761dbc0558bf30be936c639c88ed068e02ac3b78bf30be936d655c8d6b0e1a010c32285090aaa024c34a8ae31b5a0c4c1818889168e0b6c6778837007e14844b889a50e4e21b440b80af069a094c4838cf9091a2ce42cf82fb075a194c2a38db51b5e36c46dd8ab903de16ac67c848d17ee288c635823f156e2acc545841f0ba213ec48981a7197e048c6be861516a236cc4c78669094a2b3c0e68dbd142e31da6decbcf029a1d7407680f5073d36ee39c8c431b6e1744544841e9b6b2ae46b5870d00861914284855501261a545718dad06260c0c4448b4705b633bc41b803f0a4225c44d2872710da205c057834d04a6241c67c848d16262dcc3708b390b3e0bec1d686530a8e2c145808db5157235ac38680430c8a2b8c6d6831311122d1c16d8cef0a4225c44d2872710da0d3459c859f05f6194c5828b011b6233fc3844db599fa1ce46da8cff0e1135fe5828b011afd33f66218db70ba2107c5418cfc9b732c1c580814d17a6301c2654db7882e2c1c5808c431016174436b841f177e32045d38bc7029a2f4c2654db583de16ac67c848d11122c4c5b986e117ee288c635823f15722adc5598a8b083e0ba42e883a909f61d2c48987b70b9e069c65f81231afa18545a88db30ab200bc4c78669014e129456781cd179e1d726d9c77f11c600ba6d8cab91ad61c3402186450a121554049869515c636b4189830311122d1c16d8cef106e00fc2908971134a1c9c4368817015e07bc2d58253120e33e42468b390b3e0bec1d6854717ee288c6358b0716022adc55986570fea12b420f814d0ba232b45e984fb188630bc4898739034e32fc0918d7d0c2a27043bf81cd159e19a26d7cb0516021c245698b2b03f936b655c8a8d083e35ac38680430c8a14242aa80930d2a2a3c39c8dad1886241c2e8848d19f136b65718303143a0c4a6d5cb051606309c2af4da998562c1c5808131180e1f926d3c61106d9311e5478a8d188d369660c88c699b730541284cc9977a0424526821a9ae735cc66483229b1730fc27a8a730d4535ee1e5846e96df2ae41538b6f02362a34547873d1af62dc46c587391886336a6bdcd7b0d612dde0728b769b472b4459581ab0646368665981c29ab7261c6ad4d9f8e4a2f7c49e4d9d8e5626b42cb80cf121e03944608bb10edd366e4c785b09b3335cc38587ab0c160bf455f4d97929e1c0c5234d9580ca0f5c4d48c409b27130c20c87d3043628ac0334d91810e363e2cd84c29b1b130c2cd87d29b1734fc5b84d898e4e21b26c3ca3704412d265a482e89b0b1a6c0fc4c95815e1c9c64a4d83984e2c0c58282d29b03125c5ce86409aff2cac3e34d7d8092136c0ae8b61077a25ca5bac5b908e60d94064821302de0b1c01585df11161eec39e82a70d622dd46bdc47f0a42170c33283d293df03ac2358859115627bc5a24c47988e35e669f8c4896df2ae458a8b6d054e0d9408d873d0d6211fc2e183d30cca110c2908313161a2dba6bbc71b07a92d362b8823496d7123452f8a61151a2a3c5b58b4d0c6e0a640558bc5036532a665485c8957f))) (q (q (ReplayFast.packedGroup 6 0x19b2782c0cb030d3c0e0658214952325044258a90990325042668c809e0325041204eff9282050a77ec9410cd53bee4a083089df314d411c8be89def14d43d48afc9deb14d40cd8bc89de714d413a4ef18a6a23d2777c391004a375a776c3910b3e2ce24fec3910ef627f2775c39109f13ba61c8818e9dcf0e444814ee5872212ea771c391084138b631f85a51c5937b631f83251bd93b8631f89509dbf18fc1ad4edd8c7e229276dc63f0ec13b6631f84d89daf18fc2a64ed58b420de45484ba38b42004c5d149fb8b4218e44fd4ed38b4208ac6404b858b42218c5c24ed18b42273a767c5a10ecd3b362d082949d9716843424ec98b4204da763c5a112413b163ae827705e13b0e3ae842909492d8e3ae896116c5366e4b98669077a0572639c9730cd2366c6394ec18f5622e459c4ebf8f56003458d4ebd8f56249c5f44ebb8f56159c57e4eb98f5619745e44eb78f561fba75ac7ab08a53ace3d5819e9d631eac33a4de584ce3792757c9ed1bc93ab63f38c809d5722ec6404ea982963202753c6d719013a962998a909d470c447164a47898e291a512c01914493a8645a8a249d3f013c6f64e9d87c637b274dc78717093a660378b849d2f11e46eb4e95861a2ce2749c4c916713a461f78be89d1f21fc57e4e8d902e02ba745c10b06ad3a26214812296bb136c5ae4e8791922d761fc8b5c98573044330843b001e14a26a7cc231a9d344661a8d1099a730d46694d63986a13c262ecc1118b937165e28dc49ab330546ac4c3f987e358a63ecc1118f935c661d8d709a6330546984d2d985634b2616cc2d09213a1661685689d0730ac0014e819876264a73fcc3b0dbd39f661d86869cf730ec1e04e79986a0cda613cc2705a539de61384869ceb309c3d14e73984e21da738cc1512ad39be61b847c9cdb30444864e6b982217ea734cc11107d399e52488a69ccb30dc3144e63986e0b12730cc2f09c9397e61788ce9cbb30bc1224e5b985e059272ccc111001395e60c888e9cab30642ba4e53982a1eca728cc3f09e9393e61584ca9c9b2fdc0e64e4b98561f92724cc2b0291391e61a869e9c8b30d44014e43982a1022720cc15012138fe61a84f09c7b30d44d54e3b985a03e271ccc23079138de611820a9c6b308c02c4e33982a18aa718cc230b0927f64fe84689c5f30fc4d84e2d94d21c1a715caf1017d38a660c823c9c4f30640ab4e25987e1802711cc3f01a9388661785ee9c3f30d44e04e1d982a045270dcc1505c5386661a81d89c2f30d42ac4e15986a0e7a709cc2b0365384661f83389c1f30fc3514e0d9846023a705cc23080d3826611893a9c0f308c1264e05974e208a701cc270861380661d80ee9bff30ec2a24dfd986a1aca6fdcc35005d37e660882549bef308c2df4df598461c8a6f9cc3b0f0137c6533883c9bdf304446e4ded93fa1fda512ca25105d37ae60884ec9bd330442e24de7982205c26f2ca950f61378e61380bc9bc3309c3a34ddf97aa01ea6eecc230dcd376e61d804c9bb330440d54dd7952a26e26e1cbbd1b8536c657f8db0999330746644dd594aa324a5b5cc2b16d535166118d449a8f30746a34d07865e341a656cc2b1959357e61f8d5e9b3f30546cf4b85971e2e12640cbbf190135a661f8d689b0330546c04acb98762b2a63fca5d18fd35d652585111ae92dce5b983d69ba72bfc5f88db09ba330ec1914dcf986e26ba6e6ca37176e26ba670c14d11b621b26a1ca93160a2c046338d4319c210b26e5c4ab0b9537261cc8bca9b8f242c1fe4dc59856242c23b89e89b87307403382590b25370661b87969b532f446d44dbf98321efa63bcad116d1362e60c849c9b73277c57f8db096e32cac44c4b6d96da0d9433284430a420c4c5868b70953b277c6dbc3710e7d36ee1ce826c9b7b21cc5268d509b5f1de467f49ef899e21b4377872699332b7c5708b691a9e1b344facbc907221f426b9c81518762cbc5338c091ae531ce30d82b308d631cc4fa89f1193131ce63989ee9a831d7c3eb83dd1a8133f60158aa7858e2d3e0b78cf18426331666280c906ca33c416d8b4f08e62a9c2dc4c9b993621425a8c365088535f634a8cbf812627fe2aa8b7f8a1235963228b5f96be0fac6b24b7582a62d965b28b75188e2dfa553cc4706252d965868b7496bf010c38683b316bd31ee63d870d0ae22adc1534cf599ea2aa45b24c7b99ea2aa463d4cf5956a069a5afcd6b054d2ace5598cf516bd2ace55982a6968b2d145538b6593de12145b24b5f968a2a9c63d4b459562069a5aecb5d1689310e6218b5f13fe27c46ce4c4393f22dcc4b94d9d93522d9a6b5cab91ad52dce5b98d9d01b2235c1ba4d9d9b3a211c40980d89b3b0004478837496e72dcc6ce80010bb20dd26cec847069603625b9c0d902d60dd26dacc19059a231a694c5d704c61f6467cca4b146e23ec5d585989b5b30dc17c87cf0f2d33be61f829696c331ac11f8ab715661a044c788c916c225ca5a3c889168e0b6c6778521157235ac38680430c8a14242aa80930d2a2b8c59c859f05f636b41898303120e33e42468971134a1c9c4368817015e34a46da814703de16ac42887751b661cac4d68597019e210460e836917ee36c44848ba504ae06f451b8a4b11f616626dacdb5157235ac38680430c8a14242aa80930d2a2b8c6d683130606241c67c848d1a52) (ReplayFast.packedGroup 6 0x311c6824fd39d1a36241e98dbb197633846898f41196a242c0ef82311be93f666c48d251aca077c6754eab87b6391257ccae715ba2cec57c8b0915e22bac5558b1517e636c436289df1a363adc7608ebd1e1a2dec6db8c0709de3f547558b3b16122fcc6d886c51d8213bc4ef8db70ef23f646238ccd1a02051c3378fd31fb233346808b2b16962fcc59d8b091b621b147608af115ce2be45758ebd174e29246188fd11a7d3f4e7e68fd29d573e4458782891d560be47218f7303ee21ec74b4eab97e62cec5738add17ee2b8c5788aeb15da2bbc5558b150ef23aac5f98b3b15f62b8c5558b150ef236c400486c51ac2322478d8e671d820a246e44eab9b6200243628d1b19123c7478f8e671d823af414484ef0b762b244498e7d0dfe3a5a7ecc77916562cec5848bf31b621b1476084ef13be36dc7568fbb1a0a3f047ec8b091d5a3eec67d8d0517e62cec6d886c51d82277c6db84ef1d56051c3378d05143a3f4a755cb3b16122fcc6d886c51d8213bc5788ae715f22bac75e8ba713be36dc5248c3109f6287462283931d523aac79b8f2d1fa53f6666c8d011896051c3378fd29faf02647364fd595e22bb40878d8a9fa30e4c7534fd395722d4c6c48e8d19ee2bc45768fd3187a21ec0878cbf16ee06e43cf8fd09fa7362c67c8b769fa323ec5aa4d2b89f634aa6e4cb691b9239f27e7cfc501da3b0a7e6cb151f9729945bf4fc99d0634b42248c289f8f3334680814719f13f167458fc398e2328a7d3caab18863e9c4f989f71ea13f0658a85b91f7f29945a84fbd9a7e33340138b489f772c546524ead943a35f2652cccf19493c264bf84fb1e1231146a4802717823ab27dcc00f16f61b347718bcf15ba3e9666d8fa51f6132965328ca49f433e8467d4fb79e823ed64ce8d5a9f67303403b853f1c913ec65e78e329f5f2d847d38ebe9f5b33646978aaf955e3132655c5ab19553eae5478a8d1f5335246868aaf966631227d3cab51f4d31ce6398aaf0cd21a040ae4aaf95522abc5b34fa798f2313a7d2c95b1ee53e8e0af8a4511993e865478a8d09f6338a7cfcae115be31e46ce4f9d95a22da2631ca2317ee318a5aec065097a22ac4b9866904ee1f1436c8b5c991f299c6118c8e98af307457f8c56988326a40328c409f3716cc6088a591aa234f44004d99965e299c6cc4c6d986a31b2685cc2314ce342a66aca67164e3352743c065097a22ac4b983bd1d0d3e6603284bd115619a40248b5c9f2f2ef460e83a30b25356e61d8a851ab534e661d8d3896af2ca45ab4ccb952604f44a98cca9c0b04f41d38e049ccf12ac1808e669f2b0dc44e58e049c9b288c29a82b91c9938ae1c884351c5537c65c9863f00a61a225c8cb910b421b1c6f84f9395261eac2498cca9f231eac25b8e669f1f1eac3a68e2a9f1b288c3d5885f1c993e2e5c881af1be13e265c982050d113e1e54982df19953e1654980a319953e0e549863d19953e060f08e049eff198c7334f7d8bd638aa7bdca230a8e39327bcca230f0639327bbca2301e239327baca2308e2393261fcbbb187d324651b8a5319212b5e56b8c1305d53dce56b8c1302313dc661e825e9edf30f40bc4f6d946e0f7a7b5ca370df53da66198b0b016d337e60f80e094c7298c66f4d2794c6349a52fca5f1862145a7b3cbbd183a1bd27b2cbbd183a019a7b1cbbd183a0f627b0ca37135d3d7e51b85989ebb2ef460e821a9eb72ef460e85929eb3307457f85249eaf307457f89089eab306c10b4f5398662c2c1394ac9981e2b242794c879822321a587cc3116120562612cb05184a2c3c3aa4a15960a30945878286985330a450a897c9ea3019425e88ab0d023a1a5c1ca1517052ff660f8b0117f9300660f8b0118012fee60f8b0117f52ffe60f8b0117fd3d3e5d387c903fd377e533813d117e377a7a6ca67095616a46ef4f4b94ce0dc41198dde9e93299c3d5870b1bbd3d1e53381511bbd2dd642881bd16ea18443674b7790a22ddc0de4da790a22dd46d34d419a82069a7a2c1a705a20d5a5a6c1a7090a143a697cd2f05d12d461d8803f0f0a20da64fc3b10626327c5a84b7f876200fc64f86c2994332841d84ca5994a0ec265fc313099e32fc4b8806099870c4c01f8cc3088533c6189847316a12d4e5a983129afb35f4181831299d305341178cf119d127fe4ff82530299335e0a68cf119ad2d3e5a7862d045d34961178d2516fd33f6153807919fa23cc08d4c9b854e1dbc5a68c9a99830a9c660811a9a9335240554cc5998a16342674dbb8dde133a553c70900f22a9c6dd4f438e1201e45af89bd08453d0638489bd015d35966b2834d0e1133ae03c8ceb16bd2d2e44487b7169615fa667cccf11113cfe01f84730d85346601f8861106d2d965b28d189e7b1c6c1fd4f3b8e36012a79cc71b133d3cde38d87d89e6b166c1114f338b362652798c59b0bfd3cbe2cd86909e5b166c18d4f2b8b3609a26ebc13d01ee375a59cc13d0fc62ce2684c13d1a112bf609e848f15f93ca609e89ea963712ac0e08b1a9e4f12ac0888afc979312ac3a98bc89e4b12ac2e04f23895620c2790c4ab00753c7e25583269e3b12ac37c4f1b8956109a78cc4ab08593c5e1b8838116352fa61b8807d17d13c561b880c317913c4e1b8833c9e230dc41274f0f86e220aa786c37104d53c2e1b880b89e13032c4ba4f078196)) (q (ReplayFast.packedGroup 6 0x36f43e98f9b1e56427a85dcb2b200d42e62568d1ca1632b8c85850b7943a2b8c5a950b59ad6352c50e81ef1d1a36245718b52a11f35048478d0ea1672ae47448f4515c632a4858ca1d212142be5db8e1ca15b2ee47b050ab9eb22cc40048f1903f92a7654e8e54a1532e8470d50a39b12345c6668d01122634bc5868b792145429e50d8a19044a369c4e38ab7155a42945ae901f970e283c80f50a583463602851d0a30c2a118c6248dbb1a7e1a2c32b8b49137637f2851cd17199a34044898b0d16f20f4c6978e191c3e195c2568d3f19c231242c088ed169142862598dd0a13f3604505909d8346086284dceb9195142661e284e7095e33846dd8b49171220e45dd8e1aa12f312432b8d3ea12b362468b8ccd1a0225fc1128b0d16f20f4c6978da7138e12bc27383c5169236ec6708bb51b8629646358ec5212720e45c48e1a9b872ed46e18f651892009c69f509196a6343c847cd89211e16aa584c66507a632ec7468d8916a635047df88e3128e1a945848d12a11f3a340f7508d99663a02841cb0316022ab4841508b8ca6318473a4b0b98ca1bda584d023194a2c0c5828b09161641848358cd90ca617cc6308c26a10709ec84180baa1133394718502995c62de41e98b071602362467090291b75421e1cc8e30a10b05dc66c50839de633945e68e36a1032c145808cff1ac941fe3808a59141a047472c507d973a3a6283dc893168d41ae5828b0120d541e64bf8b6115723d146de8ec2a0ef40147b24d41988e2c345a94da79572369c6a0507596a63622839c5f31ced41c6280839310d23ea26f5c6e91c0137a66f48a3f1bd52cd68118ca51a023e846668d0f1a2e16ac0f78e8d1b122d4c59a8b371a5541be5428c9ca0db354c7a0506b99fe3d02834cbc71d4d419e5448ea6a0cb2edc0a38a4b1925418e5c38218a0c32cdc59a8d2f20ba313282fcd0d1a9241765458c48a0b7292c6e65057949a21cc7b150599892311282acd6b16c22ae450e8f451d86415450e8b7907a632ec6178d6b01ea24c4044905920ae32d40f78a4d1a9541668118ca51ad62c1c58090591ad63334680897f20b63334680814716f20f4c65d8b03160e2c047468cb519c232b44428cd11c6230dc6e6505b83de36f46a550599a2e2d4c817900319f636246568e8d110a07bc6688d4b1766413c8288c371b9941567df9035199a2d4c6808d8912fe3a340f78dbd1a95415e5bc83d31ad62c1c58090571a2e33345a4905520a20bf462c8cad19c23a340f78a4d1a95415e50e8d6b16a6362474681ef149a352a82ac39914ae2d2a829cb0516022cac3e3505196062c04718504f828e363c82487d31ec9413654286e91939412e08e8de8a08f408c6528cfb14b2411c08e887320923d8c1838d771bd1412627d854f068e338a823c70114b204746f450439a2e410c6665045992a25fc5268ae310e6343c7b185ab03de3a346c48b531a2e40d466690438a9e0d1c6bc8d2ea0832b8c5bc83d3197607bc7a08a0d1c5532565718d01199a343c68b85ab16a632540f7503f9436286455b8aad18fe3a1c0f88de8a07b2c145808b2b0f8d31ae55b8c6b155a40ee6cd89f313ee27e47cc503980163f6a81bcf451a1e32a2814d029195940d65898fcaa0672ae46358da71a82271c7628ab71432366c6668d010e0240cc51f811d1bd135166688f1b155a2f346a25033999a34043808e2aa0632b8c5b08ab91a2e3efc8188a1d185e2c045838cad15c62d8455c8b531b123a340f785ab1a1e32a47a28e891d8626dc0448cbf205231ac50c8ab71b36408c6528cfb1a9213ec380902aa06340bc07a8a1d1d862d4c7a28d8919523a346b68d0ea05f27fc816ca1d16a540a66039028a057293c08e8de89c57293c08e8deea0530eb40898f2919e612545fb8ab717e640a416b887b168e3e1c57b8e2aa0532fcc6774fbf8b72408c5898fbea04f295c20e8dfea04b2d8455c8ca91e8a295c20e8dcd1d85408e50e8d7ca0432c1c5808c0b1c9d407e2938e989c573be45c98e2aa03b3e344f18e68994b2c4c652501b94ca328271dcb07160638ea80ccd3f0b71405e62385b8a02b2724713501389de3d62808cae115be2f227cfcec31f3d3ed62dc8ccd1a0221145938b4b14a23ed2807cba517e22fb475c8b75149a0e8c7ae500d9cfa2d2a75ccb651a1d33d65a08e78968b36cc5a28cf51d71322e7118c8b1ba1383e5e28e0ea01719945328c9f19422c342dc500986e621147ee8677150635a469f82f31891401e2f98e80a00b20440ea8d78a00733ac6c48ae316a5400650589d918f93fe668e8e831ff211241948edb18513fe668e8e830892397264bcb7b1eed2d7e5af800b0a4e325a5c0cb8116bd3fc65598cf71436326c7f88fdf18f631e46ce8a0b08da21cc08e8f631ff20c1a7ffcbb11ebd3ff667d8cce9ff73624692811719d53fe66bb8e589fef2f1c7e44ff599c233aa7f9c6151c293fae5d98e1c9fe331ec7f8813b060e3cdc6bb8fea9fe321cc2368f629fdf396439a8fed97623d7a7f5cc71194631445a6846d1762047472c8a1915562d6476b8a1b1476282c7438873074a074c5388d869fd306547af4fe795a63e327f2ccbb1d1a3d047f18fdb19c13f8e65d8e8d1e82002c6704fe1832a3a727efc9f313ee26a47a84d7d95c635f27eec99d0cee37ca7edca0f17163a625b6c66516da) (ReplayFast.packedGroup 6 0x36a462490f319c142566358a0d14ba05dc6fc5077a1de40d486690ed1a2e33345868b7907a6343c2d581ef1d1a436c680897f1b4e271c6358ec5201e415c75c90f121d140fe68b8b0d16f20f4c65d8d0f0b5607bc7a08b0516022b4c3bc903f19fe09ec68d8e4d17be345c6668d0112fe34bc86b8b4b20ee36c475c503f9b4e271c6c28ec518d6293c68b8b0d16f20f4c65d8d0f0b5607bc7a0877915a63a346668d010e022c1458090d7169640fc65a902919fe30bc13d90951a36393475c8bdf1b6143f617c8b48997332e471850fb9a36393487ccbdf1b6140fe19d903e9b0b345c5868b7907a632ec68785ab03de3d043bc8ad3160a2c045e78f751e3236ba6a2cd450b2a361284cca0d04ba37e2853cd17182a343c2d581ef1d1a36245868b7907a632ec6668d0112fe08946de8eb9214e32d484c90e4a05335142ca8e3ea0ef296c83b5099985e4262872cd4521c9429e68b8b0d16f20f4c6668d01214e30bc3c5838f07fe33845a48bd301d240a287bc5d50d5a35e287acd17199a34044228e0114e237fa879cd3f086e3a9a878cbcf1ba61b147c68afb1a3613041b48ee90012322456e8d631cf234e4740832b0be63da286dcd0118620ac40748c4d19c22a2483450efa06a43348768d171a1e16ac0f78ccd1a5e369c4e38c6b1d8a2f3c8778bcf21a2369c50d8a191a2e343c2d581ef1d1a36245868b7907a632ec6668d0101ae271c55b8aad21b6293468b8ccd1a0225fc4398bb11eb5436e75c8dd3001232246b18c2f0f9e0cac1038cb51b7633844858fe521b62d740ef84d11a26382c2f98c371cf943be5a590051d7243a456987791f1a1b146e950ed941a345c6668d010e024352875cf5b1736291a874cd171696286c50c8e8d1b122c345bc83d31976374c68d84c121d230bc3e7832b040e32d46dd8ce10e5e438a874cda7143628647468d89199a34043b18b0d16f20f4c4e38ab7155a38fc72282b101d230cc7f28b4716ba224c0fb82ed1a2636ec43c86e90cf2380a871c90b21b543465698779207a439e78c8f74a1b7333468080d7161a2de41e98da7138e2adc5568fe51c0e13445ae4d639ba6346c26089df16f6002478f8f1d17e2369c56e8a1b14322f3c7468d89161a2de41e98ccd1a02271c55b8aad1ac6390c72282b101d2304c5a38fe5051213bc69c889303ee2d7457a8d13159236ec17685bb0cf2305c74e50cf8462242c70350d990f636ea866cd17161a2de41e98cbb199a34044bf87011ad62ae45828b0119523d147448c6b219a436482b8a4f023a433c60a902b213e30bc86d8b4b0676439c3bc8cff04f631948418d1b0dee32d487190d0a1cf35ac7a08f4303de35148728d4aa19f2ae46548f451d1231ac68b90cd21b23334680897f16c2415c5828b011d862f3c8678ab919523d147448c6b149e286c50c8d17161a2de41e98cbb199a34040a387011ad6435c7a081ef1a96374c5f8800913be3c6c6688b7b210e2d2486a8bb9141641e47af50cf9696433c56987791c9a09ec6d750e580121654871ce3f21c33d5c15890df89de2d1a83cc195043143366548ab91e8a3a246358d17199a34040a38701219a305483c90d92056293c08e909f21b62d2c1c4905aa19b32a455c8b611e8a3a246358d17199a34bc5828b011d862f3c86690df157232a47a28e8918d643345b08ec320a62ae46548f451d1231ac08e8a4f1436286468b8b0d16f20f4c65d8ccd1a02051c3808d6b1e8207bc8708d17199a34044bf887317623d6a870cd4b1ba62fc400489df1e3633445bd8e59141608640ca8f6b210e3d7c2e68b48a1bf2d2c80290cf15a61de4726827b1b5d2c2e5858e3ea1b72c345bc83d31976333468081471b66328c6b590d71e8207bc2d58d4b21b643767ab8cf91909436e6b28c2f182a32ec0048d1b1a8a13047a18e3f0f1603a467050d9999a34043808a0d21a9435e3bc8ad3165640f413d87451c9a32cc5f38d5319962d1a86aca4f21a7047472c50d183de352a867cb0d16f20f4c65d8d6b1e8235940f78d4b1ba6346c26090cf0676026c7a18d130f9e3612867ca4f199a3404380904a9b0b391471f889305622d1a843cb0316022ab417c8fb1210e3612866cd17141a33346808701149e047472c505396c22ae47a28ec3179e2b4c3bc8e4d04f6414a865c501072635e283bcbb320ed4276571902c946313dc70f8a311b0142be50d8a19215e36045c3909ca153286c50c8225214a407c10c4fada04632941a387910a9e3eb2830d0612121290650d8a19214a08645c38fea9ecf3d14761502da05a349251ad0b1195143265b08ab91e8a3b0c5d98a1d219228d47b28f671c3e29042418a2f020a18bc3cd8d231e56195c8548c80a19304ec77e862f1c3e37f430a90c78cae348a839cb03160a02648394a3596c22ae47a28ec3146a2ecc7b350c595a22c145808b70a1870abc3748e1f1ae214046bc50979c3e37f430a9096a183423447050bf949e408c6528b6115723d1485b8ec3023a36246b290810e8a32cc84f8d01199a3efc4a386a51a4a336459585f31d01427e50d8a190e02089484f8e58a157408c6528db319462d8455c8b0516023d1485b902b1d86362438080631e063a346b284fb1e56025c6c081ef1462148c2d58e191c3e320c6428cfb15362fac8558c44a17b2d8455c8f451d86286450d811d10e6)))) (q (q (q (ReplayFast.packedGroup 6 0x2fcc6d886c51d6e002464490cd186a333468081471b4e271c5498b47051244846358b0f1a7239f457d8c371f1a2f3c82d8ec49c972c1c5808bd3180e392a890d0cd1a2e33346808701141a293c4718df8a08b433461a8d17188e411288fd0cd1a2e3334680870115723d147448c6b141a238c71550f797823a9a887cbc1221d3d9e6548f66a22b345c6668d2f21ee445288ecc5b09812c2e5828b01161633fa6e1ca4d1b85433651190cca21736a45a44e67917a0862655c1ef19563d12884cf4519c232a47468d6d9ada343a7e9ccf919053e8e4568b291806332a81fc2f502ea345c58685f316ae360c4498e94a19b433481a903f219a40d47d18fd3206a435c8844fd399ce345c5a58a851a1e16ac0f78e8d161a2de41e98cbb199a34044228d2f1f6e294465a8fd31d72399c1e284af19c22d248888d3f189217547ee4e679a2e2d2c5678bf7161a2de41e98ccd162643cc15890db168e313435684ef16923d5c5f9800913be346c6b08e67197a1304736910b1c8940fe5678d17161a2de41e98cbb160a2c0481f8b4b223a343c2d58fd303de3ae488b8f40a23b345c81f8b4b159e2b746668d0112fe08946978b611b66328c55c8b05160232a47a28df7223a1de46d7827b0ca6319462d8ef11c9a43ec77486f71cda2f7c5c68bd9179e2d9471f8e79013211d42a48ec3185e11ec7b48b3f1ab2362c5d68c82a23b345c6668d2f1a0225fc81f8b4b15722d846548df71e8a2c345bc83d31976051c6b58f411aca07bc6a5911d223e30bc6b28d89161a2de46668d01044a2d8417c87fb1d8636ec41c8d80a23f2d2488f8a510f9e3d0c4ac90aca23f4404761511d9a2e2d2c5678bf7161a2de41e98ccd1a022c4c8798c31056203a45a38c4d19c213bc5418bc71eae3a9c00489df1a361ab46b08e67197a13045a48e6d1c8a2fcc885511b95f63a0288cca4d17623fb40528f5aa22f1de46d790efa1f609ea81fcd17161a2de41e98cbb199a34041128b611ad62ae486b8f411aca07bc2d58d0f19523d1481f90ef1a963b0c88b8c2f215d445e5678d17199a34041128b0d16f20f4c87980e919c242245c48b4917760afc70e508996062c047858bf3073242246dc5115950a345c6668d01108a29447ee511392860fc47575111978a2a1421b910f8d5a3a9a885c343167e3c9c5f28cee9fa7345c6668d0112fe37dc697510d98c638fc5f3821d197a33ba884d035219a345c7d18d0f0b5607bc7468acf161a2de41e98cbb199a340406b90771a26442475c910d185e3f4c15880e9168e338414484ef1eae00246b08c8916d239f43478c37221544367468d17161a2de41e98acf20ee344c0588a1b143236246668d0121e60ac40748b4709de3d5c68d84c11c8a07dc7f28dbb043219e41bd8fe0a21732d40ef890b1c113f4e5678add21f6315c4e282f51cf211ec7b4828909de39f47ab8c3700121b146b08f8d16d22f4c3478fd2a213345c6668d0112fe29344398bb11eb5441e73e9105857a39b2880cd17199a34040a3803d20b53e8e7d190cd22022d8455c8ca91e8a43b476151019a2e2d2c5428acf206a33346808845160a2c045e791010ef2318c72682f904f62d246338c4d0d5a2f0475381cb14ae4412880cd1716962f3c5678bf7199a34044bf81471a5e36cc6518d6b162637dc88081ef0b56352c5f88dd300121b144ef8d1b1ac23e346db84c116d239b41588475068615245a38e671e4e33e45eb8c831b7e362c0eb9102a20b02a46ff5103967e3912880cacf1a2e2c345bc83d319762ae45568fb7196a1f3c87fc31d19313ede68b8b4b14a22c345bc83d31976333468088451f6d429e4228147193a09947b54df7a00a415a7d1d0ed206a433455c8ca91e8a2b3c68b8b0d16f20f4c65d8b6120a63b0c81f909921de07bc7468cb51a2e2c345bc83d3159e40d483b8d13016236246668d010ec6035c0ef8fa3185e0cac1038dbb19c201fc118890b1c0629c46fb4fa39a2e2c345bc83d3159e40d483b8d1303be02c46c48bcf143628646668d01089a035c6318c31056203a486d8b47189a3384544890b07fa283c10c88bd1f4611dc8534fa3952a30ec81a8d17199a2d243128bf504963b744858ccd1a0211345868b791f46298c45e90ff195e390c6098fe0a1ff130417a8e45186607dc87f817f1b7543fe6668d0101ae1d8c6fb8e03186e30e4482900ca1e7315c71f4f0b955a2fcc6d88db900123c2c6b08bcb16d143b668b8ccd1a02051c5db8a4b192542565e980e918c543be5679099179e345c6668d01028e36cc6518d6b162e2c4c2d58d4b17e2374c00486c513be35846448f251f1a36dc65e8e6d056211d415e8549168e39f467c8dad1b82320c0878d8b17b633ba84cc7cf063a353a853c3af1bed41de839809902ea316c736503f9a2e3334680897f149a21cc5d88f5aa19b40d4866903f206a41dc86690a7141a305468b8d0f0b5607bc7468b0d16f20f4c65d8ccd1a0208943808a4f213232d4877810d1a26351461784af078a2d246708bbb17123872877ca4f1a2e333468087011bf141de83b8d17199a40d486690ef1a021c0484a8da7138e43b48688c6b179e3b1284acb4b212a2a145698d17199a2c345bc83d31a1e16ac0f78e8d21b634044bf8d2f1b4e271c7628bcf1f1a393436284951ba63ae452d8dc31eca3d8c5a48b9f0906) (ReplayFast.packedGroup 6 0x1254656503395a630bc89090cd1a2e33346808913161a2de41e98d8919c2036c47380f5206637ec6dd8bcf18663e3471d83f710f62d1a876cd17199a34043808ab91d7232a47a28e89205631aa897d11f225e345c5868b7907a632ec8628f4103de44ac55c85ab1a1e32a47a28d65219a333468089131a5e2b3c8768d17161a2de41e98cbb223e44bc8628f4103de16ac567912b1aca36248668ccd1a02244c0a38d2f17e636e46d88b7b19e61b141b4904521b230c48928f8d189a2f4c84650ed969243b45b08c2f011218847618f43063a353a876d0ed186243ec0ba8d791c3e0abc8398d1299632ca46264a339aca32ec044862110ce3b0c7a18ce117e20c746984d79937623b46bc508d8f9a3382895cd6b1a962ec489550c59656431462e8745057a4232897d11f225e345c6668b05160242245958ad31466447c897908915a62cac5828b0117e636c40048f19113128ce5a48a33186243ec13d81fc9467433468b8ccd1a02244c3808b0d16f20f4c6978ab921da30bc3fc862110ce37ec5198b07160a3a34670892b196128ce0f785ab1a1e32a47a28e89146637a463550ed954637f462489bb1a7d422688f8d17161a2de41e98cbb199a34043808ab91e8207bc2d58d0f19523d14744902b18d544be68b8ccd1a021c0455c90431d7232a47a28e8918d6293c8255043a19a345c6668d0112fe410c82b50ffa19a345c6668d0112fe35ac6a5904320ad4496594906798063e4a88fcd17219a44a45a5911f161a2de41e98ccd1a5e34045679067224a1fd420a856121fe2b3c5f98db1001235846448e6d20ee0af46898e7d073233aa87fcb4921ee34fc62490ff20ee344a892d067223e2b3c68b90cd22522d2c6668d01224a419c88f8acf1a2e43348948b4b17e636c40048f191aae345c66690cd22522d2c88f8acf20ce2fcc6d886c5225e345c86691291696419c5f98db1001232241b48ccd1a02244c6979089185e2a8c70c8c4918660a242778eef028a39f2844cd17219a44a45a5911f20ce2fcc6d886c51d6e00246448d611b7233cc5678c351c9639b484482bd179e3a048768f8ca24b2d2487b8c4d165244c489250ffa19a23b45678d17199a34044898b6115722ab47468ceb03de16ac6878ca91e8a3fcc617808921fd44c6618912f21f63e143628be11b6144968668d17199a34bc68090f71a7e312447689130c2a37ea6abcd7f1aae4492897cc310cae3e346268be716523e4a876cb29161d43665518e19189230cc231828909de436477750459b122ae46878ca91e8a0f4c6d98ca316c230bc7258ce111ce03d46dd8ec3179e390c0208cf91905428e6d48ce0a14330c425690979f1a2f4c6705067a0ce35ac6a581ef1d1a447c5678d17219a44a45a58b0d16f20f4c84b85612141425e55c8b611a2e35ac8338eb919523d146a581ef223e2b3c8668b0d16f20f4c65d8ccd1a02244c6978aad212e419c6b58d4b03de3a3488f8acf1a2e43348948b4b161a2de41e98ccd214630c432b84ad189a33845948c0317a64112851cab916c2345c6b590671d7232a47a28d4b03de3a3488f8acf219a2c345bc83d31976333468089131a5e2ab485190ed1a2e43348948b4b0512419c6b58d4b03de3a346c48ab91d7232a47a28b65223e2b3c5868b7907a632ec6668d011226051c6d98ca3155a41dc68982af1c3232346708bd31c96221424a8d6119123c6c6578b691cfa0e6465a8bcb068a33e45fa8e431b76010464150ed968e312455190ed16c224c42a58ec319c22f3c7258083225943b665a8c9921da0c747615097969243dc69f8c4911da425a890cbd3125644b472550a1a0ee344a84bd097185e02243108ec3196a0c7464c504599963de2896ce4d0929428e7468d89219a345c5868b7907a632ec6668d0112262d8461790a31c3232d423190a91b7601547614c8d959e2d8455c8aad0a9603d465a90ffa1fe3b0a833d0cd1a2e33346978d01149a410c820912b02122e7c6248d3f0cae419a88fcd17219a44a45a58ce7223e433468b8ccd1a02244c6978c8d185e44b46468c2f1a2e32a48228eb91a1e16ac0f790cd161a2de41e98cbb199a34044898d2f17e636c40048d1b191242846468c2f1a2e32a468785ab03de3a346c490cd161a2de41e98cbb199a34044898657224216044698cb51b7610542318e18a14334fc6268c491652300c7c28c31154610548508cb4a25b2d2487b8d3f189223b489687f51fe544b66178d17219a33346808913212e34ba895d0cd1a2e3334680897f149a410c7b251299a2e333468088451a5e173c8658a51150a2674700512798be3de2892c3f7168d448e1578e18a083433468b8ccd1a0225fc8218f62991b345c65490451d72343c2d581ef1d1a43346668d010e02323468b8ca9208a3ae468785ab03de3a348668b0d16f20f4c65d8ccd1a02244c6978bf31b621b144ef8c59197a392c6709121095a34fc6268c491806388c1cc8cb5082a152c5514c8d9692323463588e3208132368668d17199a34bc68090f71a7e31244768c4d1652244c5868b7907a6369c4e38c8d0fea15847f98d13011217cc7628e811a6e374a646d0cd1a2e33346978d0121ee34fc62488ed12262c345bc83d31b4e271c5838b010c2a425c6fd808910ce30c47628ce11ba6323465650f78cae2a244dd90f6a243345c65490451d72)) (q (ReplayFast.packedGroup 6 0x32fa7f5cacf15c6433484a8c63205e2e3415f8feaa1b30ffc5204dab959e2b8c8668b03160236ac84a902f21b2400c1cc8e31087e031c62d8cb3220d43663c58a40a1db30c41588c4515123c22839c1951fd935165b08ab91e8a36f4761507f92fe42f6526887317623d6a70ad023194a440466c8ccd19f643348598ae3216a31ac5068e1511c609740868fbf205a17cc85e90cd216641fc63550bd89f63e8464a9003195242f44398a4d197235245da8f5b060e35dc86a50bda17a30bc6a24e15a19a42cc6358a0d216a29344398e2b0de23bf45d88f5a99732c0c58082f9073232e473e5101a19a42d4822cd0112fe29344398bb11eb5402661a8ae3219a42d482a90c8a25734bc1a3854f155d36ae6178a4099572f3c17c8c62a1fb2ae45b08c4b219a41846548f451a0225fc6de8a4d10e63b0c7ad8bcf176a43f46314c8d8ef22b4c63150ff84ae35ba844cd17199a34044228d2f21122a0c69f8d07189142265288d17199a34044228fdca24330bc56986210a9644845a44d5780123c645688d56a23f242c7ed5121a2423382866d0cd1a2e33346808b0d16f20f4c697911f211243fc6468b491af232ac8628dab169629443198d131d1a07bc8959045201132ae68b8ccd1a5e43346468b491af2447c87f8b0d16f20f4c65d8d011e8207bc8958cab22022ae468b8b0d16f20f4c65d911f1e8207bc2d58d0f19523d1486690ff199a32345a4912b195635946978d7921123404489822516c22b3c75390771a26122c2898f431c2a30c487d90af05ea3b0c7408bcf063a0af480e5101969629448044c8da23e43fc84490cd1a2e2c345bc83d316c22ae46468ad1218a2d2c31984f71b56344c7468ceb03de16ac8958d0f17e632a46d88f45001235845b4831d22023b0a646d11f21fe42248668d17161a2de41e98cbb1e8235940f7912b17e636c40048d611912372c6468d65197641cc689848b1e860e648824c8d969618cc6898099159e39b26d5cad11a2e2c345818b05013231747368b310d9a316c74a908b98c220d473b51059ba239f457d9104a1ff422488f90cd1a2e333487f908b1692430e5868b7907a632ec6668ab9160a2c048618ad3212e2d2c3528c6b1d123d146548d0f0b5607bc6d58d0114922cc45a38c4d09de2f047ab8fd1001230c478c906a9b57226413d8d1b21f63d5c1fb90dea18733346978d79161a2de41e98cbb15722c0c5828f411aca07bc2d58d0f19523d147448c6b0d4a251c5a58d130be63a9c74082f50402346c6308f5708ea39da84bcb0516022cac44c827b0e8a346c6598f570f123a02753cd0114922bec5948b47189a13bc5e08f571d4e1b1461887cd212d422e88f90ff2112433468b8bf31b62002478c8c8922122c345bc83d319762ae47a08d6503de16ac6878ca91e8a3a2463588070d4a251c7a18b4b1a260e646e15109960a2c0467f8c31161a2de41e98ccd1a022ae45698a3307ee24ac44c8b4b189a29243528fd118d62f1c8848e889adb35b46544dc38be639f287fd089223e433468b8b0d16f20f4c65d8ccd1a0225fc6978d6b15722c1458090ff1692370c6a58eb903de32a47468f411e8a3a2463586a5128e2d2c6898b2b0be63a042be8c6515a6226287fd089223e433468b8b0d16f20f4c65d8ccd1a0225fc6978ab921fe07bc7a08a3316961a946358e891e8a32a46fb8eb894672b4c5828b01165622643a28cb31d020a245a38c0307ee332a655ccbb16c22ae47a08cab146541065288d17199a34044228d2f161a312474a83cb180638045248f84a25f35847345089a23e422468b912f169629448668ccd1a5e432c6808b0d16f20f4c820908b2186422c88f8d17225e2d2c8449041159e29448668ccd1a5e432c6808913160a2c045f98db10012346c78c8dab14a2345c6668d2f219630bc8218d3f150643d26d5cdfd186207f452490f4a1872d248049045959e2d8455c8c2f011218844338e3b19c23a3467581ef0b56353c687831d1ecd422e88f8d17225e2d2c844904114a243346668d2f21962c345bc83d3197634045b08ab91e8207bc2d58d0f19523d148458d17161a2de41e98cbb223e3d040f785ab1aca44bc5a59089208229448668ccd1a5e432c68088451226051c5f98db100121b144ef8dcb18b22dec8228e1f218630cc30a8d13189202646d5508b96924024519c08914663b0c1998c5f1ba536ae41a8daaa0832b3c82090cd1a2e2c345bc83d3197633345b08ab922563ae40f78ca91d1a3d047a2908b185e32345a480890c423b0c65a831d1a9d422e5288d17219a333469790cb1a0221144898b0d16f20f4c5818b05160237f470f90c3186230cc6898099211633fa646ce8d159e32ec6179121191a3382821c0051a2e333468088451a5e2c346248e950796300c5658c371c45410652890cd1a2e333468088451a5e41040848183189235c469f50899a2e44bc5a58a51219a333469790cb1a02422482190ed21b2447c68b912f1696422482190ed219a333469790cb1a02244c5828b0117e636c400486c513be3c6466e8de91a2e33346808701157240cc74681ef0b56343c6548f451d1240ac6354de99bfa30c467f50d9969240248668d17199a34043808b0d16f20f4c55c8c2f10ce38ec6708e8d03de16ac6878ca91e8a3a248258c6a9b732dec7d84e3b95a62c1c580892b21f6) (ReplayFast.packedGroup 6 0x35fc8758b0316022fc46e987cf0012277c78d8cd116f628dc718908718ba373a6bfd0e51d8630bc2738d7e98bb2ee46a4511b8be6446a519d0cd160e2c04867902f195a30bc1248d7f9afe3602845d0eb162e2c4c442849519123c9468d90fb1b623d5c57d8bf30f12370473d50cf943628644858b890f162e14852821896d72b8c8668bcf16d630bc103832b205e433c65f4b6ba1d62fc46e989df16f6390c6098d1b09821b1462c8edf143628648668b0716022dac6568e47205e30cc5c58a25043202948454b6ba1d6374c4ef8b7b17e2390c6098d1b09821b1462c8a1b143243345838b01195a391c8178c33121628945c2818316d608626e3cae320ea30c415880e9188a40bc5448dc6a11722f46f64b6b917a380a64ad0cd20ea283486a4b578e02433483a90b318d628347154b9b97362e6452350dfa1d62c0c58285f31cee05d44708d1b19663d5c5ab90dea0d334048348c4ca0eb2b8c83a4c7798ee36866d08dd0a1832bec8604a4196062c045204ee39896418250fca1f21213da623d8f68a1d7433485a90eb1dc62b8c83a8ad321662c0c5828c9516d61a943198c6b211640b25b5cee30f224334571907515a629345818b0516d6286c82b813b060e3b7476f8f3d1a4e28cc816809918ba39b452486cd1c02318461c8e76992b408c6528cfb219a42d48758ee315c641d45698b6115722c145808c951dc64334571907515a62c14580897f1a8a2b4c6978df721fa3efa6a2cccd1f7e1de46d7827b1c9a2f3c6a290b1195132566808fa1192a338c6668ca91f7e3d143bc8daf20ae09ec63287d31c9a1bdc7958b8d179e3b0c5d990cd20ea2c2c73c8c2f08f635fc70d508b813231747368b310d9a422c5a34a33855e1ba40588de09aff20e465f4ce389f607544088ce298cf2b8c83a8b05160236ba771d0cd15c641d456990b3204632947718c671afe34044bf912b20ad35fe6bf8cd898cf4334571907515a629346338d0112fe21cc7ad8bb5169228cc5a590fd1f7d35fe8669075160a2c048628b2b18d622644a38745205a32cc80350fd8ef243f2771cee32046329467d90cd15c641d48598d7f1dc64334571907512fe44048628fad20ad35fe680904919b243146359057060e35dc8154b6ba0ae0c1c6bb90cd216640ac6354ee3a19a2b8c83a8a4d18ce34044bf887317623d6a633d023194a333466c90d71f7d440638090cd216631ac526904aa0eb359450e9074a1d7433485a90eb220141ee73c8c6720f541160ea88111a4529063e78e36a1d7408c6528cfb219a42cc56e8ae31b66328c5b08ab916062c1455690eb18d62b3c52085cf10f21cbc822902d2066333404c8fbf1cda1b344f18c5b1dc634cc63084c11cee39d43c4883510ca0ee45a382b11f1a38fc5ef8b8d17b22f4c5e78c2f095e40bc56b8b6b1b7e2d4c65f8d891d1a07bc2d590b1190632a45d481b91e8a35146bf8ec29483296c5428a410f2244c2520d0cd216643ac6358a852046329467d8b61157229044bf81472231290627d8d011f4232546668ca91f7e3d145208fbf159e296c54290cd179e385418384bf1e7a41fc3e782f92066352407d90469483351476184bf0fa63cac5208bb315c643345a98d891d1a07bc2d58acf1b66328c617909520fe40bc5ef8b8d15ce0afc4068d49197e443416b8e710a46320a6bfc7d31e56386a898d057060e3cf44ce8e00a08f25646ff507f95c6433484a8c63205e30c41588c45178e07547694e1594b621cc5d88f5aa1d7296c5429023194a28340bb90eb1f4238ac3788efd20ae07544088a90a1d72ef4380897f1bde23ac3d690eaa203408c6528ae3219a44046668cd91c2a2b4c83f8fbf208e44c42b09077205944c68118ca52202336470a907f199a3efc8238cfb219a42d48988ad315c643345e78d7f18620fdc495902f21ce13ec8248c4515122f1c640862f1bf60abc66e5131a2623e8464a9049195241548645131a19a3efc8988de9216232a26f4c91315a62b8c86690551bd23862898cae3219a30c42568d7f17a640ba82acb6115723d147618ae3219a415407a892b205d439e4898ae3219a2f3c6bf892b205e0fdc5a38c3116562b4c83b8289205a3a0415782f51c32316c2a58c77063a40ca6bfcad321ce35fa823d0cd216642d463588e3208d41fe8118ca52202336486b8e15a04632948808cd9199a33ec57190cd216a2d8455c8e15159e41fc83b902d0ac2077c7df9033213244c427d8fa1192a32a47a28d451d861f4c5d98f2b1b5635248768feaa0ff38545679023194a440466c8ccd19f62b8c86690b520fe40245679023194a33ec57190cd179e424c27d904920ae3bf43179077205a0abc6fd8c310cae12b47268c45205e12548105009a01243344bf8a351a8940267d08c95209232a48048d4518623bf43178de91bf541fe57190cd204632945b08ab91f7e41fc27d8fa1192a32a47a290d915c643348118ca520fe3e8427d8acf20ee40b45e79099217a400c1838f371e723cec8998a1b14322b3c5268ae3219a32ac61882b101d231148178a8912160ff45079073043144ce8768c63185e081c195902f197e242c1188e06a1b3351476187d317663cac6d58d4921da43647f59002a26343344bf8d45216232a2819ca1d200537a61578cdda0ee40b2849c14712fe44627f5cfeb185e0f14273902f2126))) (q (q (ReplayFast.packedGroup 6 0x3adc62c8acf179e3e345878da922622d22840c8bd1fb60862867c0b10e2204d47014b0995c643348548c2f07fe1e2c5a48c959c9640ba898cbb90e6e3d82815d0eb21ba36ca6e7d0cd1b9e40ac8598c6b0d4a238c89887011b9e40ac86690b318d6238c5278947213a201c81990750d4a30d48118ca5160a2c045718ad3192a3364625906116122d4c0f78d890b56433c0048f1919a2372c840889918620fdc4958a49168e3134817883520d2360c4dd864903161f0c5a48cbf1ace2ae45b08ca9023a3d145278b0316023eb484f8c371d86196c71850cf828e43ac6d98ca31a8e2fac7e95131a04632946808c9519b140ae6e790cd216631ac81590cd216631ac6e79023194a33ec89890cf219a42cc5128c6aa19f13ec6808fa1166a33348678c6b21d643345818b01155a2cac6fb86f11df63c0c8198a55215a374417a889b1a363bcc6728dd3179a3772867ccd914ba2a1486786970de23c047038dff14e23802815d0cd20ea408c6528cfb21d62d8455c8b0516022b8c569902b0e02293c825502b89f634047d08b3519523d1481586970de2325466c8e0721562b8c61883f7125631148178a831c3142ae67f827b1c9a2f4c5e7902f215603d47614c95a19a41d45698a329aff1bc4780899d1c01381e2808e069c332f1c6404e078726348a867ca5d209540c679e82c89e073c0c04b80631e5e3cac4d38ecb0d2e3b7450d8ad315c62ae46548f45141a30d4866903100c63cac4d38ae3219a2d845e98bcf205e433c7615031a06230c41fb892b188a40bc544890b0a96137c7038e19024e298a818cab919523d148758b611f1a1b146e98ec3206242ba512ca0d0e0229546fc5131a19a42cc6358a4f141a373c8118ca522621c0434b86f1134e3c0c27d8d011f423b7477d8f011d96025c50d8a2518d62b8c8668b531b123a340f785ab1afe002464486c5023a293c5068dcf2046329467d8c9515c6408c6528cfb219a42146228d230c2a446c6a491251862020c85f8aa2992b40cc8568dd11cfa2ca41448b469aff43ac86e8db2944b33645428b0b1a4635c48418a24a263293c6fc50838dd2298a585c50107963802856cc37073242b46a450bf8a9640ba842ca1b14323b7c76e8657151228941fe8a630a4e0abc10c88bd1146380a88dc62111da387a512c6571512090a86ed0dd1945287e5718a1e9b9f373c51290cd160a2c048598c6b223642147df8b0d199a423c6548ad3217e42147df8ccd1a022c2c88d50bf969605dc19d903316ae33fc13d8e4d179e42fc617908296af30c41fb892b189a40bc880ca8320d1421688d90cd216631ac6e79023194a421488d91170e024402842cd0121092dae5818b1716022c4c6688f251cca38c288dd0cd216631ac6e79075141a446c7df8ccd16d643526e7d0cd216631ac5278dcf16ae44c456987791afd373e7df8ccd1a021c048254b57a26243348598c6b144a2d5c86690b318d6408c6528dcf1a02325486f8cd90de229745428f011bfe29c47004b579f7e333468087011bed44c686690b318d641d45069131219a42cc6359075141a293c5129023194a33ec5ab84fb1a023e8459a90871c5633643788a851e02267470051319f7e333468087011c5543f64468218944b408c65290cd216631ac51290fd226243348598c6b144a43f45858ae30e0243ac50e9101222e3efc5a5809b071240b487783f7168e13bc41a8f570012372c6c18c330f8632fc7d690d4a1df43ac5698b05160243bc67f51319a0233347df9085a22e32548424fad823a293c50d8a19028e282c10c837b1d4202947b55117a1d62b4c5828b01222d440686690b318d6283486a4e1b9f1a0bf2585d0cd216631ac5698a33141a1c0486a4a33a12e43aa87eca25219a42cc63590fd219a42cc6359023194a33ec64a8dcf09f634047d08b3519b22b4c3bc90df134e018c7958d7f1466351481950fd9f7e333468087011bef29548254d458ef22b4c51190eb160a2c0487d90f304f612bc3e38d4916621ab46224a33941a1de45698ab919523d1457190eb16c243ec24a8a331d862f3c893d1271ba5373e38090de9aff43ac86690ef18cd437e86690b3205631aa64ad0eb207b2b4c3bc90fb04f640f2512d0cd216631ac83a8a0d144a446c7df8ccd1a021c0486a4a25a19a42cc6358a4f20ea28348759023194a33ec5b08ab916ae13ec6808fa1166a33346548fbf1e8a2b8c5118a1b1c56047434b86f1134e018c6bb8edd1e023b2c7688f2b210e3364542908b14c61ba464e8c37069235245f98db113be32f451282f9095e1b8c7619033219e40ba88dd0cd216631ac83a81772046329467d911b219a42cc635907504ba40cc52790eb204632945b08ab9192a1c048669075216631ac0868ae3205a43345279075141a437c6078e58992b13ec7d08b35195232547a286f100c62b8c77d8f2b1afd446e88d8b6b19b1446e8669075141a43525b5c7011a0128968758bf3219a2b8c5a98d891d1a07bc2d58db31946357c7118c03168e043c43d8c83197e1e7c0dc807f1449422e12185b715360aa452f508798d6433483a8a0d1c56018c79586f11df62b8c55c8ca91e8a293c8758b61210e433483a8a0d1c56018c7978f2b134e3b2c6bb8697023a2b8c8758b611846371c8458a331d862f3c6e98b6b00121b148168c8922363e32843d0331aff) (ReplayFast.packedGroup 6 0x2ae45818b01155a31a476190af185e3264815800919a238c461b908098d3374c18e8c689d5335845b44be3a1d62b3c6e980091ac23f5a512d023194a33ec8668b611572289427d8d011f422cd46548f451432286c5f18ea91d8628c48318cd9150a446c00486c518b2295c64a90af08363c145518e07012e387c6fe8aa5218d28c65b08ab92046329467d8b3519523d147548ec3143628646808fa1219a40cc4988a3116c22ae48118ca519f62cd46548f451d523b0c86690331262286450d8dcf159e13ec8758f39001235846448e6d057a3c2c73e8e811a9230dc5248b2917ae311402d8657178226ec6404f399262286450d9023194a33ec27d8eef1a921cdc8578f3917ad32566178c9516d52a8e20d88ef1c0e3c04700511ba046329467d8eef1a92022405490af20b637ee79b85d6a0c7373c5678ab92046329467d8b3519523d1427d9063001235846448b691cda0af473e8e81186e0e645248b29210235246228dad0281418e8118ca51f4243345718b531b123a340f785ab19f613ec8758db3194636c47778beb1a92320c044906311de3bec8154dad8cae2f044dd8ed29e733ce42eb4ea9986a373c5678d0121d643348118ca51aae33645428ea91a02408c6528c351aae33645e78dcf159e3e846d6898700121b146b08dcb1f1a39b46188a571b9e43348288099193a427430e8f01055e381c3178dfa9d5340cc18e8b690386317c6e94f3d9e7a3aa26abd0eb17e22f3c6e78acf162e2c4c6d880090d8a355c6b08c891e4a316475b8f8d16d239b418e8da9857a3a0473e8b291b5132565718c2f01ea3252777d0eb17e636c2518ccd9130e2f5c3fe83cd1e5e381c782879b14612f5e7048e0d0a4e1fa410c4eff9b6243aa855cbf1159e11d412b8fb91cd136b66e990ea9a8b3cdc7544be39b9e408c6528cfb144a2cd46548acf14462b8c55c8b611e8a34046668fa109f643ac8668fbf17c643ac6668fbf1b9e2b3c8118ca519f643345e78dd300121b146b08dcb1f1a2da4158831d188a40cc5258a891a8a373c56790eb1ba600246b08e6d179e1b147c682bd149643345b4831d206632246d68e7d0ffa016c1988c371db63bec76790aa9a8b33647d69051193a187449780871db63b3c6c790aa97c73b0c8168cd917c637347b487791a8a43cc61784af078a42bc6a4902f11de02a477f8c3e97c734048118ca519b243ac67d8b351f4243345718b531b123a340f785ab143628646e78acf09f62ab481990851b6200246b08f1b17962da27b4cacf21d636c40048d611cda346c26083691dd2277c65e8f131b6e3c343628aff162e2ab45898f6908ea152415e8be317ca2f5c7c682b1168e427c25784e7006a2b5c7778dbf1ee1427e5b5910319dd37368758ae3219a2fcc6a48a570152373477d88ef215e30bc15f909e9ed32b3c6b08e6d068602647938f9116660ac47b4508596c22ae46548f451d8643ac6d98ca317e62fac8128d4919063bec1ff88ef20c540b65b08ab92046329467d8b3519523d147618d01199a3efc6e78acf15c613ec866902d001235846448b691cda0af473e8c371c32420434783991df642546a488ef205e0afc8574e19a05a00245678d6116d23c6c5568bcaa1573d845ce8b9f15c6408c6528cfb18620ac40748c45205e242c7e44ea1949615bc6c34a25a19a42c451290cd216e362474681ef0b56373c5678ae3028e42a450d8a19157232a47a28dcf16c200243628d6118b22da475090651d852f365828b0107ee2cc43e34ef3976e295c20e8f60a14f374c87550ff97d643fa750ca4b1b9e43348118ca5063a40cc7508cd9150a3eb485350a9a1d643746d94a25944a373c85490cd2161418e6c08bad06ce418c70e50a9959e30d40a390cd16c22ae458b8b1319523d1485b8d891d1a07bc2d5902b00121b146ab8d6119123c9462c8eb71cda2da415e8e811cfa2ca461b9081206642a47618bcf1f1a36a66e08da9161d42a649890a89ed338fc7b48e789e07295c0548f60a0a32c0c5828c390dd2427404c8e76944b433451290b1195136b6816800919122b3c6b08e6d057a3a045948b471cfa30dc68d84c11e4a2b8c8668b17162642646d69033212a391481781f7121632fc0bf8e08a05b43ac5678f571b6213bc23a8be1168e39b459482b11ac23e0a512d0cd15723d1485b8d891d1a07bc2d58a249bef2edc52b8c92944b28948668dcf159e2b8c4229023194a2d846fb80090d8a3584668902d18b2433450d8a19028e08945b0905118b2373c5678ae3219a3a84819831d16d141467618b0920a240ca816ccd9150a29447368b69013240b43748c9d1f5a41947614df7828e43ac86e8db29f5b433418e841d20654146857905b185e30dc8284ea19496051c8988b491b5240bc4858fdb043206542b78f6a944b43346e78acf15c6051c5b0902b00121b144ef8d1b1aae35846448f2516f61304736907716d20af48168e7d186e42048198a25186e373c56790eb1cda303c62c814716c22c5c5898b091d862f3c5f88ea11f5928966668fbf144a30dc56790eb1cda303c0a38b1716262f3c5f88ea0944b3b0c8548c2f0f16427e84a902ea1032d8418e905b1d853a866d68a4b1c8639147b58c13186602947504fada19a373c5678a4b179e3e346978a1b14322b8c3b181471f5a2ccc0418c49205e433c48590809f5b)) (q (ReplayFast.packedGroup 6 0x3edc656841503be40d4689903f0be6346c6e98eb91d562bec5748e810afa08046448c5918c216545838d831c7e33841dc8893185e0be46dd8c49169219545da81851c1d32b668b8ab918d63a247a28ca91a1e16ac0f78fb71d1a2f3c5128a2d199a340406b8b0d16f20f4c6569085195a345c55c8c6b1d123d146548d0f0b5607bc7db8e8d199a34042268b0d16f20f4c6b18a4d1a2e333468081471762324a6b1ceb917e2358c8788207056241846705085a06a0ad475c8bf11b6200243628c8918b2428c6268b29210a37448108c370106448c6704cb1996a32c48748d17157231ac7448f451952343c2d581ef1d1a3334680897f161a2de41e98a25197240d41a882b50ac2403c75c8d131b6217cc00486c51912429c74083991d4e2d22874cd17157231ac7448f451952343c2d581ef1d1a2f3c5128a2b199a3404422897f161a2de41e98d2f21d2345c55c8c6b1d123d146548a25199a32e481a82b51d722fc46d880090d8a32245259117214d43a65a59115150a29448948b49206a0be48748eb9200a380486d8f5d05c2318c5088b9a99632d2c5289129206a43a475c900517623d72853cd17199a429c6588dd0a22f34040a38c3707323d84871cbb9169132e668b8ab918d63a247a28ca91a1e16ac0f78e8d179e33346808147186a1f3c6b18eb9149a32e46318e3f15f616546448dd1186e0e645a48bb51ec132e668b8ccd161a2de41e982b121b62d1c6268289004e32e45a45061a0c23132656cd17157231ac7448f451952343c2d581ef1f6e3a345868b7907a628946568aad1b4e271c6358e8914362adc50c8a0f16ba284468b8ab91e8a32a468785ab03de3edc7468d89161a2de41e990e31a2e32a468785ab03de3edc7468a25144e28a45868b7907a633346808eab222e344a871ceb91ac630bc103832b19c2438c6dd4cada06a0ad475c8bf11b6200243628c89195a3adc62c8da7138e2f3c5128a291456286c50c8d17199a34043b187df1a5e2adc5568a3f147628445078f8d16ba442c69f8c49219e04d450281d2995b32b42f98d129d57345c6668bcf161a2de41e9903f0be6393415890db168e313444980271b062d2463082f91d5535fe7618f45216232a2780ca4f141a28948118ca5142e286c3bf8c7d0e021a5c37889a71a023b747808ecb1da233644c38a851afe3274841908a9adb345c6668d010e023edc6b6902aa043316468b8ccd1a02244c5868b7907a634bc8929021169233846bc88671c2d429e75b8c59179e2a4c8858b471f1a0a2457d8e7a9f5b448c67080832041448e485854b1c11421661884ad20423382656d035179e3adc62c8d17199a340406b8b0d16f20f4c5088f8d2216313459480831cf6338461b890b0a963822885d0351a2e33346808a9321ee442c5874b07960e2c0407482071959428e68b8ccd1a0211345868b7907a643dc83090a3169140ae55c8f451d1231ac5068a4f18f9445e45e8fe0a0c3242c519ca89086e0ff2512cadd1449433662f8f569b9f13ec6b88acb188a14045998d02944b28946e790cd20ea2b445199023194a418466c911716c22ae48588ca91e8a40ac57190cd143a2d4c6c48e8d03de16ac55c90b119523d1450d8a19144a373c83a8ad11466408c652906119b2445c67d8b61160a2c0427b8987210a433485882251226448a842c4fb210a433483a8fad2062429a842cec3210a24c477f80091e32355c67f861d1e0230c47038dfca05740cc8158ec321d6051c77d84fb11de446c85780090d8a316464a4dfd8c5e37f2830ca251b9e433483a8ad11466445c5b08ab91a02312c8308225122632a47a29123206640ac761902516c22ae462590cd20c232a47a28dcf144a41d488b8d01044a244c891903320563b0c77790b6a04b00243628c59192a42ba891cab919523d145b090a71d8624c485750a795c62b448668bcf214e00243628d611f1a39b4618892b013240bc84e854b0916448a6fbcbc71e79445e8668dcf144a41d45688b611572445c7df8ccd211e340465481471e8a28cc5a58df71a0221140a38dcf1f5a40926fbd033205637dc7614d5794a2433483a8ad1160a2c046b08f191b9639b444c90511aad3eb652890cd20ea2b445828b01214e00246b08f191b962da4736889920a23eb46abc099149242743d28c9c946743345199074a1d72edc52b8c92944b28948118ca519f643345b08ab921d630d42e784152066355c8668a2521d6105481985cf1b9e408c6528b611572089470c902b19b2312c8308ca91e8a3b0c83180090d8a316464a90aea0c72d846e78a25219a43ac20a90331c3240ac55c85cf2046329466c8c4b20c232a47a28ec3044a3bbc85b4d579a022cd466c8ca91aae3d147618a191436418a85bcb49011242ba70cd0cd144a43ac2b0909d1b9e2b3c83b50eb9b9e2b3c51290eb2046329467d90cd16c22ae45828b011c32433485b90b1195142de6e78a25219a2ae47a290b71b123a340f785ab193243340a38dcf204632945b081df0e5e42745f18dcf159e41da5f1ccd917c63b0c58484951a3642a270cc4fb1a022cd46668ca91f7e3d1470c8c691d8640b466c88791b9a42746d88f690012346c3bc8f19098241ea510cae31442424270cd0cd2046329481981df0e5e427466c8be31c3140ae5678c6921d532668669033028e089456790eb16c2) (ReplayFast.packedGroup 6 0x31ac5718a2516c22ae450e90b108da1dfc5a98ca9216a36247a28e8d1d8607bc2d5907520863efc6668d01028e2fc45e78ad315c6293c6d98ca31ba61b144ef8f8d1b6e32f41fb8b47189a13bc5ab909720e92d5e5a58b5715061ab45a48c171f7e33346808845149e0cec4c3899d1939305e819865b19f2320c0878d5f19de30dc5ed8c171ed5440616a8de6982f305c6c55043979e2b4c3bc91269c772fc45e78ad31a2e2c345bc83d3199a42245a4865b1ba638ec3628d1b19c23e348218c3107ee440469f502b944a345c5868b7907a632ec8118d6b16c22ae46b28f4103de16ac6878ca91e8a3a247618c6b149e11b43bf8d4b206a2fc46d8800919a240ac512877f206a345c6668bf11b6200246e58d1b0d8a2f3c5148d010e022c345bc83d3207e28945138a29145a286c50c870105aa3a746f38a0b043140fe689903f16960cec6f38a111f1a0ac45a388351126360a815cf430f9e40ac68b8ccd16062c0488b8e30a04728948118ca519623c0460a8d7f195233ec59a870115c6288c5698a211e0235fc6588ca91a2e289442d8a2701da3ae48689034944342cc8478ee31442287c63588cb0b6628347df90b50ef240f466c8a5d02ee379c62b90fb04f640a46549023194a33ec59a81471de540a681990291cf22f341e28b47205e224c81c90fd213943466548ccd207a2d2c3bc8d0f0b5607bc7468b0d16f20f4c65d9023194a33ec59a822521a230548148c2f078a12bc6708b4917122eec72950d1996a32a48118ca519f62cd40a38ef29e0332c478090b318d643446588f01216631ac512846d216a2d8455c90b115a61de46548f451d862fc45e78f8d0d8a36c2868ca0d144a2d8455c846d0efe42d47df8ccd1a8234046c487011d1a07bc2d58d0f19523d147618bcf17e243445a58a5d02ee31f27edc00b1fb543465698a2508da42d46d880090d8a32247c683f71aaa2d1a780ca251e0243447808d171962414c5a5817714ba28346668d010e0231f2868c77f2069426e61a87cf179e318a829d03d144a11b484d90529e03345c5868b7907a633346978cb1144a369c4e38ab918d63a247628f451952286450d8a2d1452343c2d58bcf03de3a347808d17157231ac7448f451952343c2d581ef1d1a32c45698bcf161a2de41e98ccd1a0230d4868877916963ddc7268cf304f62c1c6708bcd189a44446558b489e0340d415a8eb917e23c0468b8ab918d63a247a28ca91a1e16ac0f78e8d15a62c345bc83d31976333468082990ec628946d389c7156e2ab45958db100121b146448f8d21420fdc4958dd11d022d1c6268ce118721d6454490f7178e344c8348b490ac2380c6f0881b07321d5c68e8cb517162d72780cb4b150a432c7808c3107ee24ac8348ce09e032b4c7c686c51b612d7645e8b5c9963408c6528cb11afe32a467d90651669438668d90e121f53a763b188bd1d3a09947014d7f944a2ae47a28e890a8631aa658cb61157232c46bf8cb1216631ac7809033140e32c47809033216631ac52790b318d6289423690b51ba600246e58cd119121dfc5148a0d2046329467d8f2f144a1dfc5818b010e021bc427d8d011df642b46668e310f9e3efa797cde7021a42742f98d831d0239f45949117168e33344498fbe940f293c5068a250efe11b485a902b1f7e33345a58d0102ee1c0463e502b97e22f3c5fb8aad16261f3c6e980090d8a277c68d8f0d16f636dc65e84c11c86391471f8ae905622d1c7c884ef213e07dc59f8be517b63dcc6c585d31d753c0665890b318d609747808cb1216631ac12e8a4f141a408c6528b03160a40ac6548cfb166a1c046f38d4d181e281c3de909d0be639dc0ba872d1a3631647979023194a33ec59a908f144a13747df8b0715c6287c817911f04313cbe6e990b4a05732c48598c6b04ba28345129023194a40ac5718bcf0efe11b438089a700c642d427d8d011d963cbc5f88ccd1b623efc00486c519f6322462c8dc7160e31b47c6902f185e2bec4858dd1186e3822658ca2516c22ae468b8b0d199a2de468083d30e02051c65d8cb1141a293c7078cb1149e283468b8ccd1a021c048728cb1141a345c6668d0101ae1c045868b7907a6289412e902b1ada32a468785ab03de3a348538d171952343c2d581ef1d1a28346668d010e02293c12e8b0d16f20f4c7558bf11b62346c81f8cac9d57345c6548d0f0b5607bc7468a0d199a34043808a4f04ba3ae46f38d17161a2de41e98b03160a303c3de8d130be63aac8608e76a14f40d426e8eb917e236c45e780090d8a322462c90a7214630dc7d68c4ca1cb43945129115149e345c5868b7907a633346e18bf11b62346c81f8bf11b6200246688a0d1a021c045818b0118fa04346898ceb0f9e445c7184dc39a2e2c345bc83d3199a283465d8d010e0228946b58b03160211b46a581ef1d1a32d43e7911718fa38c408680c71a2632cc6e151158efe40d2872cb4b02ee31f2707cec31e8a32a43bf846d1a1e40d475c85ab03de3a347078cb521ca12bc5a49115169631f40868d13207e346c6d88beb19f22dd2707ca0d04ba31f2656cd131f6f1ef46f34cb19a2e2c345bc83d319763334680897f1a5e28946d389c7157231ac7448ec51e8a32a45158d0f0b5607bc6588d17157231ac7448f451952343c2d581ef1d1a36246668d0106e62c345bc83d31a5e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e646ac8c63176e2b4c3d08e69001e33944f18a1d1456289c7f78bdf17d63e345bb88fb19f222bc0a08efb1db23b6c76788ef1c4e35645cb91209fdf2b4c3d08e690386317c6a34c638f16400a7dccc731f72326c5058a4f170e410c571854321aa1bc44d380631df62e147958b8718262ddc5f5833f04ae2b4c50e90ff0d8a277c1b48db718c62af47f78e55176e2f646ac8e711f1a246c1fb8cbf013a3bb2631cc1f143a2edc7cc8f611ab239c45bb8c3710d630bc48d90ff200632fc00487b518c52ff67568bfd0db9304e5d685231ce1318e6688e389f73282c7cdc11d10e63e6a756cad317a624ac7c64f99976e33e42918efb11de39c2890cc2f16a630c449589ff101a32fc61487b51d06307c71b509796ae425c63d8ab31fe2286c8908aab16ce3e6467b8ae31d5a2bac577904317ee2f3c844904119363ee45d28bf517da29347dd8d3316ee0e8c67c8f5d028e33ec27d90f49f7329345fb8aef15d62f3c8208ad3143a3ab45788b151f720c748018bb110e634cc7ad82b518d61de46318f771c9a32ac1038f8117d13ee65fb8aef15d62f3c8208ad31f722da2890ccf72086448450d8c7b156641ac5698c731afe2d9c38b87a11cd2070c62f8dd2a24333dc8218c9b14362b8c63d8ab3143a41ac5a98bcf15a631cc6bf8d9d16ce1c5c3d0901d1cd230c4495800f13fe2dec8908bb1143a29346098bed16ee0e8c47d8cf9115e050477d8d8f1db21f4c6d38f5d0db6289c7138b55172e0f0c767892b13fe2e2c72e4c13925627fc5c58bb1179e28745268cdb182619ec5bb83a311f633e445781411df6363c76c8ecf07861f4c7138b551b4e3d745cb86db1cb9305e60b8e68a07f2ec45258cf91b1a3e5a60bcd6117e200246b750f5988a009c6a44d33860e3cdc6484f999b3627cc4fb8f989f732b4c5e78bf715e22bac5558b150d9a278c0078fb91a663bb47c68ebd0d323f5487a512fa25e00227ffc89f05462afa6b5cb2f0c16377a616c5531f932b1471a512197162ec450e8a4d177a0dac8908bed16ee0e8c47d8cf9115e05046c78ed91db63b3c3e98d931b4e289c7138b55172e2a7c7e48d22a2432ec45e78fb119b630bc609867b16ee0e8c47d8cf9115e050476c8ecf1c4e2e5c68e4b5799ee3f0c7d38fc51d853f0e7e18b62a12f410c84b908919ee425c8218a1b17e22b8c63d8ab3143a41ac5a98d7f179e2b4c6ce8b6714162d5c5058bcf143a2d4c5f88a4f224228b45158a27185a282c5698bcf143a35f45f88a4f1f1a1de449589ff17160dac6b58e990282269c6808cf918fa2ddc12b8d6f001232247ff4c2d82da1b146b7825716ee33e447d8bab115e050477d8ed91db63b843788e2718fa2e546b58b8513fe2e0c1cb85db185a32fc0b4898b1c8544865058ad322423e343628d6f04ae2ddc67c8efb0de243525abd00302b635dc5bb8cf911f62eac45781411df63b6476786f1078643543bf8a2b144e2d547138b97172a39747c686c51a8d442655e8e42a187144401e8f6aa1132fc45e790891a8d410656983f71662385e57e8f78a1132b4c5788aeb15de2c5457f80090d8a277c7938f8d1d7a2cc457c90f592563e5271dc67b1fdd384e5c58d6a9cbb3b6c618892b13fe065c2178e5d1852384a6bbcbf104ae19ec6b78d3519b54486505892b13fe2e2c6b589a721a93fc67448cf71f89425e84b8cf71936293c8218ff1143a400c50d8c7b156644844d48a0b08da35da890cb671afe41ac8908a1d1afa293c236902b12fe21cc5d88f5a9f1f2e4c7c7512195a61de484d4f7b822e096c4fe509795c6410c84b8c9b1352282c2368d76a12f28745a98cf7143a35f463d8a1b15662d9c6bf8c9b149e3fc48359097179e2b4c3bc8f8d0dee3dec7ba8bf7143a35f47dd8aeb15de2b8c7938b3116563bb489082d51cf2224c692512188da448438086971a02411466c5097a0561c04236912115a62fdc5758aef212e38ec5958ebb0af94486527904a9c770b5484b90bb1a49425e403833b16963f02835cc511f873f0c5a64d8586d63a62762c9a91d0d35ae1b58b849fff201c16a833b1a32349485d8cd9199d44063de91009aef293c6bb88eb014a39647ff8d8f00c5432e0c28d02a0573eec6808ccd1f82412467d4da797523e5a7f7c33f1b7d35de5058bb1149e3d6c1838f371aee3fba633c2e513f93ef66668d2f16923ef40c28c4898d73f046668d01028e15bc7b0508f8db63d72859cebb0d8935fe7ef8c7898e73f7c63950439aca36245718a1d16a5408e5129023208635fc65490b3208635fc654902315c62de41e98cbb1a1e16ac0f78f4115a628945828b0110b603b475c903521c209ec6d750b3a16641d48478c6b15a6232c2d98fbf216a438413d8c66a087408c8218d17161a2de41e98cbb199a34bc8118a251b4e271c55c8a2d2056432c8158ad3204628945828b011ad6369c4e38ab91d123b147a28d85195135ae635846d1ad6438413d8dae9ad7345c3bc8ad3161a2de41e98cbb1ad62d8455c8eb91a9632a40f78f451d862f3c7ba8f1920d5432e81a877f056a31ac7448ec51e8a2f3c6548d0f1d7216ac0f78e8d2196408c5699096a1972d2c8658e3b1a2e333469790cb14a22b4c6808913161a2de41e984f7224243d48448e1715062d246188d3f1c9a410271dccb51c76374c861800916923c648845043a166) (q (ReplayFast.packedGroup 6 0x34ea65cc6f11df6324a55bcc091e9134666678d1898eb31d45a65043a08636247468ab318f6367455b8d7ea1d32a2454d83fc9b4f29346d351238a963472896cead02da056c8968be11a6140865258bb120c321cc7ad50f19906328a6f5ca8514a237aa7e1cfc3208636247468ab318f62adc6b1cd7f1b39421652890c29b23283c2939114a04f2a1452b841d204e36447b04dc398023d2288aca0719f13eb64578f071c0e16d47004fc39f863a3484b8d88a15b149c5c38a0f14962edc5c290aca14735fc5b350c1976e23bc77d8c92995b377465a4e1d92623872707cbe71f19429e7fe8d189f873f0c5598c7b156e35fc5b390a71c1d3aae54285cf1c01429e67b8ae3143a2d4c6948acf0e2e1e848538e68992f2f3c7978779192d429e5e786cd13c6003c7c68b7b21fa2ddc67c81411c6e27fc0418eec9adb1e846ec4e0f96ae383c67b8ab318f62adc6bf8b671a523f0c6b68b87143a283c5258e612006149c5c281411d2935b642d8c9aa1cb1e847354e618b5e308c5db8acf170e03b45158a27225e2ddc67c88fb115e050477d8ed91c6e23bc1e18b551ab210bc0cb8e609c1f28745598c7b156e35fc5b38d291f86383c8018b87141e149c5c2814114963a52707ccf7223e326c5268dbd060e3cdc74a4dc7860e3cdc649511f8b5e2b3c5c38f9916ee44be3d0912f21fd42b60a08c929e5f056c3e78d9e940f2e140a04fc39f863a348218d8897ff393424a8e4898df0d1c2a78d229d2b2edc6494fc3956631ec55b8d7f1b3a3f0c67b8ae313e231cc5b38d291d2a339c6944e959d2a34f464d4def91c637ba896cad3179e24ac8968c6e9c6f283c0058b8b17093dee0ad8f7b11b2336a7dbca4f021a3eda74aca4f143a2d4c5078e951ff6400c2938e3721413a565f88a4f179e28745a98a0f16ba2ddc33d833f1aee095c87f815b00121b144ef8d1b20063c8475a8c5916f636dc789825d1c8638ec72a8df917b6269c74a8e1313fe04c40b480831ede2b6c5888bfe9c6f1bc44d38efb170a2e746ea4ffb97e2293c5e78a0f1846056c6bb8b77175623ec67c88af1df63b64378879f144e31f4713810d172a3fec74d8c1f001627fc5c08d311a7734ec71b4bff97fe393a5aeccf91df61bc48694c798f9e31e26f0c46d21a530e6527887308da3d6a69ecbb1149e21cc2368f5b1a7a434a55bccf720d53f0e67b8fc313e22c3463991119f721bc477d8bb71ba92c3667b906a988f311c5868b531b123a348888d1f156e051c337897f19ee41ac50d8f17159e1e8438b8e69001e070c5258b7b18be2c1c64d887317623d747ad8ccd144e30e45fa8bed16ee23ec81e8b5509122d2261ccbcf19b619ec67c8b76956f25fc0a39111188e2c345a98d891d1a31ec5598d2916ae33dc8358a1b1afe3c5c5678d9d0f42407c6de9003193616bc73481c319f2317c87f8b76a223347c8888c47161a2d4c6c48e8d19ee41ac50d8ab718e54286506825d18f92ade6238b0d16a636247468cf7149e34a45068ab318f641ac6bf8d9d14363c5c5e781470e0231f48698cf904ba11b45bb90031936056c6bb51119a3e1c046238b0d16a636247468c7b15662d5c67b906b143635fc6398fb91b3943f65f690fc960f2fc46a3505f985e196c68e8bc520bd414e68f897f189240146644ac19582336a87ec67b19b540e62368e2a94bb2974740503d975640f2814ca4b028e430a62bc57d1ba1385e5fb8bcf15a6385a646cbcf1919297669b8f58a07b23ec6c34a1f965611046ed5101949e4402868c6f11df62886288856f1ed53c063788efb192534a66948e8d20863622658caeb15de2fe45988eba9b072fdc5758aef166241047938be71f05423e4ef8b7b1b6e390c5ec8e3a9f2f0e8c8478f969d3b40fc36d8d8d94960e8c67c8d8d1eb939065e88e4098f32b4c3bc8bcf1b723dda6bfcd7f13f231e272ecb2f00ee1b726fdcdfb1ab1410e5718a1d16a538765c38a4b176e38744778efb19253c5e5708adf1afe2d9a57acad30ef23e347ba8f771ef2138c78c8f2320221de45698ae11b5e1b7457a8b2f1662309478b8b3904b626cc28f84ef0b75318e5db8a4b028e324a84bca1d15c62d4a7dcca4f141604742a18e58a1a7293c50590d29a53288c6944c679366319a62acc551c6d34a667b8add1a523ee484b8ff114362aac63d8a191d0e3e9c63181a320862b4c50e8d7d182a292c0ca8f5f028e22bc77d8d8f1a023b6447787d3199a36f464d8f0d16ee1e7c7138b95182635647e78c2f1f821de4879512194962edc7f45015975a0d9c80a4d2995ba3ee469490969fdf051c5258bb7192534a67d38c152086318c6948fcf10b6326c7868b77170e3fba694cd29170e30547868f9916ed34a664d8a4d1b7a0c1c79b8c929fdf2b4c50e8d7d1f8e33e47e08efb0ef223bc6ac8c2f21e5318e60a8bb3175a326c5bb8f0d95e22bb4555825717d643fc4ef8f0d1b6e362c6df80ad15ad3ee650d909718f62acc8358d7f1b3a2d9c7dc8ab318f6286c8358d7f16ce36748218a1d15c6318c5268bb31b7a0c1c79b8c9298c7326c63185af20062b4c3d08a1d1fde2edc5c38ad316a634a46ac878b13fe3ab44f18e6c9fdf2ddc87f80091ac239b2631cab318f6286c8358d7f16ce36748218ae3170e2b4c3d08e690386317c87f8b7719f23bec4778bb7143a2d4c4f18ead13fe) (ReplayFast.packedGroup 6 0x410c8138c9b19723e548018ffb1afa34a44398fbb19f629345678bb11a6632447ae8f5b02823bec8159049144e28a486582f9212a27fc71b8ab1032a1fa474f50cb89f643d46a48b332195409e65c90271f2a400c8218ffb159e2f3c5fb8ae31afa2bc45758b1915da2bbc58a8bf1149644c40a38cf916ee43fc12b80090d8a277c6448f251e4e3e346db8b3b15f2362c7c88ec11b822cf473e5131979e2fdc7dd8aeb15de13ec67d913117722eac6a48b7721fe00243628f2715f23e32898cfbb19f613ec5f88bcf17ee2bc45758aef162a44c46e980090d8a346c7938f8d1d7a2be459d8f811a92311407489bb18d544c627d8db117ee2bc45758aef00121b147938f8d1d7a292457c8b3b18622e9c6a48c451a8a44c2813cf952006410c7fd8cb9179e425c6c48e8d1afa34a48448c9b1762294c8138bf517da2ddc8208147192541065298bb117ee3eec5758aef09f633ec6a4913103ba363c82087d321ea3d72813ca531762409c0a38c92a04f3eec67d8d0109f62b3c5e78bf715e22bac5778bb114a6409c66c8b2b2082385c7478c4518621de44958be9151231ac81589ff174e320420a82b50a9637f27cad0971b123a347fd8d7d1972410c7ca814712fe42ac64d8b7d17da33e45bb4b7d96fa2ec4525902110e60ad47ae8fc1063a2b3c5e78fbd0cb638cc75487fe96fb0c745678bcf16f93e5684b8d891d1a3fec8218d7d1f7632e427d8cfb2156292c64d8bb110e63e545fa8d4921360c1c79b8d74a1373eec67d84fb159e3d7481590f50562426a7cacd7d1f7633ec18e8acf179e2bac5778f95063a2b3c5e78bf716d2278c0078f8d1d762dec6188a49167638cc32d8f089f2b3d748158b7d8f9e2da45be8e32a1570c745678bcf17ee2bc45758aef15562c545f890ab1ade002436289df1e4e3e3475e8b7b16762be46988f94a1672e545c39015156144361988e089ca7301c43d8cee9fdf383422d8e0a9ff72b747fd50278e5e338c8134ffb9ff63a346c48ae316a53fee6be8ae316ae2d4c7fd8fef1972410c67b8fbb1a3e33ec27d8bb7159e3c345bb879f19f2148c47d88af1df63b644778b551c4e30f45ca8f991ca603b46178fc1221a30bc15f909513fd44366a48bf317ee2bac577910d1b622be48594ffb9936294c5db8dbd060e3cdc6494cb9943a32e27f8ca551d292d9e6448e809563286450d86f2997332e48218ab115562d9c55a8d2915c62d4c6c48e8d19ee3fc450d8a1920761bcc7fd911114b21c045068ae316a635f452785731f6e353472c8d2511c609740bb90031fc233345a585f31ba6002464491171cf93f867e09089144e1f3c0a38b1519f206547f08b771ed6308487f8c370012346c7908cd1098238c45fd80e91c7d296664d8a0d0e0229642b9846d1cb144468218ab115562d9c55a8ae316a636247468ff1222240ea7fdcd2920862ac45558b67156a2b8c5a98d891d1a3fc481d8a0d197233dc50d8a190de607c47fd8efd17e22f3c6be8d1f141a2fdc5788aeb15de2c545278c6d17e22f3c6be8fbb19f62fdc3788efb149e13ec5788aeb19f23fa45bb8bb904ae43fc6a486c513be3af46db8c031faa34aa636cc7d1ace09747e090030f9e31b277ecc9b14b211b472c86f11dfa11b48104ffba0862ac45558b67156a2b8c5a98d891d1a3fc481d91119a5232e48218ae316a636247468cf7143628647e286f31f3e28342a190d50de23bec8904b3797a6301c7484cb999723a346c48ae316a532e68218cb915622aac5b38ab5166e410c67b8b5722222b8c6948ffb17e22f3c5fb8a4f16a6283c6be8af115d62ac45768c470e02051c7ed8fb7214231f46b38cf913fe2e04692900302ee2ddc87f825700121b144ef8d1b19123c8c6e58ebd16f636dc2608a15181634c46c58ec1167a2cfc6138e45080640347e04c4797e22f3c5fb8a4f141e35f45788aeb15de2c5468f8c472142359c8018fc10f9e31b27fdcd3d193531b66368db115d20ac407480090d8a277c7938ebd15f23e52623cfbb19f613ec5788aeb0de2269c77d8e371b6227fc3628ebd180e35d46a45111a086422469e8c9a997332e47468d8915c62d4a65cd04315622aac5b38ab5166e293c5db8cb91f712cde7f8903a9f870a246ed88150e763afa821d0431f862cdc50e8b5298eb31d45b150439b123a348218b0d13e244446398ab318f635fc5b387a119ee2b3c6948c471ff634646c48e8d20862c344f8911118e63fec5258ab318f635fc5b38cf71a522edc6e38b87159e447c8978ceb1b222dda6e3cc9b1b8e36f268ccb57179e3984734800f03862dec62f90fd160e2ddc64d83a311f62eac50e8d7d141e16e474e903f19f2051c45781411b1e3b6471b87d3144e27fc71380e9172a34646c8911520062e041bf8cd516a13fee5258e8d156631ec8218b0d1afe2d9c6948a0f0e2e16bc5ab8ceb170e2edc2938b850282324a54ed0ff17d62a727cbc65b1a1534665268f5d1f2e3462853cb7b21f93fde21b8ff69cc32b3c38b901ca23f398488f4d199a0234648538ce319b144465278d291b12444467590432142293c2938a0f0de2269c77d8b85173a324a888d0431b123a3467b911116ae2f3c5598c7b161a35fc5b3815b1a5234f464d8ffb1aee2d745bb5111a222410a5f3cbe719b534ee0ad8a0f0e023f6c7db8ce11a26227c1518d31022e))) (q (q (ReplayFast.packedGroup 6 0x3ab48464d8996a6362474681ef0b56350a871c14721c52cd627d8d1f1f42345c67d8b35007a32a47a28ec3176e43748838fbf115e3cdc4588f91095e0f146a4902f187e17547b34f91994a347c67d90dd1f7e36c462f88ad13be32f40048d610d8a2bfc5898e3f159e1de41588e6d1f2234ac1a1909f17ca3c9a781cca516c22ae452b8f031d863d146548cfb166a051c75c8bb119253c0e52b8f03028e3a52781cd1f1a2e350485a4f678d5a348a6a1cb611d862ae481b512995c62de41e98cbb22523d02871cca519f62d8455c90e3199a441c6a18bb71ecd438e8718f029a872b8c68b910717723eac5a98d891d1a07bc2d58d0ea20b32945b08ab9174a44146528ae317e62e945f08a1d21ba295c7818ccd1a2e441c01e8fbf19f62d4c0a388af0282363c79b84fb010e22c46a48d430d5a2a0c5e08c3f1ca237fc6f98ed3205e30bc0e888211862334c65f83b91a49350e6528cfb188a348c6a185d520ea0f2c88b51059d863d146548cfb166a051c8835117950a37ca781cd01028e3c0c5a45107807a29d286ec0ed1449366e6cd8d171a3e051c52590dd220e366c68b8ccd1696292c5568d6119123c6c5e591172209441e0048db1174a324a86ecb611572345c68f814721ba292c68b8d1f028e3a5286ecec31e8a32a46488eb89a83216c5124d9b96c22ae46cd8d1f1a822d2c0a38d891d1a07bc2d58d0f19523d147618a251b662b3c42d90b521ba416c0048c371ac232248834d9b994a2d8455c8d9b1e8a3b0c5db8cfb144a2b3c076885b20ca3efc85a84fb1a02438466c82f520962b8c5b08ec3144a216c85a8acf21c20bd40768aad1ac23c6c7368bcb057a39f461b868f0732420484a8d491e6e40bc15f85d717123562825c0091eae1e2427789f9168d366e8588ca894df182c7a4510f9506443a7c5c2571eb129b65368a6f1f1541f60a3907d1ba9291e525903c9f2b3e547114c8b980a2c9c6454f8b94962e3c0a38f611ed62e7c5cc81e71f1628045234ded8baa27ee1798d689b3b1e247ac4dc39d62370a85ccb8b00162f1443390b897ff295c01e8df29ff717541e58df29ffb39b455d8b6894e7295c24c8f6094eb295c7b04d119eb21e2473d4af58a0e2fd47114cf38e2e4392743cf4d110937ae43c8dea9ea32fcc6d849f996523a02690ca510d5a3f72639cc4318e5333e628912119462d326caccf1199a16e280aca1b14321e7c6098b95170e40546ca4ca59afa329484b8ccf1a4135f650e8d7c93ef27dc4f989a913f23d42869cccd1a0b2ae4682909699732cbc5698c650db93f7e4958ad318ca39726b1cab318f6358a7c3cf4b1f0d3e567a4852c9f6732ec7d98cbb1f2a3f7c65d8cb91d1a434c6519121143634ca7efcb571d1a330463a85ab1a9640dc7618c4318e63b0c6218fdf15fe2d8c5a68ca3197633042d59097023a3a1c7cf8a2b144e28b43bf8ae31e2e2b4c67981471a3e16e479f877914ca32845ea8b2f0c161b7457a827b17be346c77b84fd1add33ce5698ae315fe348467c8c8519062fac87f833f00121b144ef8d1b18be3ab46db84c119c233cc5dc8d11171633445058ad314961f7c3018e99183e06fc2888f6b186e29c453a8a73157e074c6178a391d0a2f248058b7f09ce36ea688c4fb1a3e16e479f87791ef22f646c58d11095e35247fe4d119a223b0459f8e4499e7292c6494fb39f6632ec7dd8c5119e632ec7fd8c511976425c5868b4d19823a3465a8ca30b562ffa7fdd06b14363fec45781411df61bc44778cc10b562b8456f8d9d19ee32d450c8a4b13f640dc1768195034637b47448d9b0a86412c28290a49ff7292c74a4cf3a242328c5a64fb396ae32d466085ab206e3b0c6218c731d86310c7ef8e8d212e3e7c5698a0b1f66051c0a08d1f1c2616e46708bd31256393413d8a6519e53ece5258a2099e739746504bff970e2edc5698bff028e22bc0a08efb1a3e3b6447785b91ab230bc3c5893119c23cfc5e9892b1eee3e3467986c51f6643fc6508c830c861b2429188fb1ff644545cb8a4517212ffe5db8a4b19253eee6218c731f762edc5258d7f19253eee4d48f1697932f545978f269d0f2d8c5a68ca31496348408e8d0f19523d147cf8a0b1cb22d7438086f1134e320c6808d1f1df62fac2dc8c4117322e745c28e9f1942430c5978ccf19f633646b98d391a553a7e5258a3714da29bc7b581e71b2d31063788efb1496324a890cc711982352a699cd3313522edc65d8a19224222bc77d8ed9198216ac56f9011001243fc64185230f3e23ec5aa8ffb172a3e646208a2914fe3a7a890c9a9224233e40328b731d0e2f2474480091e8a43fc5ba8ca89a672edc84b8b871a66051c77d8d1f11de16e450b8d59185e2b4c5328ca10c163eec6708bd3125630345ff4d33976e292c6494fbb95a630bc07a8f3f0ef243ca694c60b0db93fee3cf8e269aff3bec3788fb8a1a72d346288a1b18e6150c78b89a921a61bc477d8ff099732acc63d8cf7143632e48358c731afe367486986f11df63fc27cacd891d1a2d5c6c48e8d19ee286c5db8d891d1a31ec559906b18e635fc2a18d9d21a61bc477d8dd49973286c835854318e5425e50e9096a08707dc7b95027912639e27d1cd0119c6432c71f8fa319b1425e84b8cf71d1a36245718b52a12f425c6c48e8d204e326c82181471921410e84b8d891d1a) (ReplayFast.packedGroup 6 0x37d453d87b903a6397c51d8e1293e7280c4f98bb1146e051c4578f071e6e05045008a971f122ec44f88d8d17523a726c6cd8d207e23ec67c83a3028e22bc0a08d8f1e6e3c1c7d08ed91dba3b7c70987d300c61f7402883cd1bc236f45168a29144e389c5aa8b95153e364469190451a4e009c2b78a7914fe065c6f18e5f07c2383254bce131f422ef45c28ba30d922a5c6f88f4e9b77298c673871c98533c1c1e68d8f0fba3824705849b07c12b367d080271be306146914a8f9ace31ca82ccbb901123562546ca8d151e41625b9ca5505ce2ee47b04d6d8b5e35b2879cb291ba13ace7598c65184a1f1a51fcb491f562b8a6c9c4411d822ca473d4a43948628fc6c94a23944643ca655cc3519553fde5468ff6953b095c54e4d8395a60fdc6c14c8d986a32326d1cc111876368a6bdca51187635ea729cbf311a6394a762cb731d893df65c98f7c9427284c6f84f8f95b23e3a50acacd142930965668c2494c329846144b8394c22e0a5a5cb4b0b71333666685b893ff36ec4ff4c8b8a0e322a616c39b18594076567901c95eb301457a50b38f3e42ca730cbcf1cc1325e5698c969c772fb471d4b0b94a22c2a7eeca511fb9359e5278d669bdb19dc6f64d8d97523632510ca4b14413ede5068fb6a18729448614ea18a223a82621cbb719253f465418fd09fab2fbc7ea4f9f94323e7a7f6ca531fd93c5e6218f169627341468f81471ae93f1e6828fc716ed3dbe7758eed18063dba7f3cbcf07ee3f9a5add03516b616e258bc4fb188a33ea6cdc4fb1f4233b2690ca831a413b8e1e98ce0a12f40cc84b4b6193be32f47114d17874a38b25dacbb5030a332287dd0fb1f09408e17c8e44a06740cc56e9022a06740cc68b8b61159e3b8c8198a531762366c58b8b1316d2278c0078f11144a42646a7865b1abe3efc68f8ccd028e35d45a44a259abe28945e78db91f1a370415890b5168d2d865b090b119512d865b08ab91e8a35047614a259f7e347c0a38c929dc7345c8198d9b16c22ae47718a2520653b8e66c8b4b1dc632a47a28d5f1a823b0c7df8d89148210fc62d9028944b28745298bb1144a28ac01e8f61115e363c3e990451eb9345e8198d1716722d2c68b8ccd1a5e401452d8d1f108a051c5d8803d1b0e414c69f8a8314fa37ca59cd0331b36345c6668b39151631345948d1f028e39946598dd1186e2ab259ccd17199a34bc68f8147189242d461b8aaca16b39941448cb31cf931de5958c769b732fd417c90291b72003a819d0331b362d8455c90b51b362ce285ad0b516ca41ac6a581ef159e2da40078ce516f2345c6668d9514962b3c5b4800f16f62ae468b8d0f19523d1468f81471b66328c5b0903d20b6320c7618bef1f62196c7814d959b2a2d225bccb7907a632ec5818b01186e15bc6564d959a2e347c0a38d749673399462f8b391cd611d47ab4e6583862b3c5b44b3999662bfc4f18db11eae2f742778b39159e2ca44fc817d1d7540ce8198cd9169634046258d17216a3b8c6548ab91e8a051c6cd8b612052070c7328d9520063b0c2b7905a9b2b317c6e95029959e2da2732cacf1cc940ce8198acf1ccb366c5818b1716022c4c5b48d4f001e33947888ddd09663992819c03d2066347c0a390c4a067345c81990b52052366c6ca91051b6200246b08acf16d1365668b8a571b29362666c8b4b1a02345c0a390330ade2ab26afc2b51449440e44d8c89197a16548818d5e9b37366c18e8b7907a632ec5b08ab91b12345c68f814720d62cd465a81ef16a632448718d4a96a7347c0a390c49e07345c5bc83d319762cd465a81ef16c22ae48358d1f028e3c0c6a590e3218b292c2888f6aa1c7374c0048c891ac230dc01e90e316952cd668b8d1f028e292c5104d899b360c748198c15182228946c48d01063a2cd48194d89999a292c6c48d9519b243145a98c1d160a129c77d8a20960b2c1461a8ce71b36374c36280091e4a32246b08eb718b2366c18e8b1716262b3c5e78e6d1b523e32582ca170fe52d4e819856f216a2ec47b08d8f0fa62d4c5128b0519f6412486b8fbe960b28ac7ae4b539e0e0f340a090b5218a33ec50c8a1b1f422d4c8198b05219641247df82f9159e425483b902f213a3f644858e371cce37d2582cbbd1b25365667d856f1b2a33ec27d856f160a2c045898dd300121b146b08f191b9641d42b7872f150a414464e80871b1e421283ad07519fe41445688899186239b45248b3b013231146d78ead213a35f481787a51b9e0e4c6fb4d95a16a2ef45d88ce31b263d82571cae31b293e8e7d18ca49afb32dc6be4cf195c633c47da900aa05f2b8c8174cc395c6199466190171e7d327e5718c9e99b333646524fa19f42329259ccae316713a4e5718e929ddb2b8c7764ec195c63b0281acae319e133ee67d8ca496a72b8c5a94b7995c62de26c4ca4b028e2882862d0c520e9438e73e8dd115f60af47364b359496051c5104aad9762294c7b04f039762294c6494d9b9b363c0c6528ae31b3630ec5b08ab9155a44146d880091e362f2c59a814718be22b40048cd11e321b148718a5719262b8c5db8a1d1b122b8c55c8b61176e3b0c7a28ca9173e295c62c8b7907a6345c6668d0f0b5607bc7469035028e2c0c58084af1c6238fc61b8f6b15c62de41e98e4b0ef2286450d8fe520f140d681a912915a22f346268a831fa2)) (q (ReplayFast.packedGroup 6 0x70c7738c651fbe32e46728cb311323384618877907ee309479f8d2b188a045c7e18bc71496377466c8c370d5e26748388a831e7a37ca7cdd0971ef20f4c65d8f4119be182c5978ad31a0233348698f9b18ea2f3c5708d0121a641ac6398b171352282c5478d0121a62c5c7bc83d319763d047cd8c7502b6337c3058b2f19f613ec3788efb1f2e35d46a44ae19e7e1de45708f7499bf34045da4f9ba0662c5c4d48d0121a641ac6398a0b1ef20f4c7d08c151f363eca763c9a91ef20f4c68090d3170e2e2c63a8ce11256398274fcb171352282c52586f1134e3c0477d8b8517323a7a7d2cb1702b6293c4d48b8f19f613ec5338b2f0c1614447d28f6b115e05045098ec7170a337c7cb8d49178a2ee45d14ed79a022ed2514c91d1e9143c68788b62956f2cc43058ab69f472cb47a44f9da0663de41e98cbb194631c42b78cb519ed27d68278bb11ec13e9684b8d01007a33645958ccd19f613ec53281ed194235243058f969e2b0e4c5418a51010e26746f949fb811227ea56fcbb714963d82699cd8f010e37ca563cbd5158d2b6661b8d0119f613ec01e8cd9165634dc5f981ed1a912b567bc83d31976340401e856f19b235cc65a4a6f965e30145374d378512404c69b8e7a958f1b145638ad515b23af25d7ced9175e3e8401b842f1c5e2e5c5e08db51a452b8678c86dc962f40cc58b8f7907a632ec68090d31e2e40446678009160e40cc5708d0121a63de41e98cbb198216ac6878d5119462c5c78b8ccf17923d047468ca91e8a286c6998ec295c340cc68090d31ef20f4c65d8b171e2e333c5708adf1e2a003c80880090ffe17745e48f411f423e948198d0121a62b8456f89f50c9e40440048b0717953e967d28f9d1f653e9656e8bf1179e43fc7d24b17a09e324277ad0331de9354668090d3169a314478b5057856a415a5e4d0331a02434c5598c7b161a428a836cd0119f63de41e98cbb1e8241b45688b2b1a5637447408bf908ce1aa45da8bc9163a3e0a77bc99d15953bd65708adf1de92ffe5ff8bd516562bfc5698e7f1ba20bd468d8ef709fa3d5a5ffd0331936413c6484a4399f613ec8228d751a9139fe58e8b1f165633ec73f8d2b1aaa13bc17a8d1b1ead39fe56983f719961d1436e4f799a023e8457150cd95a61de48668f78a23b1f3c88e4f9f9e8a3e7a7ebcec31e2d447681982b1223a38fc2d790110b29447656782b11c7e16546b08b6894af30dc59984b30d5e2ed46978c49154214044088b7f1f962ef48198bb518960f4c6808845150a295c64d8c9d1d1a21e468982b1193f327c57d8e3f223a3f5a64fd0670dee38fa7e5cfcb212d2dfe81986af176a312c1e98cbb1a02211461b8b7f198240ea5bfc6af176a2ccc6978c491a0221145428c371af61abc25985cf16fd312e6258a65193d2dfe84b8a6516fe2ef61588c4f9c7e130468d8f50a07740cc5428d4b16b2295c64e817718e6333c55acaab156a40ec62750f599b22d2c625903496831b040ba8a151ced440e8198cf720d6358a5dacbb5212d28de54a8d2b19f5432e84b8a85150e2d2c6504d0997aa1b340e18eed17f23024684501ba12e2c545a5901aa21340cc5e7901122123ec2822d0971a0233342838a65194143c68788b4c9b372e3c5c38ba2a09f425c0a38d01199a413c6cd8f3ea09f2ec45298cfb056a413a6cdd0972066051c68090d31f422b8c1e98cbb198216ac6878ca91e8a29946668ca11b3626a45d88a5319f6363c3e988af1b7a21cc8088f9f1eba1b5482290cb19b227ce17c8af49b37425c6cd81471a0213ec6378cfb1a0633344f98f3f146e33648818b4121ea2ef417c8b270a0e2bd436a8f29191222b473f4bbd94ca32825a0cbb114a6363c3e988731eb939fe73f8b411c8928de0a38d9b18de13ec67d8c451762294c51b8d8f010e1f4c0a08bbd183a338c5418f5d1486365c4418bfe93e72ec452982b5209d440e5328bb114a6363c3e99103212e051c6cd8c6f09f6340467d8d03199a328459389f314a6363c3e990f50a0e3544810510390e63d726a8d033028e34047d08ae307a632ec869869d1aa231d467b8cb5095e440c6e84bb5999a406a637cb331a0633ea6cdca8b14ca425c5298bb11b1e1f4c0848d51028e34044578fa11992411466c8d9b07a631bc4f98bb509f62c5c6668cfb19423cfc6a485071f460be457a86d519122b327d1d033028e34048698cbb028231d467b8e8d196a12bc7d1885508ce338471b8f409aa3363c3e98d50959b2ca46e849f39b1e1f4c5d88a5310e63d744f98147115e2b347d09045204228a415a8dbd00c637843ee8ed70a2215bc5008a171476283c0e988a307c1285e78383cd0ade363c3e98bb114a621cc7ae89f3142e018c6f09021056a28a445781471f4241142888dbd159a28046ae89f11b1e1f740a08ed11d9622bc76e8ed70b4e29ec53183e103a6283c71b8ce7147a1c7454d8a5e9abb382c5138d5d1e6e01447708edb1dae05047098b851706397c6638a9f14f23a940e98a99153622bc0a08e131412363c3e98f5b1e0e0f3479b805100c63b2c76e8a03170e37846ae8a291dbe349c78383cd02823b2c4578edd029e37d40ef8dba9a4f397c70481df1b753b7e4578a091e0e0f3479b80511b1e1f7476f8edd1a4e0b846148e5f029e378c1f08df494033c1c1e68f3700a222bc76b81411c12) (ReplayFast.packedGroup 6 0x338c1e58d77150a3e842e78fad1ec1338e79f82f919c6021c6c78f6099c732746f9872f19c62ef488e4b17a12e40cc6808ccd1aee2a1463783cb162e32742e78f3f19f637cc671872f09f637946a48f7907a632ec70e90971a0233346bb8a8518de0f2c58b8c9d0b9e3cfc6f98cfb0e5e05dc27d8de51a923de41e989a9141e3d840a08e371e562e1c5c28f01095e1b8c5af4f01a12e40cc6808ccd135235dc1bf8ca1165a307c67d8ce318063de41e98cbb19823c0484b8d01199a35dc1bf8ca1165a307c6018f7907a6313c7a8885500122d7c52b8f4c9e03326c81d8cb50b5e295c6474f2ba06634048698f7907a632ec66085ab1a1e32a47a28c751d8633dc6398e8d196a33842578855206638fc2ca8d61159e3ff48084e1d979232d42578a571c3a448480a511da06635dc7bc83d31976330468090d3193640ec88e8cb4a02b328c6a84e1d98062fcc71180051a3636c258bc0871b1e3d826f2c3cb1aee2a142ea8df3010e363c7b04cdf96623e4a6bbd097206635dc66f8d01199a379479f8c1d1ef20f4c8698fa1162e3ecc56987791c392c5e84b90331aee337c6808ccd1bca3cfc5258b1713523de41e98cbb21a63d0467b8b0d18e640548198b17135235dc68090d31ef20f4c65d8f41161a31cc66f8a4b1e560bd468d8f00a02b40547bc83d319763d0467d8ad5001232246b28b671e5935968198f7907a632ec7a08ad50012322468090d3162e26a46bb8b0d18e6282c6b28a4b1e8643448808d13200e2c9c76b501599b2405458b89a91afe2b7a80acc7517e2374c4ef8b7b001244243e78f4321a231fa56ad033162e26a46bb8d0121a62c346398cdf14963c066d88dd3174a2d5c7808fb89e57340401e8cd9186e33ec796ce7d21e60a246954d77962e2b3c7fe9097159e34046668de51e7e337c67d89e30386317c6d88f5717be13bc7c682b11a5537967bc83d3197634048698de51b1e35dc6f28f2d1e562b5458b8f7907a632ec6808c37007a15bc66c8e61202937968198d011ef20f4c65d8ad5159e337c58b89a91bca30dc01e856f19b2398467b8bff1e8616bc634912f16ae2ddc5c380ed1f3137967bc83d3197634048698d772066340456a8acf162e1e8466f8fa1115e3cdc7838ed90bae37940a08ecf1a023de41e98cbb15aa2b3c58b8e8d1e82368c84b8f7907a632ec7a088af010e340456a8acf14962c5c6668cfb1f4213ec7038f15224631146918cb516620f2c6b68df313c62a046328ca107ee34a26d1ccd91b4616bc65a8ffd15aa2cac5678b1713521b344f181c31dce31946598bc71bf615ea6d1cf7907a632ec7a08ad51656337c7468acf162e1e844d48da3190e2d9c4f18cb51d6231945e38e7f17f9379667b901519b2381c78a8d230796250c30a8e6d1bca070c62f90ff0bca2dda730c7a11e8232d42d78da29aef2b7c5238d771e8239845a68ca320662c5c56f8a471aee3de41e98cbb15aa2b3c5258cdf198216ac67d84fb190a320c8978abd1caa31747b04e6195aa2b3c58b87a11822337c67d8b631cc21c5c1fb8c1709de34aa6bbd03315aa337c58b8cf716ae2ddc38b8bcf1aed40568198cdf15aa34048698cf71ef20f4c65d8acf162e1e845ff9015206626a47f380091ac239a438b8b57170e2edc7794fe7a066374c6d88b57174a2e1c77950159e8616bc634912f16ae2ddc07690149de724c46ac4bff9a022ffc5da4dfba176309256ad03315aa292c66f8d011ef20f4c65d8cfb21a613ec6fd8c51161a2d347a08ca31de600243628c891fce34ac6228ad91d3e3d847bc83d319763d0466f8ad91a02363c78a8d5519b137ee56a8c73212e3de41e98cbb1bf63d0458b89a91416292c6808ccd0efe43545ae90d1188232d45cc8b9d1f493a7e8198cdf162e3de41e98cbb198216ac67d84fb17722eac6a48c83067e19ec0878a9c9f4b3e9474f8ca09bf740cc58b89a91416292c66f8f7907a632ec67d84fb19ee2f3c3bf90d516ba43446208b7717720cfc33d8d7721fe2a746a4815b0d8a043c7a18fe71a552b568198a4b19be307458b89a91ef20f4c65d8d0121a63e847d98f41161a2d5c6398bb714163c045474e55962e0cfc66f8beb1ef20f4c65d8f411a0233ec7ac89df1b6e39540878d2b176a2b548624ef39ba6337a70eccdf17e22f3c7c686c51b61337e8198cdf1936413c648501d97a603a480e4f8f9f1e3af266fd0331ef20f4c65d8cc119be352c8278c90a0db1abc5da4b679a023eee40a8bb49d8f314463987a11cc1448e27b8ef69f3b3e744fa4e6198a22d8c7308c72978f3de41e98cfb09f630c41fb892b188a33845e3836b1716448a66fd097162e26a47bc83d31976337c65a8d0121a641ac7638c731416293c7a08ad31d1a33347dd90d118ea359c63f9101179e3cfc66c8d130ef22cac2f98b671ee93b1e84b8f7907a632ec66f8cb51a02434c7a08ad31d1a2c5c66687a11d8e41b458b8f7907a632ec3d08cdf196a340486989a91c3a2c5c7468f7907a632ec7a087a11d8e337c65a89a919f613ec61883f712563114670836b0a9634b448b8efb0ade431270ece6118ea03b470e506d9e7e1de47308ffd18ea278c0e18ead19663384836878b19b22edc6fd8ef299bf425c8198d011ef20f4c65d8f4115a63a3458b8ccd19f6434c27d8cdf165e182c7cd87a10b5e376436689e3001e)))) (q (q (q (ReplayFast.packedGroup 6 0x2dec01e8adf18ea0be48844d8f9e7e173c4ce8d709dab35dc780892f14a22a143978987133a32727eecd0121a633dc5e48c9b161a31d46398db118a633ca7d0cf01125e29446bb8a85133a37ca780c03d1e0229446bb8a851f423f7476a83cb1be6021c6c790c49fbb3c045288d77150a3f745cf899d1be6021c6c78d869fbb340467d8a931a5613ec7ee8d49199a387479f8bbd1e0235dc5428f7907a6434c7698c31086e3bdc5c8837f0352440c7fa8e8d1a2e27fc59f4ef79dee021c6c78f2b09f6340467d8fdd1a9233346508c051aee2a147808ed3086e30c45498d2b177a2fcc70e8f3f1ef20f4c7fa8b3f20253cae2888f2a967f2fcc4ef8c5f197a22b46778b3f1c8d3bde7808a511aee2a144ce8df29fbb3c046bb8a851fba021c6c78d74977b3c0470e8a511aee2a148278cfb09f640544d48b8f141e2ef46a486771dee2ee46f28c45177e2f046cb8ed3086e28dc0438d8f1e663cd456f8e2f1ca218ec72d4a3794a22a141708df29def13ec67d8bbd1a9219dc7808d770e5e3bdc0438d8f21892ef68278c9b1d1a40544d48f7907a632ec6608d4b1e0235dc5de8a371a02413c7bc83d31976405464d8cc11a963c046668e1d1e7e434c36a800519a234cc01e8d770e5e3bdc0438d8f218934ce65a84af20da34cc6bb89a9141e2e1c5c28c1f157d34ce63a8bf5195e34048699108946f28dc6808ccd1c3a3cfc7808a511aee2a1486984af20da388c5fa8c75007a2b7c4ce8d32946f32d439789871dee021c6c790c4954329445d2803d1bc93c0601e8f01154229446bb8a85146e1cbc64e80871b1e421251bcf01146e29446f284fb1a0233ec2ea8d49199a387479f904f174a3de41e98cbb1a02434c5d58bb714ae32d467b91031792326c5bb8c750cf60be4681833318be43fa681cd77141e2e745d28f7907a6390c5e88b5f1709295e6018f7907a632ec6608d0121a635dc52b84af1c4600146578d03202a352c5bb8c750cf6056c6cf4d03800a346c6d84f01807a3c048278d01199a387479f8cfb1a063e8476a8d5b14ca328428884fb0d5a3524602899d1aee3de41e98cbb21a63eb48368cb519d6440c64d8a0f17e6345c54d800913be002c5af8f231b9632f47fa90c3142a33bc72988af187a2cf459f89ef1c5a308418a8c271a253eb627d8d0119f63e8476a86ad1a9233345328ca1180a356c6818e1d1e7e413c7d68d0119f6340c6668e1d1e7e413c7d08ed51ab62994650899d09f61ab46a48d771ef20f4c65d8cc1141e2a6c60f800b1fea430c6c780871f2a2fcc80a8c9b207632d42d787a1157e342c57d8c2a9f2b30147bc83d3197633046bb8f951c462bec36a80051ac2346c8099015193640ec6b68cb49f5b26a47d690e89e03339c6bb4fad97e64052874cf7907a632ec68090d31352440c80a8cb51a2e12bc5b04a9b95363b2c7648d77150a286c874871d10f2298a7fac4af0dc63fd26adca511aee26746ad80871b1e14447954e1d9f42387428083931da938766bb85cf14a22a147d08e1d0cae3b541e58fad21093cae4c38a511ed538767d08d770b9e2a1470e8ed514a20f2c7d690849c3b29446bb8a851da62e7c7d085cf133a3eb401e8d878a22361a5dececd1d9e3de41e98cfb1aee13ec6038c0319c2311488ec00b17163fda671d0111d070ac47c14a619d9a3b3c68e84ff14c23a0a6c8c91d1e993e7668090d31ef20f4c65d8cc10b56343c6548f451fad27fe7bc83d319f635dc27d8ba7180e300c6708c45086e3b4a750c2f91a02388c6028bb4a09f29348278bb1192527d6657800497431c5c3d08acf1cd1345e5f99012940f2c9c1e98ce113de30340fb8e470b2a1bdc6448c591cf62c7c7244d519aa20bcc50389a89aa30ebc2c382f3143634048698f7907a632ec66085ab1a1e32a450c8f451d1235447628d17115e35d26a8ca37075e35dc50785271aa22e827fdca511ff5281e6808ccd140e188479f8a3714ca3284596802308ee0ffc6178d770a4e283c1d78f7907a632ec6608bb9149627d4750851113fe22bc0a08d4b1f3a3b645c28d91172a36d45bb4d519ef20f4c1d78cbb198235446518c7114962ee44fa89ff1a95281e6bb8527141e0ebc5d04d178fd2345a5d0ca4b17723d840a08f37170a22c45d08a9ea02b3de41e98cbb2242405254fce51153e38426c8cf791b223a344fa8c9a9b232fb41e98ce113de425c5e8804102da390a7cecc231a023de41e98cbb1982434c5b18c75169a3e746a549ff9a02379466c8ccd0c423cfc011847707fe30bc5948c6f13fe43c46c8867f1e6e291a4ffcd771a023de41e990d31b621b144ef8b7b212e33844ff8e8d19ee440c5e48c75141e149c4c58e431ec22e345035097981621547c94d919aee34047bc83d3197633042d58d0f1952434c5f890f11f3e25946c888fb172a36d2878cf7907a632ec66085ab1a02434c5f88beb21e12f0e5e1837f1721387e30a8e1ea0db3404836503382623e52667d033199d448681991209f6740cc7d94b0da0662c325abd03316ad404681990109e7f3cfc84b4fcd9f9a425a660d03319813afe8198ebe963740cc58d4ca19942425a67ed03319f933de8198cf6993740cc64d4b179aee3de41e9865b02622d7a743d0971aee34046668c1f06fe39247438ca09bcb425c27d8d0119f631bc6f28d49079635dc5428ccd162e) (ReplayFast.packedGroup 6 0x31145e0904f1ef20f4c65d8c9b1d1a32d46708e11040e340467d8c6f1a563c0466c904f1ef20f4c65d8c9b1d1a32d4670802301d20a241e98ce117a2281a5d1cb851746149c5af8b93196a30345e88c9b15fe2fc46d88be913bd38467088a7f1c1536b65448dac979313ec6808cfb1a922ed40f68bb91a023c0466c904f202a2bfc5e48f7907a632ec5938d751e6e22c45a28b67163a32d450c8f9d17e22b1c5834b459a023c0466c8b27209e40545e48e8d09f633ec6378c45178234ac7bc83d3197633042d590d3051234dc73d8be117e22fac2be8f9d168a3d246518c83085e384415f83ff19c2247465a4a199aea3c1c1e681ed143234048698f7907a632ec66085ab1a1e32a47a28e891aee286c85683ff1d8a1fa47f74c6f83da34046378d511e023364594904f1ef20f4c65d8cc1199a434c6bb8d73148a2a1c650858705e630247d090151a96326c4d48e8d196a2d9c8818e1d1bbe3a8a881c1411ae93e866808ccd18de35dc7808cd91aa23de41e98cbb1f422d9c65a90d32206290c0a08bc91c6a2fc47648f3f19d62ca46e986c5212e38dc6704e359a0233347808cd918de35447bc83d319763e845b38cb519ee434c8818a4302820bcc71a8c751e7e2b7c4fc4fa19a023c0466c8b291f42374275dcae91d761b147ab4fa19a023c0466c8ccd1aee35cc5438ca118122ca42be8f93010634046668d771ae62a1c6508c091e023364594857d1f260bd463782f31ef20f4c7d08e8d19c2367468090d31aee23b44338d691dea1bf44d48ecf217136761588f3e9f4334046668d771ae62a1c6508c091e023364594857d1f260bd468d8c6f19ee0ac479f8dd31c6935ce6808c6f1aa23de41e98cbb21a635cc8818e8d196a3e846708d9d1769302e6058b290c32363a7d0cfa11a0233346bb8bc5172234047808cd918de35cc4d48ccd05e63e1c6048b291a02434c6714f879e7e23b44338d6911623cdc6ba4b91994227845c84d739a023c0466c8fa118de35445948f7907a632ec6668d77178632846048d731a0233346bb8fa1178632847c38ecf18de35447bc83d319763b2c79f90b9175e2fc471a8cf71d1a33846ce8cb4975f3e847678d771a0233347658f3f21722f0c6508c091e0233647c38b2918de3de41e98ec9175e344448e8ce11d1a33dc4fd8b291a02434c63a8dd3001232246e84baf9a0231bc47682f31f0e35447bc83d31976434c6758cb519c233dc6388baf1ae935ce5e48e8d196a2d9c6b98d9d19c23f8c5e28b8b14c230c46c7d0f319123e0a6cecc091a023c0466c8b2916ce24747a4857d1ba138d668090d313f631d2688cf4d1e9200242be8d109d933b3c6bb90b911da0bcc6808f0119b235447bc83d31976434c5b38ceb196a338467b8c7114862ebe65188af1e6e2d344fd88b116c62ebc6b48dd317a22ddc61789df0cf62dec7214ecb9a0233346bb8fa1178632846048c6f05e6283c7808cd91f0e3b2c7648d511652413c7bc83d31976286c71a8d771a023e1c6668fa11786328463782f31aa227e456f8b87181235dc5078d011e0233645948b85183e36748794e359c6a34047808cd918122ca463790d31ef20f4c65d8bdf174a363c5f890f1115e31d401b8ed919ee36d47468cb5172a2d9c5504e359b6238d43628acd212e3e4c5b38b5f1862119c65a871d07fa298c0868fdc9b3b3d2c44d4adf97d634047808cd918de3de41e98cbb16ce32d467b8adf16ee22bc47d82cd1db2148c5aa49f99aee34047808cd918de35445948f7907a638d45668b6719d638dc670909713f21b146ce4acd9a023c0466c8b291ba138d617a8d1b1b613e1e7d08d0118de35447808cd91652413c7bc83d31976330466690d31aee40546a58c9b13523a3465a8a0f16ce38745e18ca10b0e0bcc6ef8c091d473cfc6ba85111e0e3a8c6108f871a023c0466c8b6702b61f3c71a80c719662b327c3cc75170e38dc5c28ce1183e21547c34ddf93523b3c6808c6f1ef20f4c8698d772172338460589fb18ea056c44f891d1bbe0ccc0638e39158a39024fdc8ed13f635da70ecd0118de35447bc83d31976413c64d8cb51d1a434c6608d4b202a3c0466c8ccd1aee2f7c5f08e1d174a2f845ef8d011e0233646378d511ef20f4c65d904f193632d45b38d77202a26a45078e8d1982352c5948ccd17da2ddc4b288fb148e22bc79b8ed9116236d45cb8b95153e38bc61788ed1e7e38dc5c28ce110aa3a1a70ecc751c3a3cfc47689fb93f6022479a80ed0f36387c3fa8ff29c3b26a45c38b6716522a866bb8a0f1ef20f4c71b8b8519c221541e28e869f4305046ba4d8f948e43c24fdc8ed13f52b7e6808cf7209e326c8698bf115be31d2780ccfb1aee13ec5428f01125e363c6378fa11a02363c63783cb1e0224bc0a08a511aee2a148278f7907a632ec6668aa1007a35ec6f985cf0e5e3cfc70e8cb515be291c52b4e1d9aee363c6378a851e0224bc01e8d7b02ee2a840a0904f15be3f727d0cd490cee3fea6c7cf01125e29446bb8d01199a33ec27d8c451b1e1ab433b8fa09b1f35246c78d011e02050482790d31c3a3de41e98e8d1e0224bc5288d77150a2ef47bc83d319763b5465a906d095e3404780814114a200f47698cfb1a56224c2578f29115a3912769cbb5180a388c5d28d86977b344c43c86e9007a327270eccf719362fcc6d8800913be)) (q (ReplayFast.packedGroup 6 0x16543ff85dd155636f417c8bcf1c86410c7224f65a03641845d88f649ee7352c7e34b3797ee2c4c5788aeb166d3a8660182b11d4141868698d2f03aa20445574dbda1a62dbc2d58d0112fe3e9c6de8ec31fa63a2a6d3cb131b4e2e945f790609b4f2fdc58985950ffe17745788aeb1556369c17c8bcf1d22390c6018e9319de3dcc0fb8e449b4f434c680866f044a3e9c5b78da719463a2c7618d071a962eb47d38da719463a2c7618d0719363a348698bf704de2c4c680822516da0f4c5788aeb15da352434c8e9318063a445e98ce115ae395c16b89ef101a20e46c04bad96ee2eb429190b31ce141868698d0112fe2dbc7e38d4b149a4182677c26f1aed40868698d0112fe2dbc7e390211a952b5e5898d490d323a4c60186d50bba2aac0228ad70ff633ba6a4c26f0bba2c4c5788aed155635226d3c26f0bba2c4c5b683d319762dbc2d58af115da2aac8908da7149a320c6a490d3162634044bf8d2f18363d8c34c8c491d26204460182b11d42406a6a4cd8b1b7e0b5c56b4ea196523e0a7eacb1321a634044bf8d2f16de16ac6d38a4d2256320c7b18c1b02123f546245015a1a6340433782252166304a6bbcb130d323f527bccbeb1f1528ae57f8aeb15de360c5698f2700122dd474950f995fe2bac5778ad30ef23c9c7ba800921f12c4e8698b1316913b8e8698d2f16663124680884514922ca480d85cf1615432e8698d01108a2c548658d7b203534ae780870113522aac5a68c511a562d8a7fcccc31ff23b8a851c15b21f937be5068dee98f724ac7ba4ab3956631ec58690a29ecb3d945158f5c9a573ee46394cdf87ee337a827ca0b0efe4352879cb4d18a23c5a822cbcf0e2e38ca734ca0d0efe37ba847c67b04ae423c87f4ac18e2e2f3c5678db10012277c6b08b7b158239a2683cf0112fe36f2676d03519da40646838c4898973c040a38a4b1ebd3f4e6518f01028e3f4a73dcfa7169a28745da9035147e33345a58c050a0e34bc5938c49051239ec2be889b1d623d2465e8c0116c6310e78081471496310a600caf50cb604c46004eb98daa32245da8b270a0e374251fca3f19f52dd62778f56995320546e84ac78ef22b4c5114f9f96da26a47cf8ac719522dd47c58eb8a0bb13dc2808aca951b33ec5468ae316b641746974bb598962ed2637c6af18962ed26d3cf0112fe369a780cd0119f63c0466c8c6f208a43cc644904f1a562ca46e8504f9a023c0466c828921e632246808f0119b231bc8228e7b164e2ed2879cc6f00121b548798bf31b6143ce8798d011e0233646379045209e3de41e98cbb198233348698d77202a352c64d89a918ea3a345fa8ea11a923cfc6178b170cb604c465a8ce10ade105471b910ca1832c9471250f39a023c0466c8c6f208a43cc8608b291ba1430667d8d2b21e634047808cd918de41145da8b27051239ea879d04f21e640544d48b871aee283c7bc83d3197633046a58d011e0233646379045199a15f48608be117de2ddc88a8c1f06fe32845938f48a183226c65e904f21e640544d48b871a9230bc5258bb721823562879cc6f17e636c46378d011e0233648228009191243cc6378bf313be32f40048c891a023c0466c904519f634ac6228e25180a2ed2622cd011e0233646379045167a2ed45938e7a9a9334047808cd918de41147118c05176931be637814109f633ec6ba8d4898df35dc27d8d0119f635246378c45179226a47668b8f1e0233646668a0f1512413c7bc83d321a607b45e18ca1164e44745f08ceb223a2f8427d8d0119f635246bb8c6f188a2a245e489a903da2f0c6ba88af1db214446668ca1171e3c0466c8f7907a632ec8698bc117d63cdc77d8cb519ee31d45bb842f16a92f0688e8be109f6340467d8d491aee31bc6228a89179226a40f68bc31aea22bc7808cd9199a32845938bb9171e2f045df904f1ef20f4c65d8cc121a6352c64d8c75215a366c65a8a1316ce30645148103174a21ba675cce11d1a33dc64d8c751df62e1c6758b8516ce307c7a48c5696ab1e7c2918b549df7447427d8cfb1a9235dc5e489a91aea22bc76c8efb0a222ee45078a190a4e43c474d842f172a36945178e289e6f2c9c5b38a2918ad447627d8cfb1a9235dc6378c45179226a47668f7907a6447479b8ce0a23b34047808cd9199a35dc27d8cfb1a9231bc6228a89179226a40f68bc319422c9c5c78d2b209e434c7468cf7193631d48568ceb16ce34da766cecd1d9e447279bcd01199a35dc27d8cfb1a9231bc6228a89179226a40f68bc3194230346ba8f370bae3c0466c8b2717722e3c6d68f3f1a562f4c0748e871a8e34dc3628b1f1d6a31647248e4f04922b6a743cd77141e34047808cd9209e3de41e98cbb1982434c6a58c9b18ea42b45c38d59196a2e146178b671d0d2e3e6808ccd1aee13ec67d8d4918de31145448bc9135207b45e18ca117aa2ee45078b8f17822efc8278f7907a632ec5d18d77179226a471b8d0109f633ec6a48c6f188a2a240f68bc3199a32845e4815b1a023c0466c8b67164e13ec67d8d4918de34ac8278f7907a6323c5938bf11a6d323e64d8e8d19c22474606889f191d2e8e5d18d77179226a471b8d011e02336427d8cfb1a9231bc6228a8903da2f0c6ba8f371e0e0f344588ccd19422ee46d68f3f1a56280c7088d01199a32845938bf11a71384627d8cfb18de) (ReplayFast.packedGroup 6 0x34be697901b18912b2e1b98f00a19721147804d7b85323c0264ec7631e012fe62268f0096df035c7804aeb92fe3c02578c1471e013e9e1128f00a1f71c047804e0f9a36374a568cad11ad92cc61fb8ad31b622cc470786c496632cc456983f721f530b65f98db0a1e743e48794c5398a6439270dcbb114a6324a6c2cb8b14163612827d04f18e5325e0ad8ad3179e31e464b87791c3630b25b6cbf11f612c4e5f88db09eef2b4c7bb4ab3a1f22aca5a0c1170be62d02741cb2d05623e4a545c00915162f845ba8e93165a3a0a545c0091b612ca66668f3ea1a70d0c2e989fc9b4336848724cef99de0ff2680ca8510f20ff2677c5890e39406e5998c4ca09b3c04422904ca1f343e480d8cef1912340461b8dd119de32248698d2f165231345458c49051239f2680d0d31a02051c86250f9949643e458990d31a0221140a38b6d07a632ec6978fa715e22bac61d803d16de2fe45b790d31a0200f452588451506267464e4bf9989a2fe45998c03189235ec1e590cb14922b2c8308aaf2242326c7e68d8719463d042338ba5176e3a2c7c28ec3179e3be25b7c03d1496434c68088451a5e2dbc6248b33189a2a0c6f98a4721f22c4c5b683d319763e9c83088b32242326c7e68ca31e823a2c53a8bb71d860be46464a75a1a6340401e814714e937ce4ce8df296df291c8698d0112fe2a2c6268b6f176233225b7cb1318062fe487c8b6d07a632ec5b78c9b1a963d045ac8b3115de2ad4352833b1f9a32d423384af199622b471f4cc9a0c23322577ccef15d62bbc5688f26948f434c6808147007a291c52590f9162621145b683d3197634bc5b78e910e5e21e47e6905f20c220cc64d8d4b20763a3465a8b771a2612bc64f88931c8a13047788d76993f31245458c4d0562327a82fca8521a63404422899d1be533ee82f8cfaa0e341c467d4d0d9a1a33ea7d4cfa919f53eae7d58cfaa1f32c4c8698bf315fe33bc68082251f4e2bac5778db10d8a43e47e68add1b1633dc5ac8af921a643e47e68b1317e636c43628eb715fe34043808af115d63c348448bcf1ace3af45088c03180e2c3c8934f0d9b1633dc56e90f91f9a3e9c7868b571f9e40545bb4af9956a2b3c7938af91f1a2e345e78f0d16ae3f3c6098b769b1743e47e68b1321a62fcc6c58db10d8a2db41e98cbb1d1a3d045158d831d5a29245958c4d19c2406c1c987cd20d12abe8698d2f0a020e4c55750f996262fcc6c58db113be36dc362836916da0f4c65d90f91e8233dc6828dbf1f8d34166388ca31a0a347c7d38e8b18c63b0a87cd0f915f62bb45898bf31b62317c45686c519623b042778add15f239e287cd0f915de2bac57f8cef1e4e2bb45898bf31b621b1456e8ae920ce3aea576caff19de2bac5778aed15f62c4c6778f1b1ac22aac5b48af91956288c2578bca95db2b3c7934d8b96262fcc57f8cef1e3635845758aef1556362c6d886c5159e3c9c57c8f8d179e2bb45118b69095e2f2a576cfcd15da2c4c5f98d8b1b621b145678aef15d62bfc6778f2715f23e345e78f1b191235845558b291d820a246e44aeda0363a465288e909b172b746778d8b1496339c58990d317e636c468d86c51e3e2dbc2d58aed15de2c547868c1d15ca2c4c5f98aff15e22bac6018ee31d7a2b9c8334ae5989a3b0432b84ef15ca3dfc14485bb181e3f4c8698d010e023e9c7458e891d8603b46f78ab495cb434c5898bf315fe33bc6808af115d62bbc7938ae51d7a2e9c7e88d39203530768698b1317e636c43628d8b1e1a339c4ef8cbd19de30747928d2f16322c547e68ebb1666300c1588c49224a406c1e58b7f197a3c4c5898bf319de3c9458c8b15095e1fec7318d151c492dfe7118b7f1cc53aee5898bf31b621b1462f88ad15fe2bac5778ec109de3aec5898bf31b621b1476084ef18be22b468d8cef1e3e3c745768aef15562c5457c8f7f051216ec8138ac89d773aec73cccef1e3e3c745768aef155639e467a8893159216ea6c5cb1321a62fcc57f8d010e022bc45758db10d8a362c7458e89156a28345278bcf023a3af46f38c031ace05dc7608fcd203634e417c8afb15f2288a6c5cb1317e636c4362836913be36dc6df8b6f0b563f4a6dfcb1317e62bfc5788aeb16322bb412b8d771b7e362c0208f6f179e3af2748c5cf150a434c68088451a5e2c2c6248b33189a0e4c6b88a711bfd33be589800919de2fd46d88e911ee63f345b78fc720420ad46a54e91962633bc5fa826f15e22bac6bb8e9317ee2f3c6018e9099df3dcc7e6826f16da0f4c65d8cef17de448415a8fd499df3e9c6518e8b1d86434c6318d0097df00245898bf31b613dce0048b131ee62fcc6d84f7395ba434c5898d0112fe3dcc5f78cef1a921a647498ea12036294460d8bb316263dcc5f790d319de3524697869918923a4c750901b07962bb41378af115ae395c16b8c3d1a022db44f78b3720c2444a59bcb6d1ee62c4c576826f15e22fbc8698cef15ae395c16b89ef07a62cdc6708d490d323a4c60182b11f062cc461e8da71a02180c65d8fa716de326c6a58fc5144e28b47618f41101a3a147ae84af196a407c2688ab09ebb165471f4bb39d1a326c5ab906117663d72677cb1317de2fdc5788aeb179e33bc7488c031d253dce5b78f7316262fd46de8b6f1a963f1a7b9cf7321a634044bf8a4d1eca2c4c7508e931626))) (q (q (ReplayFast.packedGroup 6 0x174c27e8d9f165e2b144c58e211ee238cc5f08f49003639dc7a98e969b3f367c4fe8e2112aa1ebc6eb4c67996a319c6728b4d18a243cc5628ddd0c1629a44fb4c6798ce2f9c6b58ebe9ce739cc6124d0198ce367c75f893921a62bc2755cbf7159e43cc5d089e303862d348538bcf18a22fd47558af31f1e301453489f69d572fdc5a68c5115e229a44fb501fa06a43d480f8cc299e31aa477681a11d7e2bc65ea8b2f15f939f66ba8a3ea1ef43cc5d08ce7038632cc60a8c11169a3b1c50e80e9056243dc1e98a8d051239f47408af119e232d287bd0f31fca26a261ad0f31352283c6188a1d186a43dc5288eab1a0241341e980e91fc543de87989a9141e30c450e8b4b19b240d41e990f701d20ac47f18c4d151233ba61ad0f31352283c6188c11143a30d450e8eab07a62a1452890f3135230c44f88c9d2036443c7fd8d2e993b327453182ff096a3cc48388a1d1d560f4c54290f3135203a41588ce11fc62e2c7fb8d0d1ff62a42838cf3f0b9e41c47008a711bfd32765428a0f193a38242e78fe3203a3cfa61acb4b19b240d45a483d321ee30d407482b119c23f8c6268b8b1b8a3b34262806d146543de66c8b4916963cfc87b90b9010633827fdc0a91ff53aae5288c31206a28fc8878b5b1a5e0ac42ea83cb1d56330a826c879209a37ac1a4907118912c464c589ee9cdf39bc5888c3701fd417681a8a3f16b62bc48878b4a98ef2fe463b50f79696336479f8b4921ee313268acb4d18862d8a62ac5af18aa2b42712c8090a5a388c712878f1a29297612b85f314b92a0e3718cd6a03f261c27b901f150634bc2c3905ca03f29445858dff072634ba5ddd0f3169a26a46288bbb203e2d8c5f88c53143a2dbc51f8b4d21e626a45dd901f16c633c45fc8e0f05ea3742629d0f518a62b046394c53a1e631fc4d44b6f969a43cc4d48bbb203e2d8c6288b6f04ba31cc38b8c5316252dbe5dd90f3075e2d344d4901f16c62fc42938dd30012277c5bd8b6f185e3e9a5ddcb4d177643cc4d48b871ff12eee5b18bf117753fe67fc906f147d2eee7fc8a3f21e626a45dd8b4d18a243cc4d48b631c1e36c456082f50012277c6398b7b141631fc6c2904f1f4e440487a820719d2335c85d8f4097772e1c5dd83ff1ab13fe65a68c5121e62fcc7fc8bf321e630546958db1159e00246b08ffc9ff32d8c6d88ac10012277c6398b7b209e0be47d3506f97760ffc6ac4d2d971610dc6964bf98a0e2ed286acba51ba92bae2838b2b1ba12b8e50e8ae2a2572874571cae322562baa827ccc3209e0cd44d48a0b21a9413e66189a9141638aa7a3c00503d630142838b2718023d1a578c815176938ae3bf8e2a9c372bc470d4d859b0a3c0287dd0fb209d33be5fc8cee9a032fe468050cba19641ba746ce8d1af63fe281cd0fb2071442687c9108a0bb432c82e4ffba1963fea676d0cb19d927be4f78e8c9f4f43e48844ef5a1f23bd282ccfa720b12a3e87d8a8ea21f443c78050c595e24312575caeb20ad326e7308c9a9fef35ec7fb50b99af642e2755d0cb1d5537b65658deca06f43e481b4d21a196348283ed07d1e0137ae8658dea99f735ec67d4a2195e2288274acaf11d2930e65758c389bc343ec6f04fb9a1f63ee2850d0fb2141440687d91009f6f43ec7db4d3b9d1a34ec78050c395e2430a519cbf91465407e80f8f009617432c5855001a1f6400286ad0fb21a938ae87d8e2aa1ef43dc7805011a1f2404267ccaf119f13a6674c8f009fb73f6c7804dc59af63712674cce91d1933866708e8c9e833d0464d4aa7954e326a4fbc9f71f5d3afe87c8ebe963743e458d4eaf9d5e3c026bacaf11ae9344e6898e8c996b32d464d4b4da1f22d326accfa71ab13f8e7f18c9a9fcb326c7f28f009acf43ec6b34c7da1f631f2649caf1192537565788dd49ae3432c6b84d2d9af634b2648caf119213db65788f6c9ed72bc47b54c9d97f2090a704cbf90e3934766bd8d1c96df2dbc7044e03993a380a700d0cb1c0137fe8658dfe94ef2fe41fe4c7fa1f631fa596cb2d1769312e57890c29ec31abc5374e69a1f639a2746ce8d193529365958dd11c1e0bd264dcc9b17622932666c03d19b12f9e5f08be69a5f34bc6664a4d99362bc45268f6114ee312a853c71717422f3c853800e9937326c5788d6315661e8467b8acf1cda070c62f90ff19f22dda6b1d0f921f62bc47808d63161a31cc527906b141633dc5598c7519f237e472c8b770e6a1eb45f68f5f1ed63fb45cd8b9d186e29ac64d8a4913ae3a6412b8c1f1c1e3e2c17a800913be37446db8e3b16962f6c7a68ca0a0d743ec87c8d63161a31cc5278a0b18fa2bc487c8c751ac62c345598cf718e641ac64d8bf119f22ddc8478a0b1fe20cfc33d8a9d21fe002436282571e3e277c5bd8db71c762f6487e8abb14ce428c5ed8c8906d22bc45278a0b20c230dc51c8a49186e275c6e88b4b1e7e328410390cd1b8528e651c8dd494cf43e47808af11912282c5338a6d16e62c6c74c894916461e9c5ce8d93169229cc66c4a399e0243e45cd8b9d14723a642dd8c1f167a2c947768fa31d7d418657890c49fe343ec6b3506b88da31ca6b1d06b1ac531d657890f9161a33dc6398ff118e941ae87c8cf720d5312680d8f3e991712bc645501b969233327d4cd7b1a5a34745e28fa898f72d246068ccd19412f4e5698bd318f5) (ReplayFast.packedGroup 6 0x33847568bd3125605b478c8fa71cba081c7e54c79996a056c63c8f3f16962cac69c912707ee3b045678add17e21b146d8512795ba2b3c5698bcf224d34b60058d2c9f732b3c87989a9225a3f6c6704cfb985e33ea5b1cadd159e2fc41998c5f1b612b3e5a68c51159e43cc4d48b4d1f722d8a567cc73159e2b746b08acf21e62f7c7fe8acf13c62bfc7c64d619b6200246b08ffd21e52bfe0e18c5f13c62b3c56e8aff1b623d5c5ba8bdd09fa3b0459d8afc9a6b43cc0ad8add0f9e374c69a8b6c95bb2d3456e8c4316c52b7656e8cbb07a6287481a8b1d198630545a68c511c5631cc5288b4b179e43cc38b8add19760f4c50e900b206a35d480d8c0517ea29a468a8b4d18a230ec5938bf918ee2e8473d8f4702622a546578dc321fa3892528c5cf14a226746b88a850b9e2c2a58ecadd19760f4c50e9035182a2d346288b1d18e6295483e89f3169a314458e8c73182a05dc865507d969632ec1e98a1d20162c9c5a68c5118e643cc4d48a0f206a375483e8fdb1772307c66b8c0d203527ce56e8cbb07a6287481a89f303da406a4f9ca1d15ba32ec1e99035007a2d2c50e900b1d7227ca58ecadd19760f4c60a8a1d206a2c745a58bb521e61c5c6798fa910f22d3c1678e6b13c635842ca8b5b206a2a4c690902315192d6e5ad8c091d05408e449902320353ea656e8cbb07a6305450e9035163a3ea45a550cb982a432c53e8f6a99e730dc33b901b17ea301417c8e230daa00146579108963b2b7465d83d3176a43cc38b8b271b422c7467981c319663a044f18e8305122a325d0d0f315ea1b546b08ba0981b30345fa85072065305668a8c1514422a9a60acadd143a32ec1e99035169a31448798bcf15a630543bc8f771f1a3dd45bd89e3174231cc6ba901b05f243548844c159a2a2b7460a8cfd19760f4c5a68c5121e6330c827912b18e6352c8538cf916ed305660a8a1d19760f4c81a8b4d18a243cc4d4901f15a62f3c50e8cbb07a640d45a68c5121e626a43bc8e4d1f1a0bd44f18ba118e6282c8808c7f169e42ec5a5501fa03e413c6398ec70e2e31dc618892b2036335c23b8bc517160dac68e4d1595ba32ec1e98d15176935c66b88d2e9a2b287456e8cbb07a640d48798d151552406c6028d2b1ada43cc56e8cbb07a6345450e90351552406c6028d2b0b5e2d340078b7b1c66310c5b14e33979e2fd432d8e329a572d3462890f318e634ac82790d502b62f3c3e78e3313ea388a554ca1d19760f4c81a8b4d18a243cc5548a1d19760f4c81a90f3133a34846978b5b19da250c17985d51bda30247578c3322263c02619cc2f1866127c3888cc519862d3c3da82b11b32096c71e85951e46372c50a8e7495532d2c5938aa915262a341448ddb05ea226c6578c5b19ca35b46398d2b209e056c79787cf1f912aa681a8d2f16b6250c2c382f3155230245938e830afa32a2554ccc30c2a23b47574d6d959e35b268aca1d15ba32ec1e990350d5e35d480d4fa994a226748654e2ba1e626a450788e31c5533ee67d8a951f512b7656e8cc1169a31448798d15179e2aa46398a551cd23edc7be8d1521e6325c68a90f31a763df45a68c51155231cc52a89a91982413c1e990fb1a7a352a87dcad321e626a45a68c5118e6282c5e78cf921f631f45bb8bed0cf60cfc89690a31ef633843ff8d1317163c64791809b1d3230945a58c1f16e13ede5108cb49cd33d048508cb51cd243cc5a68c5118e626a47db8de11a953ede3e790f302b626a45a68c5118e62f3c67c8fdb1f6e2ddc5f6867b067e43f47bd8caf19d213040748e3e9cd3413c1e98e6921e634f44d44e699a9633e47db8b771a262fb433d833f1ef534ee7be8b4d18a22aa46398a5521e626a468a8cc1214232d469d8b4d18a22aa46398a55023a39a468a90f31352428465a815b20023df45058c15143a30e481c8b9f174a2e745dc81cb18f2304474687ff19a23ffa69dcd4b19f22ddc5f68d3b192e413c1e950fba1e626a45a68c5121f6325c79f4f7d986e4312608cb4d18a22aa463990f31352282c68a815b18f23ec432d901b151e3cfa554cd15179e30545fb90f315522d346088acf17423b1c85386cd13c6003c0e18d6118623df45bd8f11196633c468a90f31742003c65e8b7b13c63adc3668ee5194e2aa46b090a71efa30546088b4d1d8e1e8438b8bcf17ee31446738c3517ea336c8228ac302620be45878b3318063d546848ebd13ee2bcc2dd8b21218130d66738d1521e62e840e18cb3182a30445a68ec71862316c36687a10e2e2b3c5fb8c3521ee39f41e98d7520363cfc5ea89a9141e2a1c1bf8a7719de10546898b4119692f566508bd5164e2bf48038d130162158415788a31c06308418a8b1121a533c67a083f70ef224ac6788eab18ce39bc7768a9519e231847738ca721e61e8438b89a9143a41741e98ce1171634045628ac3131627bc7028ac517aa182c58e8c550aa63e3a702ce05189231942a988d51d7a2bcc57b85bb11322d0c7394c4998aa307c7d484ff11ce3122737ce6f16563a02633d0f317421b3438b87a113c6003c5bd8eab0386319c6118bf7159e43cc5d086cd13c6070c60a8c11169a3b1c1fb8cf112561de4659800f1e1e2dec6188c5b214e1e8438b8bcf135228747768a951dd6287c80f83d319c20dac5c58fa908ee152c6244eeb9dd63ba46308ebf15e2)) (q (ReplayFast.packedGroup 5 0x33042d5903714ca35d4621901b16923b0c6508cd9164e20546d0901b194226a45478fe5165231ec6c850c595a226a48628c3717e633042d58ab71fca3f4c6038b611ef12b4653490c315a226a45328f61225a29947b08b4b1fb633845958ad3186e07b47ac8dd1181613bc7494ad395a633042d58fdb19c20a8c6418bab06b23db25a5ccc10b5640dc66c8b4b16922ee46ea8c731d862e1c6ac9059185e2b1c79f512d82b644b46708b8b00162fc45e78ad31b622cc436289df1f1a2dec6188cfb1f613d867b08b2b073238946e88ebf0af93d865a58f6119412b4656889e30386317c6d88b7517c2337c7604f619ec230143578d16949b29346ba8a651e82430c7d58f4117e62c6c6d84faba0362d247d58ca119b220546118e1a949b288465a4e1b949a386a87cd0f91e2d2ca65a48a8b1651320e5958c8317d63de452e8d390d8a3acc30c8ec09b432c9c40a85af1b41308e6118fbb19753f4e7e990f2997732ec64d50f9997643e46675121997644846514e1b9c3643e47d94ce19c3633827a0ccbb1e81330665d8cc0996b32ec65a4c839906328a7f2ce1b1fc9321665d8ca3198216ac6424e259ec2389258dc0090d8a3d8458d4f59997630dc532856f196a3d645f08bf320362d246508ccd165e182c7a5889b19512ade70d85811fc93d6665d856f196a29a461b8f5900121b1458d8b2f1ec22adc5a48ec11a6e333265dccbb1c370f4c70d8d75147d386e6518a211c3631c468d8d4b19fa2fe46378bb514de15f457590c321e9346e5fc90c321ea2ed468d8aea9c4b301468bc6c517e63de468b8e2497f32fe486190f497f32fe46ba8a3e97f32ed45fc8b271ba2328c68d857d1d62226c65e8bf9180a2c9c7a48c0115ea0bd477a904f18b6330c6388a2118862d946398ae31a9635b467e4d1b85ea346c6164af5976a35d451f8af517ee2fe467c8a4b144230145938eb91926324474a8ba519163e7c7118cb5154e3f6c5414af585f22ed475c8af496cb3b0c5718b649d2732247494b6596ca40da651cca321e743cc4d48c4b169a31445678c731416359a567cacf21e61c5c8728acf15ba070c62f8b1298972b3c56e8c4b0386317c5894c4b989643cc567871721c9312e56e8acf17e2312c87989a9143a31e41e990351776330c87a8dd31c1e34d400489df05ea32d45bd9109185e081c66b8a8d203234b46a98aa6951b2b745678dd30d8a2a3459682b11f2630245da4c79969a31446398add159e2fc462590f3197631e465d8b4d18a231cc5278b631f722b748798acf02b626a45f88d311fc9293e65a8a4f214131e67a08c7919763d045698add21e626a45678bf11b0a) (ReplayFast.packedGroup 2 0x1762324c529912097632ec4890d12121f23304808800917e235bc67c8c849983448466085ab206e310c7eb5121a24229a45688a21196929a65348a4c95a326a456890c517e2056c6d889df16f634c47f250c5a18a430c56889a9141e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000040181012000000000040480000000040400820480000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000040181012000000000040480000000040400820480000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ _s 14 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j19.mpr trivial)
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
  exact peel_all [8,31,34,41,47,58,66,103,106,114,157,160,168,175,176,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b15,b17,b20,b23,b29,b33,b51,b53,b57,b78,b80,b84,b87,b88,b93,b104,b117,b121,b128]) rfl
