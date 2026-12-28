import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 58384737)) (leaf 4440573)) (.fork (leaf 44535388905489) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 25840603766799) (leaf 55433817)) (.fork (leaf 55073325) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 99517815234611)) (leaf 250)) (.fork (leaf 4235779) (leaf 54893079))) (.fork (.fork (leaf 122) (leaf 124805778268291)) (.fork (leaf 66526426767385) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 643)) (leaf 4456879)) (.fork (leaf 44) (leaf 69825364353055))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 52228882915351)) (.fork (leaf 635) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 841863304062557166928214392852)) (leaf 25839664226311)) (.fork (leaf 4407711) (leaf 62127843434569))) (.fork (.fork (leaf 123709622493337) (leaf 1228113899115955196763739390064)) (.fork (leaf 48934106603603) (leaf 53328528744465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 128107668906183)) (leaf 45631544647683)) (.fork (leaf 136905641205941) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4563499) (leaf 62128917192781)) (.fork (leaf 85214231748619) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 871577492225609516479219892256)) (leaf 4489727)) (.fork (leaf 120406926319643) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 136905372803241) (leaf 4588013)) (.fork (leaf 457066963705) (leaf 1218209169838954549289179250796))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4374849)) (leaf 101717107974313)) (.fork (leaf 4571549) (leaf 125906229502117))) (.fork (.fork (leaf 43756789853) (leaf 69825498701855)) (.fork (leaf 4424161) (leaf 52642485)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 87421577486363)) (.fork (leaf 132506789388457) (leaf 56695539))) (.fork (.fork (leaf 47834058006599) (leaf 140204578693311)) (.fork (leaf 911196408632676376074215096368) (leaf 70927023808609))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 69825364418639)) (leaf 140202833862815)) (.fork (leaf 457201197817) (leaf 437737251523))) (.fork (.fork (leaf 67626072629275) (leaf 35737416605713)) (.fork (leaf 4243835) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1188490447982663666200514658400)) (leaf 452368769771)) (.fork (leaf 128106594902153) (leaf 65428391780451))) (.fork (.fork (leaf 134702591025205) (leaf 4424141)) (.fork (leaf 4407759) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 99509896421429)) (leaf 62128917192777)) (.fork (leaf 99516339658901) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 476933612333) (leaf 172)) (.fork (leaf 1129071441495703231432567619656) (leaf 4358523)))) (.fork (.fork (.fork (leaf 601) (leaf 470758843163)) (.fork (leaf 931005867408065628105368862776) (leaf 43433863553039))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 140200551833775)) (.fork (leaf 44535388905541) (leaf 673482905652448238364382052364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 124806046703747)) (leaf 51944013910)) (.fork (leaf 99515801968661) (leaf 58384657))) (.fork (.fork (leaf 55450203) (leaf 43488321625)) (.fork (leaf 56628003266567) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 585)) (leaf 671)) (.fork (leaf 70927023825015) (leaf 62129722662957))) (.fork (.fork (leaf 55614063) (leaf 70927023825007)) (.fork (leaf 57645927) (leaf 4440571))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 62129454243913)) (leaf 52231030431771)) (.fork (leaf 45636067449) (leaf 139104933028021))) (.fork (.fork (leaf 17044108140551) (leaf 62129722466349)) (.fork (leaf 4522421) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 54680061)) (.fork (leaf 4424181) (leaf 4391293))) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 112711552966797)) (.fork (leaf 56171187) (leaf 4563499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 125908377215173)) (leaf 1084509830362490931464203714614)) (.fork (leaf 96214716899367) (leaf 139105066262651))) (.fork (.fork (leaf 53598585) (leaf 822053845287149898848545570828)) (.fork (leaf 58384761) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 132507057823917)) (leaf 4596271)) (.fork (leaf 693292364427837485998026178580) (leaf 226))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 693292364427729395758477246472)) (.fork (leaf 139100905971885) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4440525)) (leaf 673482905652376172523805573128)) (.fork (leaf 117111747322053) (leaf 4334095))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 990414902064898750246649135120)) (.fork (leaf 68727329169461) (leaf 26)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 53582199)) (.fork (leaf 69826572574823) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 130307497500845) (leaf 4276553)) (.fork (leaf 98) (leaf 53332287299657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 69823216607263)) (leaf 58384685)) (.fork (leaf 34636696870935) (leaf 734096635537178628))) (.fork (.fork (leaf 4325757) (leaf 70927023808625)) (.fork (leaf 101716973658265) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4473333)) (leaf 132506789159081)) (.fork (leaf 4309329) (leaf 48933972287513))) (.fork (.fork (leaf 44535523156041) (leaf 4358465)) (.fork (leaf 53778831) (leaf 46574649350))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 836910939368709853920291733522)) (leaf 134705544077493)) (.fork (leaf 35737416622125) (leaf 43354087511))) (.fork (.fork (leaf 139104664330421) (leaf 66526963769417)) (.fork (leaf 72019286728707) (leaf 57072417)))) (.fork (.fork (.fork (leaf 673) (leaf 46440415236)) (.fork (leaf 4522463) (leaf 137997233135739))) (.fork (.fork (leaf 623) (leaf 55990941)) (.fork (leaf 105015105675311) (leaf 649))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4260209)) (leaf 53332555767885)) (.fork (leaf 53795217) (leaf 136904298930389))) (.fork (.fork (leaf 69826438094895) (leaf 673482905652448238364382052360)) (.fork (leaf 121506572230797) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1262776220732490710621275799678)) (leaf 911196409186092209084383756336)) (.fork (leaf 99509359501333) (leaf 134702322327605))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 136903761928345)) (.fork (leaf 58186665) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 120406926254107)) (leaf 70927023743073)) (.fork (leaf 139103322218653) (leaf 54319569))) (.fork (.fork (leaf 118211661586583) (leaf 117110136316053)) (.fork (leaf 56531679) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 89620063739907)) (.fork (leaf 96218744217647) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 58384665) (leaf 931005867666333557036501631032)) (.fork (leaf 40669405231) (leaf 127005338443943))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 693292363247137775041065943048)) (leaf 4210999)) (.fork (leaf 4243795) (leaf 51272843340))) (.fork (.fork (leaf 53330676293657) (leaf 472369652513)) (.fork (leaf 66527500755017) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 55531042086981)) (leaf 4440493)) (.fork (leaf 110511187435657) (leaf 34638307647519))) (.fork (.fork (leaf 53565813) (leaf 110512261177481)) (.fork (leaf 4587977) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66528305913909)) (leaf 55056939)) (.fork (leaf 44535523123217) (leaf 99513654517813))) (.fork (.fork (leaf 450892194535) (leaf 4342113)) (.fork (leaf 139103053652125) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4268551)) (.fork (leaf 4210975) (leaf 92919001391241))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 466194883345)) (.fork (leaf 1143928535060736335292688089166) (leaf 46734412161093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 68727732084829)) (leaf 693292364427837485998026178568)) (.fork (leaf 100617059377319) (leaf 451160662759))) (.fork (.fork (leaf 35737953542185) (leaf 35736342700049)) (.fork (leaf 4497955) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 62129856897071)) (leaf 95115071070253)) (.fork (leaf 96214716899371) (leaf 128105521160329))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4522493)) (.fork (leaf 812149115899509316028228730888) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4456841)) (leaf 4473241)) (.fork (leaf 95115071037453) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 16079800114231795843) (leaf 48185458718)) (.fork (leaf 123710025162959) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 58384767)) (leaf 31339772813337)) (.fork (leaf 4227417) (leaf 4465183))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 136903762043081)) (.fork (leaf 128104447402121) (leaf 62126769446957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1208304440598833875863278780520)) (leaf 4260161)) (.fork (leaf 575) (leaf 463107498759))) (.fork (.fork (leaf 4489723) (leaf 96218744414255)) (.fork (leaf 136905372803273) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 53975463)) (leaf 70926889394241)) (.fork (leaf 29138736029701) (leaf 467671458581))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 46732801155093)) (.fork (leaf 645) (leaf 14844950634499))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 54843921)) (leaf 111610833232003)) (.fork (leaf 131403384741935) (leaf 55810695))) (.fork (.fork (leaf 94018647187587) (leaf 139103053717709)) (.fork (leaf 831958574674898568059919368208) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 14844816416771)) (.fork (leaf 136901614297269) (leaf 127008962797667))) (.fork (.fork (leaf 453979579121) (leaf 4407751)) (.fork (leaf 57088803) (leaf 457335431929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 121510330736797)) (leaf 1138976170883411369896697167948)) (.fork (leaf 647) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 136903762026649) (leaf 812149115899509319876720771140)) (.fork (leaf 101716973494325) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 931005867666333557036501762104)) (leaf 123709890928845)) (.fork (leaf 69827109511271) (leaf 116008879808643))) (.fork (.fork (leaf 138003407790235) (leaf 68725987057741)) (.fork (leaf 53331750395977) (leaf 4489713))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 18144022454287)) (leaf 58383297)) (.fork (leaf 1079557465668652625655670014100) (leaf 56335047))) (.fork (.fork (leaf 140204578889951) (leaf 18144022437911)) (.fork (leaf 132507057627309) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 52828443) (leaf 4358451)) (.fork (leaf 4473335) (leaf 66524816023605))) (.fork (.fork (leaf 54663675) (leaf 1188499817268455153417690808416)) (.fork (leaf 55253571) (leaf 4538831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4555261)) (leaf 454248047345)) (.fork (leaf 990414902064898750246514917392) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 827006209390692394298373619726)) (.fork (leaf 1059748007188411278803332268172) (leaf 4506059)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 56924943)) (leaf 53331750412365)) (.fork (leaf 95117218521101) (leaf 4292961))) (.fork (.fork (leaf 42682916941) (leaf 66528037642343)) (.fork (leaf 99509627953173) (leaf 43435608825863))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 110512261243017)) (leaf 30238650343447)) (.fork (leaf 443643552467) (leaf 4440499))) (.fork (.fork (leaf 55530505183301) (leaf 460288582399)) (.fork (leaf 615) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 4506029) (leaf 72018749874179)) (.fork (leaf 583) (leaf 100617327796375))) (.fork (.fork (leaf 4227457) (leaf 39192829977)) (.fork (leaf 69823350956063) (leaf 70926084202601))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 117110136348821)) (leaf 639)) (.fork (leaf 4276505) (leaf 4456873))) (.fork (.fork (leaf 4506097) (leaf 39033669476355)) (.fork (leaf 4555177) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 56515293)) (leaf 4555235)) (.fork (leaf 1005271995260933923337441165334) (leaf 70926889607277))) (.fork (.fork (leaf 49796268086) (leaf 43085619283)) (.fork (leaf 5014110) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 57629541)) (leaf 985462536780692576485103419406)) (.fork (leaf 50601672770) (leaf 57252663))) (.fork (.fork (leaf 4587983) (leaf 1247920940039705221737177612408)) (.fork (leaf 123709622493385) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 1138976170883411369896696709196)) (.fork (leaf 105015642808479) (leaf 53689057392))) (.fork (.fork (leaf 56548065) (leaf 56498907)) (.fork (leaf 124808194449539) (leaf 4424089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 443777786579)) (leaf 1158785629363639204299945443412)) (.fork (leaf 140203907735727) (leaf 4456929))) (.fork (.fork (leaf 56630687899719) (leaf 4522391)) (.fork (leaf 665) (leaf 861672761804897222335639683100)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 103916265447477)) (leaf 136901614280857)) (.fork (leaf 58384693) (leaf 70926084087873))) (.fork (.fork (leaf 4440533) (leaf 103915459813421)) (.fork (leaf 66528440279095) (leaf 58384671))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1158785629363652716749034913876)) (leaf 99513654485013)) (.fork (leaf 56187573) (leaf 4538829))) (.fork (.fork (leaf 52228882915343) (leaf 950815326183454877938036244544)) (.fork (leaf 55401045) (leaf 131403384938543)))) (.fork (.fork (.fork (leaf 54139323) (leaf 4522465)) (.fork (leaf 53959077) (leaf 4555259))) (.fork (.fork (leaf 4358513) (leaf 44025258081)) (.fork (leaf 123710025179351) (leaf 139104664461493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 62125695688749)) (leaf 955748349207967563039883952259)) (.fork (leaf 4587981) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4424173) (leaf 54335955)) (.fork (leaf 4432411) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 136904835899561)) (leaf 96218475782191)) (.fork (leaf 4432411) (leaf 432904823479))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 18144022454295)) (.fork (leaf 54494462076) (leaf 61029808201775))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 29139004465157)) (leaf 136905372803301)) (.fork (leaf 53330676293663) (leaf 62127843418185))) (.fork (.fork (leaf 128108608430249) (leaf 14844413698051)) (.fork (leaf 80814775779332) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 69826438291503)) (.fork (leaf 122609976598727) (leaf 123709622395033))) (.fork (.fork (leaf 4243837) (leaf 478410187567)) (.fork (leaf 52822711) (leaf 140204578889967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 119311441272983)) (leaf 53330676293649)) (.fork (leaf 1049843277800734667185862017064) (leaf 55417431))) (.fork (.fork (leaf 57285435) (leaf 38655893521)) (.fork (leaf 455456154355) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 95115071037483)) (leaf 4473301)) (.fork (leaf 68727597867061) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4424177) (leaf 66528306044981)) (.fork (leaf 46732801122309) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4571567)) (leaf 1049843277800734667185996464168)) (.fork (leaf 124805644050563) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 96217938927759)) (.fork (leaf 4309361) (leaf 140204444672215)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 56630151028807)) (.fork (leaf 30238247673863) (leaf 53332555735117))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4243813)) (.fork (leaf 58006419) (leaf 55040553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(monoC true 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 72018481422339)) (leaf 4587989)) (.fork (leaf 1242966761957119472988094644342) (leaf 4424081))) (.fork (.fork (leaf 42817151055) (leaf 435857973953)) (.fork (leaf 935920755438411884356153589818) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 51129505521691)) (leaf 841863303177095435342177665044)) (.fork (leaf 4489725) (leaf 4211027))) (.fork (.fork (leaf 4571561) (leaf 475322802985)) (.fork (leaf 68726792233005) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 66524279119897)) (leaf 123709622509769)) (.fork (leaf 140204578660475) (leaf 41743278143))) (.fork (.fork (leaf 62125695672337) (leaf 132507191861423)) (.fork (leaf 35737953558581) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4473257)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4506031) (leaf 4571565))) (.fork (.fork (leaf 107211712913411) (leaf 757673105447744466510940487698)) (.fork (leaf 1247920940039705215139034103928) (leaf 822053844696854088489839919116))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 812149115899509319876720754696)) (leaf 46843117578)) (.fork (leaf 57662313) (leaf 139104127590573))) (.fork (.fork (leaf 54696447) (leaf 476799378221)) (.fork (leaf 48933703852101) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 657)) (leaf 4210991)) (.fork (leaf 464449839883) (leaf 4538781))) (.fork (.fork (leaf 136901614280873) (leaf 56711925)) (.fork (leaf 4456887) (leaf 87421577420827))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 125909316690019)) (leaf 653)) (.fork (leaf 57105189) (leaf 54628696190))) (.fork (.fork (leaf 4407775) (leaf 5021748)) (.fork (leaf 54532587) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 463241732871)) (.fork (leaf 458543538941) (leaf 4292929))) (.fork (.fork (leaf 4473317) (leaf 70926889590897)) (.fork (leaf 4522397) (leaf 15971647750865510403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 5021876)) (leaf 439079592649)) (.fork (leaf 4522423) (leaf 70925010083873))) (.fork (.fork (leaf 99509627953203) (leaf 4243739)) (.fork (leaf 4506001) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 54499815)) (leaf 599)) (.fork (leaf 439213826761) (leaf 50467438656))) (.fork (.fork (leaf 40132468775) (leaf 69827109511255)) (.fork (leaf 70926621122649) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4465183)) (leaf 4407799)) (.fork (leaf 14844279480323) (leaf 4456937))) (.fork (.fork (leaf 48934106603593) (leaf 742796666782183246296282071052)) (.fork (leaf 69826572574767) (leaf 688339999733990172990103502854)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 67626341195803)) (.fork (leaf 62127843385361) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 4489697) (leaf 133)) (.fork (leaf 98416693764227) (leaf 2163392811492445440261135065858036871672676356))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 58039191)) (leaf 47833655336967)) (.fork (leaf 127008828317795) (leaf 95119232573485))) (.fork (.fork (leaf 42145980485) (leaf 85221614641283)) (.fork (leaf 473846227747) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 112705378295877)) (leaf 54122937)) (.fork (leaf 52212482138) (leaf 460154348287))) (.fork (.fork (leaf 17043571204103) (leaf 4440517)) (.fork (leaf 68725718556749) (leaf 4342039))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 633)) (leaf 56892171)) (.fork (leaf 69823216672815) (leaf 472235418401))) (.fork (.fork (leaf 48453926946) (leaf 1010224360840251973481186525208)) (.fork (leaf 69825364418591) (leaf 56154801)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4301323)) (.fork (leaf 99517816021045) (leaf 56629748359175))) (.fork (.fork (leaf 123709622509781) (leaf 442032743119)) (.fork (leaf 45501833335) (leaf 4407755))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 65427854876743)) (leaf 53332690018385)) (.fork (leaf 4391295) (leaf 4522489))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 57269049)) (.fork (leaf 130) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 87421711769627)) (leaf 61029942616163)) (.fork (leaf 53823291506) (leaf 4243797))) (.fork (.fork (leaf 47832447049751) (leaf 55777923)) (.fork (leaf 124801482793059) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 69827109511223)) (leaf 1188499817268446144018875940960)) (.fork (leaf 61029808365639) (leaf 87421577519247))) (.fork (.fork (leaf 54352341) (leaf 55024167)) (.fork (leaf 1228113899115955198964373258352) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 4260129)) (.fork (leaf 53331750035473) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 120407060602907) (leaf 4571545)) (.fork (leaf 70926889607285) (leaf 4555241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 113810124972175)) (leaf 4522491)) (.fork (leaf 1134023806189555049689116655690) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 51809779796) (leaf 15976151900248694787)) (.fork (leaf 871577492225609516479488393248) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 473711993635)) (leaf 56138415)) (.fork (leaf 136905641238745) (leaf 136905775325399))) (.fork (.fork (leaf 4424109) (leaf 58384695)) (.fork (leaf 4506061) (leaf 4538849))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 58384705)) (leaf 861672762837928402911926845468)) (.fork (leaf 68727060930605) (leaf 29140078338053))) (.fork (.fork (leaf 4571523) (leaf 26941189365777)) (.fork (leaf 940910596906454227163330347068) (leaf 4243717)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 792339655980340863884071403552)) (.fork (leaf 112711552868493) (leaf 72019286777859))) (.fork (.fork (leaf 53205321) (leaf 871577492225609515379708264480)) (.fork (leaf 66526426865737) (leaf 85221748859011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 53332287234073)) (leaf 136904298930377)) (.fork (leaf 55528894341157) (leaf 89619526868995))) (.fork (.fork (leaf 4243787) (leaf 5218911)) (.fork (leaf 105015105871919) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 70926889590881)) (leaf 4424093)) (.fork (leaf 136904298930329) (leaf 123709890863261))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4440451)) (.fork (leaf 135804250415255) (leaf 107212249784323))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 464584073995)) (leaf 85214231765019)) (.fork (leaf 53008689) (leaf 4456911))) (.fork (.fork (leaf 70927023808577) (leaf 452771472107)) (.fork (leaf 4309265) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 4489629) (leaf 1129071441495734758279361364040)) (.fork (leaf 70927023611969) (leaf 4555249))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 62128917192721)) (.fork (leaf 139103322218701) (leaf 58219437))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 66528037642313)) (leaf 436126442177)) (.fork (leaf 1247920940039705221736103870584) (leaf 4440549))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 68725718491165)) (.fork (leaf 52883652708) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4456849)) (leaf 846815668756404478836625424406)) (.fork (leaf 437334549187) (leaf 54155709))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 53401953)) (.fork (leaf 464718308107) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1228113899115955198962762645616)) (leaf 4456953)) (.fork (leaf 136905775308983) (leaf 4505987))) (.fork (.fork (leaf 4424185) (leaf 681)) (.fork (leaf 434515632827) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 1119161876109595754168954421316)) (.fork (leaf 56908557) (leaf 53385567))) (.fork (.fork (leaf 461496689413) (leaf 47830433718279)) (.fork (leaf 53331750412361) (leaf 990414902064898750246649167888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 48934106112023)) (leaf 1005271996146377638875499642902)) (.fork (leaf 58203051) (leaf 95110776053773))) (.fork (.fork (leaf 123710025097375) (leaf 4391281)) (.fork (leaf 4424105) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4309321)) (leaf 47832446984199)) (.fork (leaf 4211071) (leaf 58384719))) (.fork (.fork (leaf 95111044505613) (leaf 4235779)) (.fork (leaf 1010224360840251973481320841240) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 53762445)) (leaf 461765157637)) (.fork (leaf 70926889607261) (leaf 53188935))) (.fork (.fork (leaf 56367819) (leaf 127008828055651)) (.fork (leaf 437603017411) (leaf 58384753)))) (.fork (.fork (.fork (leaf 4391291) (leaf 970605442699177659059233914888)) (.fork (leaf 123709622509721) (leaf 96210421899279))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 62129856897103)) (.fork (leaf 58384717) (leaf 16084304263614980227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4366867)) (leaf 4588001)) (.fork (leaf 4530727) (leaf 4342033))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 61027123585039)) (.fork (leaf 458812007165) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 30239724199943)) (leaf 85218258313243)) (.fork (leaf 4325697) (leaf 131404458745903))) (.fork (.fork (leaf 44964896879) (leaf 47245819920)) (.fork (leaf 4505993) (leaf 127008827564131))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 137997098901595)) (leaf 53942691)) (.fork (leaf 66526426865689) (leaf 4473271))) (.fork (.fork (leaf 53926305) (leaf 467805692693)) (.fork (leaf 58384647) (leaf 4440477)))) (.fork (.fork (.fork (leaf 4227425) (leaf 125909315919971)) (.fork (leaf 655) (leaf 54712833))) (.fork (.fork (leaf 42334217707533) (leaf 136904835899593)) (.fork (leaf 4309253) (leaf 4571575))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 53025075)) (leaf 4530727)) (.fork (leaf 4571529) (leaf 470624609051))) (.fork (.fork (leaf 107213323526147) (leaf 56351433)) (.fork (leaf 138003407855771) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 7129)) (leaf 18144022437905)) (.fork (leaf 4588017) (leaf 452637237995))) (.fork (.fork (leaf 112706183635021) (leaf 99513654485043)) (.fork (leaf 99517413531813) (leaf 67626072694811))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4506057)) (leaf 96214716899343)) (.fork (leaf 53332689936415) (leaf 5014111))) (.fork (.fork (leaf 96214717030447) (leaf 125907840344261)) (.fork (leaf 86322065793051) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 136903762026697)) (.fork (leaf 58399683) (leaf 53614971))) (.fork (.fork (leaf 4276601) (leaf 54483429)) (.fork (leaf 53332690001951) (leaf 53331750395921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 135804250415303)) (leaf 629)) (.fork (leaf 137997233119323) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 435992208065) (leaf 136905641074869)) (.fork (leaf 4424149) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 47832447000599)) (leaf 473980461859)) (.fork (leaf 631) (leaf 679))) (.fork (.fork (leaf 140202833862871) (leaf 42414448713)) (.fork (leaf 52229017165851) (leaf 4555237))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 437468783299)) (leaf 42336097181701)) (.fork (leaf 1143928535577249675705230868558) (leaf 38521659407))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 44532435656717)) (.fork (leaf 767577834835439090877182820374) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4407803)) (.fork (leaf 101716972740661) (leaf 42280214599))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 134702322065461)) (.fork (leaf 443509318355) (leaf 56875785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4440501)) (leaf 35737953542169)) (.fork (leaf 1124119076801860423673539772486) (leaf 58384765))) (.fork (.fork (leaf 470893077275) (leaf 1064700371882249584611865968782)) (.fork (leaf 140204713140347) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4260113)) (leaf 4571537)) (.fork (leaf 25840603750407) (leaf 124808731320451))) (.fork (.fork (leaf 4538769) (leaf 53746059)) (.fork (leaf 54303183) (leaf 140202833862863))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 53332555702301)) (leaf 931005867666333555936184696888)) (.fork (leaf 51132995575877) (leaf 120406925860891))) (.fork (.fork (leaf 62127843418129) (leaf 58384727)) (.fork (leaf 80823433846787) (leaf 119311441764563)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 4456945)) (.fork (leaf 1188499817268455153417153937504) (leaf 455858856691))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4227345)) (.fork (leaf 57731273482279) (leaf 461630923525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 53331750412305)) (leaf 4358525)) (.fork (leaf 464852542219) (leaf 4505999))) (.fork (.fork (leaf 4588005) (leaf 55827081)) (.fork (leaf 35738356211759) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4243805)) (leaf 871577492225609516479488393296)) (.fork (leaf 4588027) (leaf 85218258280459))) (.fork (.fork (leaf 4587973) (leaf 1158778375661147563935220793428)) (.fork (leaf 827006209981051255601953816590) (leaf 72019286745091))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 70927023824991)) (leaf 4596271)) (.fork (leaf 4325729) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 4440523) (leaf 698225385127853240133640929290)) (.fork (leaf 24740152582149) (leaf 4522495)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4571535)) (.fork (leaf 4211023) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 35738221977645)) (.fork (leaf 70926620958785) (leaf 577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 86322064891931)) (leaf 4440557)) (.fork (leaf 827006209980988204657079271438) (leaf 62129856700463))) (.fork (.fork (leaf 4227393) (leaf 4506063)) (.fork (leaf 70926889525345) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 458677773053)) (leaf 53332287332425)) (.fork (leaf 4456905) (leaf 53328528793617))) (.fork (.fork (leaf 70926889525313) (leaf 4473289)) (.fork (leaf 4407703) (leaf 4211019))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 47380054034)) (leaf 55958169)) (.fork (leaf 911196409186092210184164016208) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 4571543) (leaf 4424117)) (.fork (leaf 792339658304644129070137081888) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 139104127393965)) (.fork (leaf 16079734143533146123) (leaf 4407683))) (.fork (.fork (leaf 51407077454) (leaf 131403384971311)) (.fork (leaf 35736342749201) (leaf 96211495673871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 43433863536647)) (leaf 822024830477183337389646970892)) (.fork (leaf 58384725) (leaf 4555189))) (.fork (.fork (leaf 4407727) (leaf 4538755)) (.fork (leaf 135801968320663) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 140204577906811)) (leaf 455590388467)) (.fork (leaf 1228113899115946189564484649072) (leaf 70926621139033))) (.fork (.fork (leaf 67626206978075) (leaf 4243789)) (.fork (leaf 54876693) (leaf 53221707))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4276569)) (leaf 58384743)) (.fork (leaf 58022805) (leaf 47782756376))) (.fork (.fork (leaf 58384741) (leaf 62128917192783)) (.fork (leaf 822053845287203943693542785036) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4506085)) (.fork (leaf 46734143692805) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 70927023349823) (leaf 55530236715013)) (.fork (leaf 4555181) (leaf 1247920940039705221737177874552))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(monoC true 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(monoC true 29 10 (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21042c64ac3881a040a560c34100752afe43985b6957b0adc37b4abb886e04ca55cc1e90c852ade1ba8070956b03443ae4ab38926064a558c8b10be92abe17a872e955b1fbc29e4aab844a19da554c46913f52a9e0b489fa954b1fb44fd4aa38a6e27ea550c22113f52a7e33889fa953b174c27d4a9b8ba618d254cc9fb0712154254bc9fb010a154254ac4ad13f52a4e0d189fa95230ca44fd4a8f85ca27ea546c72313f52a2e23089fa951309544fd4a8793f61a644fe4a8593f606444fe4a8393f60c544fe4a8193f622b44fe4a7f93f60bcc4fe4a7d93f619842a84a7b93f60e5c2a84a79901a27ea53bc55913f529d612889fa94e7174c2634a718ba610741854a6f869227f2536c04113f929ae43c89fc94d316f44fe4a67857a27f2532c9fd00520902531c9fd0bde0902530c84313f9297e36a89fc94bb103c4fe4a5b820a27f252cc78d13f9295e26289fc94ab0d0c4fe4a5393f617dc4fe4a5193f60bdc4fe4a4f8e6227f2526c9fd08da27ea525c9fd0cf227ea524c9fb076a27f2523c9fd015e27ea522c9fd10a227ea521c9fd0b2e27ea520c9fd053227ea51fc9fd110227ea51ec9fd0436090251dc9fd0cd6090251cc9fd046227ea51bc3bd13f928d642e89fc946716944fe4a31854a27f2517c5d3033528b62c5845f095619540fd877302561c843cc83a100cd28ae500810894531b3c1264a2793f61be4194873f0ae628960078a23860a11124f9c9f3096e0a2a50fca0708ce1ca442384c910ee27e2510c7870b4611cc50e84d1076228844f989c714220acc1dd828b05f612dc111810f027a287a510c27f06660a2a50fc567142928764e3850b142d286e32680dd1429286628589c9142f1a9450ac935067528464f7889712ae255410381510bba27d2509c8f5142623cc4c8899514221512509c99310bd284646685f303d6283e42384c910ed23263f7853d0469233640b88cd118e23243d4842300ea0f72466c9ed0ec2035434e80750f5223342114a0d940e2834233884709921ca44fc887703d601d44ca8422941b281c39488f112df26442a24a078b1e06e4505c6fb03d6205c5048a0b119223345034a0b9416096c32386fb057607ac42f807512de108a505c0d507ba1d844f688c70f51282646588cf140f27b43d48a058d3a1d82501c27f06660ec2500c3a905da03b432c889309e202f43fe80cd0eb127fe1bd842293f7204c4fd49fd8ac627ee32b838c93f327e4477899310bd27e64c8854493ef0e744a9866293eb0e744ee866293e720cc4f8c7db13df225c16b49ed8ba613a24f5c5e1090127a638b848093cf055424049e58fba12024f1c1db0901278624082430301277e240874d03012776240830f0301276e26f855093b307242a849d78c4615424eac3550aa1274e024855093a322242a849cf8c021a224e6c6890a8e0f224e5c68904660f224e4c68901760f224e3c68910c60f224e2c6890dca0f224e1c481032a030a4e0c481062e030a4dfc4810022030a4dec6890d1e0c2a4ddc689079a0c2a4dcc68901920c2a4dbc6890eaa0c2a4dac3350aa126ce2a88031048126c62a885ad048126be2a88633048126b6185808f0d1126ae18588310d1126a618585810d11269e185827d0d11269632580c293470c6406149a1802a030a4cfc0c310b21d224cec0c305421d224cdc0c30f461d224ccc0c309c21d224cbc0c303961d224cac0c306ae1d224c9c0c300961d224c8c0c311161d224c7c0c30d2a0c2a4c6c0c307a60c2a4c5c0c301960c2a4c4c0c30eb60c2a4c3c5f10aa12616175855093071c9c2a8498186161194061497f86160594061497d86161fac061497b861614cc06149798616045c000497786161e6c00049758616136400049738616070c00049718616186c000496f86160d3c000496d81ee06024b5c86f030125a62d8818092cf0ac40c04965900a06024b1c24703012586346818092bf0f2c0c0495d830222fc240495b830218242404959860606024abc181046e12024aac18110ce12024a9c1810dd212024a8c3830481253e03e8240929b15c4120494b84d609024a4c6b10481251e03283c8928b202c1e4494384960f224a0c691079124fe1e783c8927b1d5c1e4493b89160f2249cc3c90f4e1a2249bc3c909ce1a2249ac3c907161a22499c18102221d22498c1810f2e1d22497c18109a61d22496c181037e1d22495c143048124a63e28240924f14441204925903a0902491c56b048124861348240923f090402f8550923b154c120491b848209142a84919848212142a849178482061c2a84915848222f42a849138482181c2a8491188e21d22487c16d0e9124362a08748921708a43a44909876e1d22483c0b30e91241642a8748920716743a4490191061d2247fc7490c9e030a47ec74900f6030a47dc749103e030a47cc56f0e9123de3a486af018523d63a480e3018523ce3a484a7018523c63a48321018523be3a4801f018523b63a4871b018523ae3a4845b018523a63a484210001239e3a487a5000123963a484e50001238e12082b50aa123863dd824091bf079c12048dd86de090246dc00100d61d2246cc0010aba1d2246bc00104a61d2246ac50d0001234e000877f0615234600086eb0615233e00087af0615233600084f50615232e000836906152326000805d0615231e00088030615) (q (ReplayFast.packedGroup 6 0x13c405e87fd019a1d62607c03d087604dc504834710bd287628583e505f602dc0e6814704da008c29787890d9e199412685e9143a30361f884730a2e168c1ac4c0b81aa0f743b087a9118e27b2572cae518132f4c5734a1792f2272450a824d05f603fc33285e907e2145c1ac85a3077611cc1598b3d142d301e324835a93eb12fc0f24a1187fa24b4498895512ae28444fa8583047e0264535818496832d0428e4c058eee2f924b7c8470be625ba5c1c28b17062872601c94b063e0362574ca1115d20a2a600c1b10a012ffe58b817297fb0164525870c93ef27844ef89ef840e27bc57089f697f72ab4080869f0e112ce60668b3897f32cb43ac4bf7882e0c4a5facaad1352269c2a48bf395e21d125f8c6f913fd2fbe1e18a850ffd2fb655a86f917c52f965318be497d719741f04be98d96155407c4be795ae2754116887a97cb1d8c52e84ea97c729ec3a28af111912f865ec8af311912f7e5568923098205225eec7b90d252f6e103858297b326dc4dc81c497af2a641ed89db0f052f560a5882c96a70c143a14a2985662d6c0e6814704da008c2978789145219945108b5297a72774501c39d14060a2a5e8c35b179f19241534b27964e1d0a5e6cb650e0d2b7e1fb8adf0a8927063cc8a77060e1834001830d053a214c11387f1018a06b438380b5168a02040e28ac502b2270259ec78709a22cf41d84bcb8cca03fa5e4c31d01412cf64f08b3d12a6198c1458ae1178f0ccc103827e978b29bc4604bc188aa2f025e1c3fd07322f06291871313ed2efe56081c6977b27942874b95926a2e525ddc65501c92ee6140800912b12ede3b48472976b26dc4dc861c97672e6c1d884d10f0d28564e48b3314292ec656388c0975f10d43494ba195ae2e825d6ca1d08e52e862da8ba097572b6432f4ba98a2e1acc0ef4b6196c21e1a5d3c7590d2e11e25d2c099073a27bc2c14ba38c7e2a225d0c52916392e7e50c8472973b0ff4331871307312e6e22a820704fe0ccc1454b8587ca2e142854b8195ca142c1f282fb0b460eec23982b30ed22e043264b99882a26cc0854b2d89222cb250fc179143d2d665ac801693e727cc29c4b5b96b608ba599cb330acd2d7614586cd066619ca5bfcae50a160f9448f820704fe11cc2fc8a1716fe00d4426828b11560ccc1fe86730a461b341ce82e115320f6c5528b5c93eb11544fa4b97909a22ac1454b7f8ed22dfc3264b95938e0cec3c3828b01ba22ac326884d0c2d2e4e05f8003082e182a5c8c24d171f12fc31e4b8d860a12f25c5c7071713105c0014b8795a217ac4b581a4970b0a2c3c38b8386662d825c0c9df073a0a2c3c385230c2e0ff4455884c96ff185c3c34b7d8e420e825bdc0b516f304841864b7787b2146c0da4b75860a167a5b9c3fd13eb0e64291871313e92dc6113858496df2b043104ae595ca0a2a5b6cae505152dae33986cc96d309d42f94b3d967a0a2a5b3c44707e12d2e2f48b4a96cb089c42b4b638c2e19325b0c3b109a12c3e58787fc96bf2a643c14b5d8f060afc20086c5099d27fe53d89fe93fb2adc4fe49fb90b622324fec3770c8a27f408989fa96b722d45acc263166704f459989f304452d5e2f4866496ab0ea4176827516872d0c28e4b538bd20d645a8c51707e12d3e593859e969b285c39c80349697084403349f1866627c404c4b498fe21b6a5a3c46f0b952d164368a870b5d2d0e02b875902461a5c23c83be96830efc0918056967f0c7409f4b3d93be0e74501c78713de280c26849c1931e26f44e08188967703743fb4b398ffa2cde32c80bd09e2224a59ac6a508e52cce0878786966306ac4da4b2f95ae0f82596c54b143f21940ea85d7071e287a4fccadf07ee196444984f1017a1ff4066863d036212fc28083d50d2e0c0423c8681077e1b9c091836300ae052c28e882d04ea00ac2f983a9108e042426489f90f7e282442f887703d62c241264b2b8ee61c82594c46f03052c9e1828794964b105c0864b2394f605f2590c759031a1a5c3a04b17962e231c3d483dd141a0fdc32c889309e202f43fe80cd0eb12c7e4ad836a963b1d9448c825e9637237455682d31633052448281fc962f27b43b080d5141a0fdc32c889309e202f43fe80cd0eb12c56503885e962729e40cc4b118cb21d6444980cd09e21ff405e4b0f819a1d62578caf111852c1e1868b0702ed2c36581879496172b5c2a1887a93ff2a443a24a0991a227fc50449f98b760d1c26488470be627e2584c97311992c1e3f8818e960b26144ed83db0db12c0e18288c295f326144dd89b70ff62be43c94b018d8a212257fc10d082e13b257ec1990ece214c316844a95f70c741c84af990921b1445d4af788de123a57ac6c503592bce2cf8af1860a003a507c97712e6217c4688a0908460dec4fc87bf0be62bbc2dd48ed91d623b42a2885f0be6283a577c8470991281e43b81ea943f12cc50f877902ce281a50fca1f02e607ac576c9711199285e2858a1695d70e7414589ef15d309fc1994ae795c2198a572c20704fe0ccc1d884d10f0d2b8e1fe852307392b8644b85dc93df27bc0a849f193e2024256fc729140d282e3c88a0a95bb174c3e94adb8af609c256cc6b707e52b5e074877495ab12c40d34ad3865a009a568c8a30bd92b3e1738724959b118c0b04acb8fd214c2564c2150cd12b1e1d280a4958b) (ReplayFast.packedGroup 6 0x223432a87730e4202740d887b90a020e8417181fb009a160c4e38a1b0c2e278c27b829d02f60d8419b8591060e1f344c88c0b141a2c240f5897712e61a4c5318a5b12f22ffc0d887b90d2614045ca83fd0f0e271c50d86171322302c5068b0903d625dc4b98ae10a460e743ac869708f20efc091817300ae0fdc5aa89f90a3a04242a28275181e283c43b841316ba30bc00e8c3a985f2e541fe8ae10a460e745318c2f0d3630c44a88638985f2e541fe8ae10a460e744de89b7185e254461b8965076604ac61c8b4501322b2c52f893c96bb2b84291839d05160ccc3398a63137a26dc366819f129630c45ae896518660ecc0958c39168a0264565834d14be113c41d8066986726ec4db8b990c71296e331828b0eb20ccc34b867308f20efc091817300ae0fdc5aa89f90a3a04242a28275181e0fd450788770826296c3ac897917fe1ee4349871902b630ec3664a5b9836294452e8a5f0cfe026452d8a5f1866026252dca7505361b342b989290df20d7c1ef85a6987b302c506897907ee05ca602cad3104930ee04c8c3b0a021a5c32c889309e202f43a089a11242301433f829b152a15cc61e8a5b14aa29ec0d0847d040a063261ec7771242298c27583df0df2169a61dcc39186630ec565829b0e0619fc218876314661cec1444c3b95a2112a619c5010d2e196444984f1017a1d045288a5b14ba295453d81a108fa19fc0c6829b14ea2fbc19f838698632b340698b1f14de04aa5e0cbc1073130d64cb89e309ee0a743c3897917fe18f401b858b08be12ac04185cd185a0acc15187f7172a0ff44f7827f170611cc42d888d0caa1dcc390809d03621ee439c8035186a30c44d18acd0a020e6418389911816283458481eb12ee25cc6198979013a06c42808b0912ee25cc22a8ae110d62004331875902e62d544fc81090a8a303c61d4c338a460e744a986630eb21c4c34b886b08f20efc091817300ae0fdc5aa89f90a3a04242a28275181e283c43b84130eb22994349825d1866169c49085010d2e196444984f1017a1d040298a5d14aa19fc0c6820517e130ce12e89270eee0d7a61dc56112f22ffc04e81b10f7218f401b83a10d26298c12e83f506be0cac012892715961f242d380670b722f82618cc31094a1a4a618c39d0a462b8433182db0d2530d661a897917fe18f401b858b08be12ac04185cd132e30b415982a30f0e27bc13f8b830e7200d4239885b111a19543b98721013a06c43dc87f7186225e45ff81b10f722e541fe8ae10a460e7425286929863198c16d8692986b25e45ff863d006e162c22f84ab010617344cb8c2d05660a8c3c389ef04fe2e0c39c803508e6216c44686550ee61c8404e82e303f61fdc5ca83fd13c613dc14e83370b22126c61a8c2f186230ec4bc81b10a022e541fe8a97132223ec58481eb12ee25cc4a9839d0eb2148c34b845508f220041df812302e6015c5aa89f90a3a04242a28275181e15845078c3310ee169c2098983033230f44768b12987b29d4095867f01ae037c1954c3b8cc62b8461b852312a20e7261ac97917fe18f401b858b08be12ac04185cd132e30b415982a30f0e27bc13f8b830e7200d4239885b111a19543b98721013a0b8c0fd87f7172a0ff44e38a1b0c2e278c27b829d066e164424d89bb136e30d44bc8bff0c7a00dc2c58997185a0acc3c389ef04fe2e0c239885b111a19543b982e313c613dc14e8591137626dc6188b990c7130d65ae8663186a2e6431c4c13937626dc6094b5d95c230dc291839d12962d7261cc9bd136e04ac53c8aa3085930de1cc89bd136e2b8438985230c1e0e745328b1f14a629bc0958a79085930d60d88501172a0ff43c389c71436185c54b899111f62c240f5897912ee25cc4a9839d05161d6429183330d2e1154339847910021b341df8521024605cc02b8b5513f21474084854504ea303c2b08a0f186612bc01288770b4e025c2098983033229d433f4c338d3e1f5c0124c3192f22ffc31e80370b16117c25580830b9a265c61682b305461e1c4f7827f17061ce401a847310b6223432a87730e4202740d8850103f61fdc5ca83fd13c613dc14e833709362a5c4c888fb161226f44db897712e6165437e8419073a04ac2918b4514f211545708acb1002198c3ac817316aa27e40848545181e1584450869f0332260c2d34c2f937626dc31c898713aa06ea616c99112f225541ce8bff0c7a00dc2c5845f0956020c2e689570eb2198c6168ae10fee148c1fe8b94985b265c4ca89930dc20a8c44682b30caa23cc0b987730a8a1c8404e89f898572b1c4de89b7022a2a8c3774bf3956a29ec5568bf30e7d28064b888cd03d625d442f88771352280420989ff0cfd30a62ad830095cb255c4aa8ae496db2ac40fc4c1b94c603ac49081d0927b2b6c227893d0bb130361a983e0979f2484531871906a61a840e88bcf06f9285e4bc824d142e03fc4aa89570cca303450c8c1b0cc62b845b64c0d981a17a2613c9a9134e0684549847c943f033450f4c2595b62934524889498472d240c74beb90e22faa610c933125a253423b843e983f21dc2814c1d80a20d7456e4c1b97a6286259cc6e11119284e5098759167203b260cc6550ee527c64f8828a9657027432a8b2a982f2b0c4dc89bb04ed30562028a490b112fc655a8bf09827275436c4c1191e225bc07686591126))) (q (ReplayFast.packedGroup 6 0x296c15182b297072e0c0fd812a970b04ac5c28b6693ef27dc2ba81de9777077c5dd8a2891a7093431c88d3064e2f2a5aac24d00ce2d543f280fe965b093434989f516592d5e1268b5701fd36062a280ed0be535fe015854497b72f6c04c4b5b96b6138c2184d7d8c4a10c2618c63900ce234c6184d7b8c72019c503889f074135e631c889f01392fe65fc82e30c712df60338b7d140d27ce3c386cd13e613425b1cb630f0d2ebe01a83e50bf128365068bae945f19241f38a2e9aef19241544d758c920df26b9c649110d35c627981d69adf13cc43f4d6d89e617226b5c4f30419278e09086ed13c5273e090848d139d2e8e0908ba2936b04841ff89b49ad304843e54d67882e03d44da4a71882e19ec5384d65882e1cd26b1c4170585358620b862e9abf105c1d34d5d882e0eaa544c30500da2a226adc305016229c26acc30505a923e605c870511f1355e05c886092b3209c3a8895894cb209c2178a649aab209c0f64d53904e16a26a8c4890d8626d26a7c48902d629c26a6c48902bd352e24484ee9a93122410b4d4789121f9a6a2c48910f92c7e18e801b163d350e18e84f713c523f618e82c111f9350618e84529a7f0c740b14d3d863a1fca69dc31d0bc934e618e839e98b7161c1438c5a98c7161c17c8c629a6f161c1774d358b0e1e7a699c5870d0534c62c384389a5f161c2514d2d89f20c444ac4d2b89f2144c47c4d2989f207745324d2789f21dac5174d2589f222ba691c4f90d15348627c82389a3f13e42df4d1d89f2046a68dc67f04320a4a68cc67f0752104a505c67f108e282a605c85f0b4e0d1c09b4c1f90be169c60f8c0a9a2f1b143d889e29a2b1b1400689ce9a271b144078a889a231b1425c89b49a1f1b142cd8a709a1b1b140b74d0b8d8a16ca684c20b18b5341e4628c5a9a0b1bc45324d0382522992680c60f14c933fe0638958927311fc49c4a4f855a293a48ec429123933f63d68c6299f70d9c3804cf980b628ba67bc4a1163d33d63b78b1e99e704944f14cf1855e278a677c42b13c533b62af8a8899d70dc45444ce98f0226d2673c53f14e13396390809c99c703b41764ce187520422502c43b1409337e3df8a0586f628125f0cabf17c12be65568af897d32ac45f44b19955a2c62601cad718052f165638bc495932b2425d4cdd958e001266dcad710f5336656b85c099af2b5c1a54cd595a20b3a669cac304ed334656183f8999f2b0c35e4ccd956220e2665caad0ff533265568548998f2ab439f4cc5923e1e82661cacb03e13306565814091fb23f437f4cbf955a1c2255bcab70f1532f655b84c299772ac43654cb995b6113a65bcac7085932d654b819899672b1c3774cb1958e049a657cad10ba932b6568870a99572ac41c34ca995a2112a653cad11121329655f835099472afc0e24ca1956215ca64fcabf09b5327656d8894927324e431b4c9b935a02b264ccab70269325e56d854c992b2b6c05f4c9395a22282648cab101f1323e5588288991b2b440d24c8b95a212ba644cad10655321e56d82d0990b2b6c2ec4c83957e01fa640cabf070931fe55f882298fb2afc0fb4c7b94a61caa63ccac3075d31de56b80d898eb2b5c24c4c7395a217aa638cad1004931be55681fc98db2afc28a4c6b957e1942634cad70d41319e49b873c98cb2ab43e84c6391fa1cca630caad0891317e556851898bb2ab40a44c5b92ba1b2262ccac30a69315e561821e98ab2b0c3374c5394fa01a2628cabf0c39313e56b8042989b2ab40bb4b1f92ba2262620ca63188128465638a10976b2afc5da4bd9957e2f625d0c2c9174127fe55a89fe968b2b1c5a24bef95b62fba517ca3b145d29965328b1e97fb2b6c5fe4c1595623052625cac70e9629342414b1d95ae2c7258dc92b16352f065e0835c98932b1c496893105fe28dc2414c4795ae0afa622cac3107e1ed40d4853496e304ac3e7877297af256c4dd89b7160a2f5c5b883aa9887105c28f4c4180a607fc2754c2b94ee30aa4b7ca09099225e44b7827502e530fe4e58baa96272adc36948ed930a2322619cab7081130e655682650a9128664ea8792942b285417d85a3077611cc1598b3d143130de182866698630c9c1084c3b8eee24845f24c2f8d362e625aec4310ee6189432a4a0f932626544648be1181f180c538831d0dbd27e656180ee9817096c6054bd58d021b9c1b18bd496ab008c469c26d13ef051c5c2c1cd16b72d6c05b82fb170a09fc4fb83e511a6142a596cb2d0eb12b8617d83ba94b7173450dc083170712ac514c45f17f3162c503ca0706da2fe250ec131141b283450e8ae51451234e57282b2941b2cf450e4a07806e18f419e8a06962f2c5c31e84bf12ee09325c7ca0d171d2c5e58b8b8f92ea05ca503cbff049925ce4b98b8f140d25ce4b9824c93db27b4506cc0b07ee2832503cb1713db25c40b94a05940a27b2608c9ef182213224f7c9ef140e234c46649ef91a22f0442f4bff92f22ffa5e0cbc113de030c3e3830a93df27bc3a4871d018527be00087e306152f065e089ef000214ac18549ef8e920b7c0614bc1818605141854b95956e09cc3de4c2d95b608ea504cb0903d625dc4b985bb10ee1efc504885e986b30d44bc8bff0c7a00dc2c5845f0956020c2e68997185a0acc15187f7172a0ff45e0860f061221ac0ec878713de09fc5c1847310b6) (q (ReplayFast.packedGroup 6 0x2a4437c89b311922f8c1028e0a93db30f44f68b8f1a1d303e59b8c3d13da2e3c54886f917c623244d48c0e964f32545938c46990b29ac6424adf95be375c57789911b012b7e4c88ade9403168c49a8b33166a2cf42854e3d8a86313a516c54319b534ce38c819f18112b165be8c19132e27ea661cbb119ba330c1e082c51a662b12661cbb119ba0f046614a07945a281a720c973172230445968e411c662c5c58a88cc92270b345894e3f9b262e2c5b64e1d94de3872721c5611911375652e8c909c83265c58b8aef1c8221ac5cd8b0f166e37545e58b61173e27ec47d8aef161e2cdc6e989911b02390c435811f084a0a9c60386e31ad638fc52f8adb161e2cdc5778ce3132236044778a97183228ac5e58dd514b6384c5cd8b97134e26ac6e98d711a4a35d422a8c111236244c47188df11ba2fe466f877702022ad471e8d2f13ba2e7419884dd033938f65718e0d14ce38f468c8a010c1a34444ea8e3116d5280654889a91402270c43a8ad318be2df465c870f07d6368a721c2a7180e040465f4e419c822bbc5878b3713221ddc6c04e419b36374c5878b36938309244e04e3f961e2cdc57789911b022f2c6ea8a5b1c262e5c6e9845517b630647098b9b02022a5c65f88ef134e26ac5158d2f1822244c47188df11ba2fe466f8777066206744428b6b1b16275471c4e3d9a4a04044778e3d18be32fc5188a3311be337c6d181710146305271ec8ef197e333446e817119bd38ee4d488450c1a364c4e1829114e538e65818ce897472a5c5ed8ae304b22a7c5d18a891b7626cc6d64dd395de0f7c6e94e3796a233946bc8e351c5a2dc271acb5119ca35e40058b709c67232c4678d8c94b7265c52d4e31910a16d46344e2f90d625442ca843d1a02292c6ce4e2d91c228dc67c4a158b4628545728b9e9c572c7c714c3611959389e0448cca9c4b26b44d480f318652f0e22a8bc29c47384470b8e1f15ca27ea710c99115de386c5878d19166e035c6c04e1f939228a649a8a289c3b33745e283c11589386e6718e19961e2cda6ebc9ef1bae232c4678d8c9c2f27242858ae1926a2b8270acbd316c200744f84e1393922cea708cb3914b630645098e0f99ca2d0a59dcb631675383643584551aae2b8c5ed801d14ce3412705c00f1446180c69c8e0994ea26445b68dd11bed381e4e48e07167724d459d4e0796c637266e48b969c0b35e4701c88517d537ee6f088f511e637ec7008dd69bf723cc6fd4e019a3226446bf4dff926624b46e78d789bfb24b44978c8d0c26322a6fdca0b13222da26fcc8f511e637544c88dd715bd2d0e0d88b910a022d0c6e54df794ea32826facb6b178e37ce6f48aea9be337844798d7f141634645b48a091bbb2d045ab8ddc9bdf264454b8a9314f629d45b68ca1107a0aac6d386f51a2537b6581800f130623226f5c95712aa2e965ed8ba51bd327745734de787de1ab44f88b6a9baf25d46eb4de5941a2e9c5a088f315de375459b8b0f17ba285c6f1c99116d1378661486bb17aa2d046efca171bbb14045d34ddb9afe34626ecc98717d9375e58a8aec9bab2bbc4798dd3932236026e8c83d1b4d373e09d891b0f8537363b68cd09b9723cc4b74add91ee23d45e08629039e2b726e4c95712aa11545b94c27984e23cc4c88b68984f23d45778ac7932a264c58a88cc983f1aec4798d7f19c223d460f8c0b15de2bb45b449c1957e2b1c4e04afd91f62a5c57e4a0580a2108c3d4885f0b4e086436b861114092b760288adc944f2ac45134be58a0a2ab44938be517a21c225facab517e92f8e55a8be297272b6c5498a9f03422e4c6134cdf80a2108c3d4885f068e337a6e3c05108461ea42d3803d14092fb65488bec9b8b298c19784ea97d72b5c4a68bea9617274c5854b5f92b6048441a8b5e9b870c144548c7a98cf28fc41384d50b8532d647d848904c232d251eca3d09f217f46334dc192b61b142008b5e998b1b1420f8cc499371b1433a8c9a9b7f23ec3628767196936f651e817f18cd36ee4ad828316bd36e64ad809316bd36de4ad858516bd36d60178c7a9b6704746624db18b4233126d7c8fb093632d26d6c8fb0d4632d26d5c8fb01b632d26d4c8fb07c632d2610c65d11c23082583cab51526261453d8aad0b721dc4583823c9317262c557828c9b4f262c55780fc9b4b2b641014abd957a26e410749bf959e26fc0534b6f92662dba5dfc933177d368e4968acd0e5936864968acd08d5239e55788e70ea5367e531862a9b3b298c0294d9b94c60d7a6ccca6303a1365e53184ea9b2b262c557840692fb2aac4be844c9b2729ec55a874496472ad45914d91956a29ec11e49c3956a29ec23e4ac193762b044e1867c9b1f26ec56089c304552b1656288e910d1363602884230f5216ec66f4d8b956a309a54dcabb136e2a6a54ecabb136e2a72629c93702421edc6294d89926e105c27f8c529b0f24dc18281e318a5361649b86c50c76314a6c1c937025e314a50ec759031a28742ad8604943f1d6450f818c98531d6450e8c2896d305cc5b4854495bf2b7c0b94bd597aa05ca4fac17304ea0bb25e5c17307ee119a5e3cbc705152b8619d80350d4a1ce2599c33b05662ccc5704a29867600d459985f8966b2cd419d4b3b96760cea50dc2b30862286c42d804c96b30acc01a8b5907752d9e15983e515c127ee4fd82b294b7) (ReplayFast.packedGroup 6 0x3b7a781c459063e3022758ca5d1d613c064cb8e0e9dff299c65c4edf88b20c7c74b490b91e223bc0ec8edb1dba073a6face6b16760b6c35684a51be92d965b28ec2923323c44778edb039e28c46ea4d9f93ea3462707c5a306b22ffc5dd8ba91c1d3a3e5048ead13222d047728d7f1a322974747886b1cd62cec5cb85a306b22d444908dc51b3a310474083ef094a14045d281b1143a2d2c54783250b722dea488ca0912f227d468c8a5d12de372c77e89111b3a367c649891907ea242c07385790d6a2ee46b585951dbe299277ec11f1aa615e46498c730ac216545dc4efb92521ab46ce4c61937226ec0448c60922328244bc89f512de34644888a5d1b3d3be64908a5d1b3928664c289bb136e286277bc2570c3e324c601845918113bd60448ba89d97324c63985611d953bce75f87d49da723c4477863103b23b4c65f4ef1941225e44fa896f1a3223bc47881010eee30ec3718be51ad63b4a777c9d514593b964cb8ee497a32f4474d4eed9b96265c4fd4eeb97fe28245ee8de50362339460c899713f53ba67578ec1174d3b9e756897919c227d44cb8991168235fc772c8f31d853b8e5d483fb16953b861168cd696f72dec5da4edf949a323a76bcc19175a2d845cd8801178e2cf45108ed69dbb28c4733c8e11ccd3b6e0b88c149db339bc4b74ed79dae15841eb8ae71afa2f4c2e2859513e2226c6394ed7975a2d845cd8801167a28841ac8bc7191a324c2ca841917a62dc457384d70fc227c276ac1a11cb93b4e60a88dd02e2073a768ce4716813b3e20d8b711afa27c4519873b14c2323a766ccd9161a3972765cae70b2a2f4a764cc19175a2d845cd886b03b22cf45108359178e3ab4452841b08860d344f88d7d16e2297c76289271612338468d8d7f1d8f1cec5198c8e9d8b297c6208d9d15ce00745e94ec393f62e9c760cc190a0233940d84ebf9692336a75ecb4b03612dd64dc89b716e93aee2c88afb199d3ae6580862c960f02245834b7596ea02a2739c9b50cd92dd65ba8e7319453ade318892711be040465f4eb58f1e30d2751c9bb136e3a8a759c86b141225e44fa896f18763462758cd331b393abe5728b3d13f53ab64bc8c2917a93aae6728ea993f63062630c54319a132964dc89b716f6329262fcc5f122e3182753ce6b16762e6c6e48b61174e2eb428081b119ca30644fd89df13c22f0a752cbe71af13a8e5cc8d789d430ecc74fca6f1a012f664a88d0096cb27844ef8bc715d6379e4a98ae69d3724843bb8d9a9d2f2b9c5714e9d97fe28244bc8dcb13ea25bc68c8e9d1b9628841ac8b5115962ffc06f881b00f23a5c74d8b4b036224845ee4e979cd62cec5ff89bd136e3a5c5ff8b61173621ac6f38a2106b22d444de89b719ca2d2c5b88b450f0a2d942dc8bd89bcf06c461d8bdc9d2f2eb44fd8e71158a2e5c60c8b4519ca1e140d88b6517ba297474b877109522f6c6f3845510d6367274ecae114522d844fd8b9b183221ac67281b118762f7273ecae116c22e6c43589291cfa367274dca2106b22ffc4de89b71d362eb45b089f10ee23a5c14f8af5168a2dc467281b112422f7274dcdcb17fe27ec60c8ce5036224845ee4e99937626dc4ea86d89d2f26e44db8c9e9d2b040462f4e93974e14040d88ce5183227ec748c92f125a31c25bdcb7b1b213a3e7358b3b1b922caa744ce6b16762e5c493896f1d1204043bb8e8d1b360a9c6038c5e9d1b115425282db16e53a2e5b08b9b10d618c4572892714122bbc4bc8e8916d22d045d385010362339460c89fb1d0e366c3ef8c5e9d1318c4493810118bd3a0e57589f1153e06846e0847b19293a1e5d68e8716c13a16595886b1242265c3bb8ba71b3614040d88ce5183227ec5d68a2916c23a1e25282db18122f1a6f8c991132e28841ac8b511be22ffc5848e8717ba391c0d88b4119ca25bc60c8e6f13f618c45d68b9b16c13a1e5048e8712f227d45a08b2b0c623a142808ba69d0f34644cb8e8714ba24844cb8a2106b22d44318886b1cde365c74087df0a02319474181b09d0f2e6c5b08bad13f6306467281b10a023a0461d8bd11cdd3a164cb8a2106b22d444c88979036235e461488df17aa39b46bf4b2b932e2e6c5b08ba7175a14044fd8b2b03613a0e46f8d789be339ac59d8a0912f223cc6f08de51be237246bf8a5d0c6221ac6708b09124e365c3ef8c5e9d0325e44c88a0915de2da45d38b409cff23c447789771636337c0d98c5e9cfb34cc5e34e7b937626dc4ea86d8961325dc5848e799816232c46788d11b8d39de4fa8ba7168128a64e38a289ceb2d944dc89b717b239ce1488c9e9ce328841ac8bff17062dc4707ce0f13f539be491810118bd39b6491810118c92b862858e6b138e2b82735cbff1672296c60c8e0e9cd326f44db8aa7196d399e23b8cf89ccb36fc45d8cc69677271c59d4e63926a2cd2730cccd1cbf35ac3714e5d840a270a6c4c9d900c636224cccdf9166e28745908b410a02285c613499b933626646874e5b9bc223d44798ac7132235fa72ccbd30a15395e572850a9cab01445e08d4e9ca716542528d0091cb2a4c4e14cdd8c62248c48e86c718b923a647488e519b939464538c989c9f26544c98a70958f34645634e4d8a162d845cd874713a227cc701c9251c05392e1978d989c9333644f94e47941a2e9a722c9e919a9368e4f58cd4971f)))) (q (q (ReplayFast.packedGroup 6 0x23840e7883f0f6a391c5d68ba70a0206c46728c1916c22e6c11f868710d62f1c59e8a211d8a27c479d8a4914aa2ec450e81530ba203cc6be81b71c553cee6cb8dc51572055c50e8c7901e62b3c7154f379a3235fc79b8e469e731fe463f4f37975a2d845cd886b178e24843bb8ec51b2e27c45288a55143a068472e8b2916060a5c0078ec999b23cd61328cca9da72eb45b08b9b10d63b4c4f98bc7141225e45a089f51e0e3cd468c8eb117fe3b240d88bdc9e6b260c5148a751e6a1a6c6df88bb0df2232279acbad13e626444bc8a0915de2d045b48b61173621ac5e38bff1c923cc40d88bdc9e67279c6564f3193062eb459e8a2106b22d444bc8ecf16961b74797c2b9141d3b3e5d689f3124a2cf4510835916a22d845cd87471c0939266998e9a9da73b4c783899112f228245778b4116d22eb45b08b9b10d62ffc61d8ec903622f72769ca291e0e25e45a089f513062eb459e8a2106b22d445048e991a3239fc7918ed3036233945a5899112f228245778b4116d22eb459e8a2106b2260c5148f251752027c60c8b6117361a1c06081a91c922b2c16381c11afa2dc403781e10ff231e449d8c6c9c932eb459e8a2106b2260c5148f25175206a44c8897914122bbc5a08b69013e306453a88f111de2d845cd83c701822bf4566825901a63c2461a8aeb16e225443fc837f11c2073c3da8e4907d63c9a724c95d15ae28a45d6856d03ea34d43fc8b6117360f1c59e8a211b9e2dbc3da8e4915ee1be44644e49884e0a5c6568acf036e39240a98d7c9c932d845cd80c10d0e31b463c8ad315aa1fd47244ec9932225e45048aef16822da44c18a29175a2cf4510835916a22d845cd81d919ca30647648b4b0b722f84767898312f22afc2218a0e9d9f2b2c1a68ece9d932cf4510835916c22e6c4858acb0d522dc45baca7901a62bf2769cbdd17fd3c8e36e82b917c13c9e19c8c6c9e4b318478ec089029a2bdc6654e7f94ea260c5568bad16c22e6c4358bc712423b144f8829b144f289c24e8bec9e0f28a47838e7f14523c747838f2511be2eb45d385010362339459e8a2106b22d445b08b9b03b218c44918f2716963c8c0788ba91cea2b2c20d834d13e22dc45308a3319213c8e4918bad16c22e6c3188c6e9e3b3c745148f07175a2d845cd87470c623c8c46f8ed3124627cc0a7894d16ea3192791cbad16c226445cd886b1d5a2c246708d7f1d36391a73fcbad167a28841ac8b51174e14040d88d791cfe2eb45b08b9b10d62f1c78b89f31d62391a73fcead114a3cac68d8b09124626445048d191afe2eb459e8a2106b22d445d38501036235e434d8ce516c22e6c3188f1713e639fc5a58f2315963b247234f2d853627c25a7cb4f193d39fe1698e7e9e572eb459e8a2106b22d445d38501036235e434d8987137626dc53a8da91aba30ba794ca6119213c366cb87df197d39d673a84ed1e193c9e46f820118dd3c965d68ead13222c246708d7f16c22e6c4358c3b1c8d3c8e73a84ed19513ac64948eb09e4314a478fc5e318113c465d68b6117361d1c63b893b18e92dd622b8c769e132e6c566825901a62bac5b889511d3d3c765d68a291e0e2d845cd86311e3a237c76989f31256053c6374f1d975a2d845e38ead114a2c2468d8f1d1d5a26445848ce11afe391c4908bad16c22e6c4358bc70eee3b146cb89f114a2295414d8f0914393c764f98d331c8d3c6e14d8df69da72eb45b08b9b0c62237c4918cbf12462eb45d38501036233945b08b9b10d62cf45108359137226ec55587df0d8e1b445d4854319a21f545a48cdb1c8e247c5318e6f9b2e291c48e4e7b930e1a6c73d8f0f9aba36a271bcb611736030459e8a2106b23ab445289771c6e31f42198a049e331fe463e4f07975a2cf4510835916a22d845cd886b0c6228245778bff12f226ec4db8b4113ea33844c88b0916d23c1c78c8e9b124604047878e6f1da62b2c78d89f305a63c7434d8b9916ea2d2c7884f1d97fe35e40d88bdc9e1f25e45a089f519c22c245d68f071e322d845cd886b14122bbc4c88b691d3626ec4db8d1914ea3c3c4c3869b196a08746174f07968225e45048aef13222da44fa8ce116122eb45b08b9b167a28841ac89bb136e3c1c5588eb31e32248c0808ed315963c7434d8eb9185d3c765a88bff1af206c45ee4f07968225e450489f519c22c245d68b61178e26ec4db8d1914ea3c1c78e8979168227d46708b091e0e282468c8e9912f22d044fa8ce11612248c5d68b3d14420d645a88bff1af206c42808bdd168225e45048aef13222da45d68b61173621ac5e38c3d166e1ddc7628d9713e2294452a8f0a9e3b27cc6998f0f130e1a6c65a821d185d3ae675c8ca89e372cf4510835916a22ffc78b8d7903622f7278ccb4112f22824577899116d22d845cd863111be3c5278bc69b130e275473d821d0cda32d45a48a8717ce2d7c61a4f1592463c4e0808cbe9e2306c45ee4f0f967a28841ac8b5117fe35e40d88bdc9e1b32b4654878f04b230d2785c29b16423c2610281a113862ca40038c9517de2a7c0798c349e0f2eb446f8a0912f22d04577899116d22d845cd86311246040465f4f0589521b746524e99941225e44fa8d1914ea261c34d8cb5043a3a624f0cd7d0b262ff24efcba70a0206c46728c1913f6277c4f08e969dbf2e9c28081b119ca30644fd89df13c2) (q (ReplayFast.packedGroup 6 0x27cc2bf8ba919ca06c47a04ebf975a3ac459e8a2106b22d446bc81b11e813bde4c28bad167a26e44dd808915f2332c4ed860315ee33c4715cafb0e6e334279acc4719b226cc79a4ee396a23b8c6724ec598022d02745ce871d623c1c5d68b3d14420d645a88b61173621ac5e38bff12f226ec4db8e8b13e23b145ee8e4703622d046728d7913ea338458485db105e27cc5d489d50a86336c2678b01130e1e4a745ce871d623c1c5d68b3d14420d645a88b61173621ac5e38ead12f226447a081b11af22d7c4f985db161233844fa8d7f168239247234b5f930e26ec4db89d50f2619b45a48cdb045a30d454f837916bd3a1e7588e87175a3a2c4f989831c563c1c5d68b3d14420d645a88b61141225e47a08e4703622d046728d7913ea25bc77b8acb1d7e27c403c85691a322d2c15c8be09def24945d68f0716c22f1c7818b9b0e8e200459e8a2106b226e44dd89b718e6324c77b8acd159e2ea40448ebb17313afe672898316a22b2c69f8f2f16e138ae4928f07175a2d845cd8747178e38ac075815715ce300c5e94e879d0e3afa76bca231bed3afe5d68b61173618c44bc8e47168227d46708ed916113a2e7588e8b175a2cf4510835916a228646bc81b11e8130ae504881b093e30ac68c4c0991361f846044a1993aa286457c866d04ca3afa745cbad16c22e6c3188a0915de25e44c88e871c8e2d044fa8b6919c22c244918e949d0f26447838bad16c22e6c4358b3d1d5a3a1c74d8d7f19c23a2c5844f419e0e2eb45b08b9b10d62ffc2808bdd174e3a1c74d8ecb968225ba742c9d3153e3702615cc2b16e13ac67588bff17ba06c46728e8513062eb47838f2713e62cf451083591d9612d47a04ecb932225e45048aef175a2ffc7588e4716822da44fa8bdd03623a144c18f07167a28841ac8b5116c22e6c4008bc71d963ac45ff8bdd036233947428983175a3c1c79389f3167a28841ac8b611dae2b342ca841915d62dc44e98a9f14f23cda76bc99112f228245778bad17fe3ac47238b4116d227d45ee81b119ca3a144c18f07167a28841ac8b5116c22e6c4008bc71dae2e1c5d68f071e4e27cc1168eb117fe2f740d88ce5132225e45048aef1c8e2d045b489f51d0a260c59e8a2106b22d445b08b9b10023c945d48257191a3cbc5b88e2f0f0a2c940d08cd8970f30d45738b87141e282440d849f1a322dc453a8e2f00e6242a507cb4b0b72283a765c9f11e622f4c57387e11d9534fe53c8815121638ba7a0cf2517513b2e7658acb00f215a468c8b4b0572283a79bcb5f1b59242e65a84029daf339460c8f07175a2cf4510835916a22d845cd880114122b2c76b8c8d16960f5c4858d7d008a3462797c983141225e424f80df16963cbc68c4eb19e0e2eb45b08bc7173624847438e2b1d6203ac5258ae717a616545ec4e859d0a3cda758cf07175a2d845cd886b12423a1c6ce4f27975a2d845cd8747178e14847818925129a221463b4e2b9e0e2eb45b08b9b10d63a1c6cd4e8596823a147234f318b2a254444d8f309c5f26f44db8a79154632ca742c9911e0e2b445d68b61173621ac5e38ae51d5a3a144908e871afe366c67080eb16122b9c7178bd29e6f3c1c5d68b61173618c44bc89f519c22c244b788df0fae39b2798ca671a01376e5338dda9e432d046cf4f3d975a2d845e38f211e793b4e2be8411199632b457b84269d7326ec4db8eb917313b164908ec49cff3394600cc01174d2c2e14b814d175a2cf42a18b0b182e1e3c6784e8395d6274c7414f079e0e28a473f8f0714523b4c7988ed3174e14040d88a291e2e3cdc7158f271c8d38ae7838a291e2e3cdc7698e47175a28a45d385010362339460c8983167a28841ac8b61173621ac0ec8bc7124229747628c411b2e37144f88ae7157228741168a8f01e638ac0db8d7d11d2034c5b88a330e2a3752798cb77175a27cc5d38501036226447988eb11c8d39fe4c88bad1cfe27cc7a08f2b1d62391a7a0cbad1cfe27cc4c1899116c22e6c43581d9178e28245778c3d166e25e44dd89b7168227d45b48e491e821a6c617821d0b222c0457b8d47196a34fc3168ccb150628e453f8a75141a32a466a808907d2127468c8acb07da26fc4f38be91866295c5904f41975a2d845e38b9b10d639fc4f9899112f228245778b4116d2392459e8a2106b22d445ff8d7903622f72512ca2511913cfe4d98cda9cff2eb459e8a2106b22d445ff8f171af206c42808ba717ba26444bc8a0915de2d045b489f5175a2d845cd886b187639fc68c4f29930632d451c8a7914ea2dc468c82671e513cf64a68bad16c22e6c3a389251c613cee32e8f109a0f20a41b98d06922f29ac4a683b31bb7178c6804eb1975a2d845cd886b178e3ab45048eb11c92376a793cacb19ca2eb459e8a2106b22d445b08b9b047e21ac5e389211df229747628c4113e22b9c30c841b17a62dc45a5896314662f163fc8bc491d32bf46548a8703a62d4c6164f379e0e3b4c4c189911d5a282479b8bad174e14040d88ce5167a28841ac898314523c945d48c1916a22d845cd80c11e462d2c0d488e915960a6c16381c113e235f45b881e10ff23c9a474cbad174e14040d88ce5167a28841ac898314523c945d48b511e462d2c0d48a7516c22e6c11f83c715fa2b3412c80d31e1230d45758b7112be08b44a887f911d2373c1bf88db122e) (ReplayFast.packedGroup 6 0x31943ef86c71cdd281e7358b3b132e3c1c5038b6116d637c44c38e7515c23b2464684b51e4a383a646ce6b1676281c5b58df11cea2d845708ec9172e3c1c7758c8d130e26444cb8f071cd62cec5048aef12f229d46098acd06f220547388f2f08aa37245958e8d15c62d044a88a6f14ca2da42bc8c7104ae30aa646cc8d1b922cac7468b411d3a2442646c9971e0e32347388ae11e1e26447758ead1412076471f8b411dca35fc68c8a5d1466037c6484c8d94f220546094e3f9002261c4c889971e0e2824577897916d23a7471f8c8c9e1f265c7838acd0832304c53c8e709d3b28244bc89f51a32265c7838e9d01be20547384f2f932e3c1c53a8c13102a39c44c885a306b22d4475688011e5e20044cb8f0714ea304c40a8e7106f230d456689d5130e3c941168e0f19b6095c14b8c8d15ee127c47682b91d8d3cbe4b78d7f16822e9c28081b119ca30644fd8dfd15963cba609c9871e1e304a764cf071dce3bac58487d711be39ac59d8ec9124e18c46374ec99b922cac5a08e889ceb39ac59d8a0716d63c5c6f8ce6b1676281c5b58b61172e26444cb8f071dd6282457789791be2260c73a8f251c1e12d40d48ae11d8e3c8c76484551b922cac5a089f516d23c5468c86e314ba35ac5c38bdb1e8a327a73acdf1130639ac59d8a0716d62d845cb8991132e3c1c7758a0915de25e473a8a0f130639ac59d8b971322265c7838a0915de25e453a8cfd08aa37245958e8d16822da474d8d530af23c94707825718e22b342ca8419196a2b8c73884031cd1283e50789911e0e3ab4504886b10023c545a08ee51afe346477c82db094a277c6fe881b1d1d283e6e48b2b1d1a2d045078b691e2a2b346a985791c7e31c273ac991132e3c1c7358b3b14122bbc4bc8ae11cea11546e48b2b168227d45b48d3f132e3c1c7358b3b1cea37244fd8c1919ca06c42808b2b08aa260c7928e0f14ea3c8c7788ac5054e35cc785829b144d3c2e7a28afd159607041638e7114361fe40f08c7c9a7f3c5468c86e314ba35ac5c38bdb1e8a34fc64f8ac49d9324844c88f071d5a28244358f1516823b946bf8d1914ba371450e84a90b722a2c5bd4ec78b460d645a88bff16962d0c5624e3f84ae30ae7928e0e99fb260c4c889971e0e168c1ac8b511d5a20047928e0f19fa14040d88ce5183227ec37c892f11e624b46fe88c918e235fc56588bb07de2f8457a8deb18562d2a67eccfd174e2d0267ec86b14ea24844c88a0915de30f459b897916d21ddc04f82571b2e33f45288a55155e2c8410286f91c7d327e64f8acb069a110c7388ec71435327e4c189971e0e2dd457e8e711472099c6ea4d3f870224625c3c983132e3c1c4dc89b7170e2dd47388d3f158a0c9464f83b9016a2bdc5a48ec89a7f1aa448c4f45959a09645718eb792a23832513ca7513062ab45134e759e0e265c4c18f251c1e24844c88ead141221ac3438e750d0e0f1c783899713063c9470785a306b22d447918eb71d6539d678a8b411dca3a046bf85011a3206c452e8ce51b2e30640ab87df13f624bc4998c549e2b2824577897913ea2da461d8d189d6f14040d88ce5169630644fd892f11ea23dc4998dff188a11dc0e74eb390d62e9c778c983124226445048aef187a2cdc4bc8b4116d21ddc6cb8e8794aa3a1c5904df19cd62cec5038b6b16c22e5c7838ee7132e3bac58488df1be21f5c10080f115c2383c2a18ef11e0e3b9c58488df124226447568a090c6221ac759886b0c62237c4908f070b460d645a88bff1d6e25bc78a8b4316962d3c6f58a5f1b2e1f7c65f4f159682265c78389fb183233940d88501174d3ace7598b411dca35fc68c8a5d1b2e1f7c65f4ef188aa37245958ac516823bc44c8897914122bbc5a08b690eee24845a78bdb14be365c1538c071e293bc67788acb1ce937c67838ee71612237c7358b3b140e2dac5b08b971dd637c47a289211322265c7838e6b167628245778c3d166e25e469f84551b922cac4fd8b4118322da467287771cda06c431385011aa6365c5288a5f14aa3c2c5ed4f4595c23d0c7a24b4f937226dc14d8325169e3362782c8751e093d166e48b2b16823a227a1c9210c6231ba69fc92114c63c1c4dc89bb0c6221ac6328aab0fbe1b1c3688d971c1e291c2a1891d19a2247c7794a079e0e279c7754cc39562261c4cb8f0715d227ec5cd823f1496292452f8cc313e239c45038d3e93cf265c7838ae913f6306467281b10a0226444bc8a0915de2d945a08b6913ea2e6c4358ee7187a2cdc61d89210eee34646cb8a551642081475b8b091217260c5f64a0f95a2265c7838eeb1d3a2442717cbc705b612946f949e38d36260c4cb8f0714123cdc68c8a5d170e34fc57e8ca91ce22a0c5438a390f5623a46488bd713c61df438a8a1a970f2b2c48c4f3794ea0a6c57e4f2d932225e45048aef15d23c1c5b28b4116d227d45cd886b187624843bb8d191b2e29d452f8f2d15f93aee4cb8f0715d227ec60c8ce5036214044c8897914122bbc5b28b4116d227d45cd886b187a2cdc61d89210eee34646cb8a5114be29544f88b210536081437c8df717162fc27a0c69b130e2bf275fca831b7d3a2e5d68b6117361d1c5e38e8b12962f4c5d08ae69d1724945d68b6117361d1c7184e87840a2fb2758c7f91c593c1e7838bad167a28841ac8eb11d0e3a2c75f8a191dee))) (q (ReplayFast.packedGroup 6 0x346452e8f071d523ae466a8acb07da286c6474e2b81122be466589db0c0638ac61a4c5584ae187c04f8c5494371cec50d4b7388aa067c38c8b729d77265c75489bb136e30ba61ecf07132e3aa44c38ee71cd62cec61e8ebb1db22e6c4358f0715d238bc7654ed99db22daa75dcf07132e3aa44c389211322282457789791d762e6c574886b16ca2d045b487771b2e297c4f88b5f13e63cb45704ed99e0e3aa44dd89b7143227545848793105e19b47078b4914593cb634d8f2c987b30f47358b3b172e3c1c4cb8ea91dce26445048aef12f23b6461e8f07132e3aa47358b3b10d6246450c8b6b1bea2ba4765491990d618c461e8e6b16762e5c78389211dce2644584891916d63a1c6cd87df18bd3b665cd8dc916563a345b58b4114322da45848e9b054e301c76c4e93932225e45048aef1cd62cec4cb896f1b922cac5a08b691d360a9c6038f071dce3b64584496f9e0e21ac4008e9b12de3a4c5a04ecb9d362d947654e879e0e265c75482db094a0fbc5af8ba4987b3c1c4cb8ea9124226445048aef187a25e475d8b9b15d2246443589fb16ca30645a08ce516d23c540d887770a02365c4c18e87166d3aee7358b3b16c22dac78b8ae0923318c47838ee7161224845048aef12f22ba45b28b411d2a2da2754c5a306b22d445ff8d7917f22d0c7544e6f90d636746cd8a4b14be03ac6808ba4940f3c1c77389911dd639ac59d8b97140e25344948e6f12321ab42908ebb161225b46ec82a71aea31dc49d8c7492333c1c7758a071cde25347358b3b172e265c50489791232394c3bd865d032e22cc7078be114ea3ad45708e7d19862d825f0cbe11b963ad422a8dc916562a1c53c8b4117ae39c44fa8ae31a3229bc0cf8d2914ba10946204e539cde24a44a68e6b16762e5c50489791ca63c1c50489791d0239bc7838c3d166e29fc5708e7d1d5e295460c8ce51d913a066e58e809ca737245958b4113ea394c5cd8b6115c21a6c22a8987125225344cb8f07137626dc53a8f371b522bf45ed8d5d0382297c0708b051ce2367470683b315c5394e68c8a5d1882047c15389e71aea31dc49d8c7492333c1c7758a0712523b9c4c88e6b1676282457789791612246431885cf0c4e37245958d5316822da44f38e9a9bb3265c7838e6b167637244fd8c1919ca06c4280897914122cac5a089f5187a2cdc6208a5514ba2c8468c82051bb125b629086ad125225347358b3b172e3c1c43588010e8e36746cd8c77149625b47298e8916823a444ef4e898d5a21ac5048aef12f23a6c5b44ebb8a421ab44a68e6b1676237c75d8dc916562d047444ebb925218c4435874718ca366c2938c7697c33c1c50489791d01310622a89291b3a31040cf8b729d032b8473e8ee914ba3c826e5c86b03b239bc4c389291cd62cec5cb89911e0e3ab45048dcb16823b946bf8e811a32140452e81b11b3a3104672819f01c230644ef8ba517c224b4498823f078e07644cb8f070b46308456e89e316ea3acc7384be19d8e106c2dc8be09d671aa43fc8c4a93c72b2c3818c150bf635f26e5c9291322282457789791b9627d45b48d1913c629746ce8c41033e03845d249598b722f8275ac69b130e26ec4db8dbf1b5218b46ae8cd5160a3ad2764cdd9036214041028b2094ff29d40608987132e3c1c4dd89b70d3636fc6d48afd0c5a357456586dd03820b1c66a8b051d8e39c461a87f90f1e383c63e8e2d03c21ed456e8a1a93cf067c38c8bb89233053c46f8c6e99471b746514e6f9cd62cec5cb8f071dce26444cb8c3d166e28244bc89b9137639bc5848983123214843bd865d13ce383c7638b6101122b84665860311762bdc69c8bc915f6109c6688ccf0d4e1cdc3b68345186a09646df8ca9150628e453f8a7914ea2b2c20d8e711316284458989fb1436306467281b10a023a047728b21168229540c589f51e2a323468c4919925225344c88e6b16762824577897912321ab476449199e0e3b9c7378b09129a39ac59d8b9713222824577897912323c1c7738e6f1612260c494894d1cd62cec5cb8991132e3ab4504886b0d0e1d1c4ac83c710d63c1c7738e6f1612260c4cb85a306b22d4453a8eb31e0e3b9c7378b0913222824577897915d22f1c5b28ebb16822b847248b689d672d8457086f91d66232428088bb036236fc67280d3183239c44fd8dff0ff23b1c36e8be092b33c545a08ee51afe346452e8ef91b2e31046e2819f01c2055c3ef8a1d13be37ac5978a8f125e24cc5698c551c1e02244ac491988aa2e6c6e48b2b16c22d0457089f516d224645708983125225347838a751dda0a9c2128d751be21b7414d8ec717b6038473a49199e2a346421286e31ad6246452e89971e0e27ec60c8ce5036214044c18c3d166e2b2c5ba8df11ce22a0c51c89a104ce1c545ed8a1b11d209ec6668475164132363718d6b191d3b267648dc916562d045b48e9b054e35d44428c769d9324a443587471b36055c63b4e75907631d26f8c9971e0e2dd457e8e71159a09645718a6f033e34a24acce5d15e2332a776c92913223c1c5048aef187a2cdc4bc8eed16d230643bb8e9b19ca365c0cf80e10e3206c45288a55174a1404590829b040a1be45c5cdf7171627fa737c929129a26447358b3b14122bbc4bc88df029e39bc6e48b2b16822da473686271aa63a6c0cf871912b139be531863110d6) (q (ReplayFast.packedGroup 6 0x2bac48b8f3713e13216514825d1c8d3c2678488eb16823c1c64285051c8d321678488eb16823c1c7568b0919c235fc3b18e469ac31a1c3da8cfb041231e2475cf0714122bbc4bc89f516d2338424b8b089e133ab450489791e1223ac7848ee71612237c7358b3b1ac23b1c6428f091ac23b1c7738b091e0e3b7c7748f0515c210f47754edf9dce2c245048aef12f22d045b48f0707be3baa642cc8516ca2e5c7748b6b1d4e25340a783c7148a3b7c36e8a9110ea37dc5e68ca2990b3c1c5048aef12f22d045b483df1dd535867848ee71612248c46f8e6b167628245778979040235847848ee71612080449188df1cd62cec4dc89bb190a2d045cb8ea70c6231745ef8aab11b21b44780854319a2196c57a8eeb1cd62cec5cb8ea71dd23c1c21e8ae112ee265c61e8e711d62073a642cf091dce2c247838a0915de25e45b483df1dd53c267838ead141225e47848c851e12248c46f8bad16c22e6c3188bc714122bbc4bc8c171e122eb45b08b9b0c623c1c1008ca11d8a2d0469b8bad16822e9c28081b119ca237c5b08b9b0c62248c1008e4718ba2eb459e8a2106b226e44dd8aab0da22ea42a18b0b1de6334269bca29087a391a60bcc171e0e282457789791a6e2eb459e8a2106b22d4471b8ba70a0206c47828b4a9c6f2d447838a0915de2ffc4bc8b4116d20f7c5ee81b11e0a2d2a69bca29087a1a7c5b48e471681305e4f9894d029e2c645b48b41182e391a642cd1913ea35fc5a083df1c8d305e3a3886b1a6631dc1428157148e36625a7c6d118b93c265d68b3d14420d645a88b61173621ac5e38f071d5a22944bc8b0919c2346c4fa8d7f1682241c5d38501036233947848bad12f22c2467089f516822e9c28081b119ca30645b08b9b06122cf45108359178e3b3c5a78395035228a45d485431c8e2c2c4d989a319b6133c0de8b2515ea2bec2768977182e32a45b883450f1e2b2c14d8d7d15ce27c42c98a5f02b632125a7c979161233844fa8b411d5a35fc7838b4f12f22c2467089f51682391c4bc8b0919c227d45a08ba70a0206c47678ce51d5a35fc47888ef1a6e2eb44bc8b0919c227d45a08ba70a0206c47678ce518322cf451083590a862c2c4d989a319b6133c0de8b2515ea2bec2768977182e32a45b8834515961fe471b8d7c969f28a412e8e469e132d2c7848979161233844fa8b411e0e2d3c514825d1c8d3c264f98f3d124a3c9c4f88a2905362a547238d331e1236646548a5509da28745c4820510ea364a5a7c979161233844fa8b41174e14040d88ce514ea2b4436e8e47169e2bf465489b309da2c942548c46969f2eb45b08b3d14420d6412c8f09186a2bac116801d169e27c2585cbad16c229d459e8a2106b22c2c2a18cb504b23c2461a8aeb0f1e007460b89f115f60a6c71448eb9a3227d46bf8ee516813b7e76f8ae09ac3358449188df1e0e39ac59d88eb11e21a7c58c86310b9e189c4478b9b1a6a355468f8d2516d621c44a68e93165e25bc6d04d6196d22d045b28b9716d63a9c4a688710c621d1c5978a0588ae3172762cbad16c22e6c3188ecf1d8a32824bbc9bd136e034c0e08b4499432824577897913ea2da46708b0911be248c58c4d37975a2cf451083591752306478383df04ba28a44908903120a241c48488f111de2d845cd868710d62f1c5488d37152229d45d68b3d14420d645d489bd136e256c61a822d19422eb45b08b9b0d0e0f1c75688a512ee2d1c4708a050f6a31e41048cfa99432dc406981c119422d143c2840315ea2c946b08d63196a18b44be89af136632bc66b89eb078a143a69bcbd315d62b9c12c8d3703c235f41638e8314be056c6cc4b478ff225441d9837e994326f44db81c119422d1c5a24e49884e335275cc6c1165d3b0e4cb88f71d853b7e76f894d0e8e24944428c7698ab26ec4db837913b61b624dfcca9137e33525dfc9b913762b5430f8f010112334269bc09f0c82046463c4b2b8df22fc424e8cc69d27189c6aa888518ed383e2548c4692df187c5b74c2388b20d4c63b4c3d932e30f274fcacd06f220545758e7112963a7a48ec5e315d536860f7850912c6093c6d04f3f8a863cfa522c92d126607ba523ca47148a247274fcb9b1d3e2baa5f9c6f917e53aa64cb8ea89dab2cdc5288a5f14aa2f6c76a8b209a0b25446824c3987de311c0d08ba498c33c942a18c611de726cc7794b8f8df22e3c61c8c231b25286e52e8d96994726e44db8ca296cb2ba45b24b47968e100a61ec8f51d8526fe1f689be940f1be45f14f0595223c12611c76d093a336c6118cc898732ca45818297001e30e466d4f079e0e3bac5038c3d132e3aa44c38ee7137226ec50d896f0bb615fc5848e2b1c1d25be61e86ad1e0e265c7548987124226447358b3b14122bbc4bc89b9137625bc7498dc916562d045b488f11d36047c1538d351a6e35d45df8c551c1e022457c8ccb123e180c63b8afb15aa334250dce6b16762e5c7838eeb140e30f44cb8ea9130e26445048aef12f226ec4db8a1b187a3c1c4cb8ea9130e26447568a09137626dc0ec886b1d72261c4c88f0714122bbc4bc8ae9178e2d945a08b691c923cb45704eb996c22b8434d8c2f043a32d451c8a751e2a2d047728d7f1a323ae45658dd494372e6c6e48b2b16e62d845a08ae113ea2da434d8c2f1d36087458086e3196a18b46b58a3914ea) (ReplayFast.packedGroup 6 0x307e4ba8991183d328650b850517b9305e648880719993c261978f091b893b5e4c3869b14ea3b5c6d54b158b460d645a88eb113f626744cf88cd1c662c1c5ab85009c6738cc4688b149d63309c5a08ba716ae1402583c99713f623cc5d38bbb9682378a5e6c995132638cc4664f0d924218c44358f0c9bc7378c5774b3d9d5a265c4fd4bff924623740808497197d3c4e49188dd1e253a6654c89db1acd28fe5c88991147e3a645ff8afd18222c5c6eb8aef12ee337c5878b371b022cf45e6876316592f366eb8aef161e2cdc6c08171051e23ac756899713f62cb44908c3b0eee21ac08f86e308aa2e6c6318d6b16c2296c7098b97159e398460a8a3315962e0c40a8bcd103601e412b8ac517b62c1c5dd4bcd9c2e329c705862c967b2c3c4758c111bae2bbc4bb8b1719be2cdc6c08973119a302c59e886b18762cb259ecdd715de2c3c59b8d81092e248c0b889871d5a296c7098b9b172e2cb472087771cf62dcc730869b16d628e459e8da89b47368c5894e5194ae0bf47284cf78d363afa61bcc3719ed328e14b8be6947f264474c8bff15fa28fa489c9ad1352244a782cd930522270a76fcb0d13853c460f98b749d7f23245f18ebf11752a265448daa947f375c4658aef12e6233458b8b0f166e360451f88dd17ca2cb251fcc0b1bae2bbc5878b371b0223ac4c38a311d5a296c4cb89fb147e375c5778b0f166e36044c38a3113522cb449087771b8e287c2dc8a8b17c528fe5628b2d187628fc4358acb10361aa45cd8b8316c22dd470b48d593522f8a716cc331626026c4c54e9998222c5c4b98f2b1c662332751cb6b196f03846cc4cb199621d3c65b4e6b94ae11d46664be582021ddc5f24e0b930e29e440a8dbe9b8f1d8c23a8e60947f297461d8e5f17d1398652e8e611b2d2ffe6da8bff162e25cc57e8b91182228fc4668dc7132e23ac54886f9152e26ac4d38a7513fe261c70588c8947f2e446088b1712e63cac71988cc938326144644dc395c600745ed497791de25da6e3cc0b1196233c6e34e0b930e29d454b89ad134e272430188bb001e382c5e48d431b7e344c2e88e251b85314e4ec855718a536d65c88e199c32375c70d8d189c3338645054bff93222ffa4ffc98706f2276c5c6c9b51b59370e40a8dc295fb33845c88e1a97ff2ffc5c88b2d124623ac7208ead158a265c6088b1712e623347198f2b15fa261c53a8a97135a269c4d489ab13923ab452d8923171a39ec4358ebb143e2a3443a89ff0c1a0c1c5948b891a22344c5e489db19e217447128db5102a270264dca3f1935383e4ea8e0e95fb261c34d8afc97ff2e444cb88eb142627ec5c88a1314b62c5c6088973119a38cc59689231c823cac5ff8a75130e1a6c6df862d1b5e36a454b8a1314b6384c4d389ab162e30444b988cd1c662bbc4cb8d6713b627546a18e6b04f233543c78bba9cd739ac5878b369cd7374c73586310b9e2e6c4f38b6a97ff2bbc73d8631171a39ac4c38a97134e26ac5ff8ea313aa24aa4bbcb0f166e36025c6cb111ba524ae68884ce9cd7248c74a8d81161e2cda751c27917fe3bbc5dd4bff8e1e0b4c4f98e169e572bbc70cce1917952cf622a8b89164a362c5f38bdb1e6f056c5ce4e7b9c262e6c5b08e171d1a2e5a75dca551b892bfe57f8cda97632e6c11f8bb114d627c270acb61178e27c470a815b15cd2fce5488bf29e13184c6cc4e339c662c52756cb111bf123ae2d1835916a22fe46bc8c19132e27ec6fc8b3717222c3a700cde111e63802642cc8511d62d047838ead1e123c1c3b18e469e1335fc6708b090a0a391a642cc851e1232147838ead14122bbc4bc8ebb1e0e25e473d8f37190a3c1c59e8ead114a25e46708d1b13ea3cac5a04b3d96120f7c5d6869b130e2cf4510835916a22ffc50489791c8e2f745a081b113ea346453a8da91aba3a8a73dca290d3e09745848ce113ea391c5a04ebb9afe2da46708d1916822c247958a29087a391a784cee716123c1c7568a0915de25e47848f0707be3baa784cd7f16d234645a08ee91e1229d475489870d3636a46ae8eba9e132b8421e8eea9e6f3c1c5d68b3d14420d645a88c8517fe25e46bc81b10a022e9c5a089f519c22c241ef8bdc990b32144758b411e0e3ab479b8b411e0e1d8c7234f379afe338458485051c8d3ce63548f38990b3c1c5048aef12f232147738b091e6e32147738b091e123ab45048aef12f239ec7358c851dce2c2478383df1dd539ae6bf8b691a322d047358b3b172e3a9c060863116ca2dac0a7892b11be265c7618c3d130e1a6c53a8dab171a25dc7388e991d8e1fe44388c5d1c5a31ac46a81ce9e6f3cdc78383df1dd53cde5b48b411dd22b8421e8eea9da3002c7164e998d36261c57e4e7b9d5a282473d8e991dca2d0273dcd7f1cf63462642cf0714122bbc4bc8c851da232145d68f0914122bbc4bc8f3713e625340a78f11190a2eb47848f3713e6053c49588df16c22e6c3188b189e232da45d68b4112562d845e38f111a66391a768ca29087a1a7c5b48e4716812bf656886dd14ea2bf279bcead14123cdc78383df1da23a6279bcd7f1a3239ee53a8e7a990b3c1c75688a512f22c246708d1b13ea35fc5a08c85175a25e45848ce113ea2d045d3850103623394784898714ea2cf4510835916c22e6c5688e7b0d3627cc6d58cb5171a08744bb8b7118aa))))) (q (q (q (ReplayFast.packedGroup 6 0x23344ba88eb132e27ec60c8ce517222bf460889771cf218a45f28b2d11be18c44938dd7098232fc6e98b0f166d2f964758b1512e223344ba899713f630646728afd1cf2237c5888b911822375c57789770c522c3c59b8d8103662f9459689271ba632fc2e786271aa6375c5878b371ba6249c53a8aef1b02296c7098b97173611544d689a71d3637b475d8e7b13ce294452f8a1f16d62f6c5d18d8b12b60c1c5e18bc90ba238925f2cb1512e223344ba899713f630646728afd1cf22e446eb8aef161e2cdc6c088eb11be36d45f28b2c9a4f29e45518cea96232c446728c19132e27ea588c991162a2c444b888cd12ea349c58a8b911b6a265c4fd88eb1bae2bbc54b8a75165a26743188f131b022c3c59b499d9246296c7098dd715de26b44d389a908aa2c3c5cb8b371b02374c78987770c4e223c4ce8d53146e2a445628ded17063c1452f860d17b62a8c6894b119622339460c899713f52c464c88b1512e223344ba8d27162a2e4447588e11bae2bbc5968be516223602693cafd1cf13c2652a8f089c3b0ecc70e499d88ee23844ce8627111e354c5248d26967b2a946c24c6f8fae10f46374b15962a30646728973162e233459e8e32960f25444b1837e933b23844ce4cdd92423aea556cb4116d1298e5908b36933b08046374a499492365a786ce3311992bc65788b2294772a746c248dd9c66233267fccff0b2a3412757ca3111c23aba6f0c94d0a4231da632c7d718c928de470800b146e349a5a7c92301e22d3a76bc6dd1dad3c4e1ef8f129bdb248c3bb83df1b2d2cf65c88f2a9d5f11dc5174eb1964a28b2624cb911e5528fe46f8201163123ae4758a3f18923ac44cb8eae940b248c63a8b1d12362812757cce518323abc50b850113522cf42d189fb174e2d046f68a911bc2285c1ac8bdd11ba28ec6728c191672381c5748e13172e269c4d58b511e1a10f4711899d1696298c1698aac94c7298c66e891f0d362c1a786c92318322ce4703886b0c622ba47098cbf1e1a31bc3ef86d10d8e297c5238d9b175237ac48f801316d6362c5868a2c9bc32b746728c1915d22ce47098b97134e26ac1ac8b511bc2246c471899f0aee359c4918c191672381c435892d142e269c4d489ab1e0a18341838bdd150e2f2475d8d17133217447128e6f152e32446884d67969609e41698ba91ace2daa4cfc35919ca306459c892f1266381c6f088e31236130449186870c62269c4d58b5118be267c5a58ca1175223a460c8b391c0e13043188c5f142e10f45ee48e99c46359c4744ded983e2fc437c8dec9acf27547778297152e3542474ce070e8e2ba47098b97142e2dac4388c7517ba03846f5829b1e81267e50b899d133e2f726f0c4c11246339460c8b391c0e18c45748e13134e26ac5a88bdf197e0b2c711899d16960b4c5564e3b899e311a650c7b518b12ab65b589d50d362c1e54b8a75130e2e327a0ca751e81267643a86dd1dad267e21e8e169d633ac44cf899d147e339460c85a306b22d445ab8501160e38cc4664eb1947e339460c85a306b22d4475889fa989328fc4758c49147e339458a8c189ce739cc2664e2d9a722f247164913930a26a45f14c49932e31246728c191672384c5cb8a170a022cf42d1835913f637e47038e5b15ba2e9c59b81d90b5621ac5a08913142e306472d8add1672381c4358631134e26ac55689230982328462f8cbf11c62f7450d8ef91d762ae44cc8a8b1c76324454b8d109227307c5ee8a5d1242244c5458a93164237ac17e88a7065e39446cc89fd14821afc65d49139cb629744c28a170a02339460c8df915ba2ce470385ab03b22cdc7098b9706b22d444898b4b1bc204e4711869b11d2255c4aa8d6715c62b9c34d8b51169625c44e48ce50ba237146858d0d1602382c6df8b71153628e43548b99142230dc5604dc58ba227344d489c90c1a0e8c32984cf138638947528c0491d32c8417e88a7065e39444fe8a4115b232ec565838111d237aa6f0cde111e626446bf8a97124229744c28c1915ba2ce4703886b03b22ba44ab89551c26375c4d389ab06b2371477c89991872388c34d89ff15c62b9c79489e301e623a2794cdeb01c23ca46518b6a950f269c4d58a9913b634426b3c69b13ff2a5c4d389ab13b627fc6b38a871b6d30e64ab89550d5a2dac4ea892b1871244e4c289a90b722f8a59fc9ad135226ac59f8bc9122630cc4d28bbc99232ba460c8b391c26276c4ea8d1716d6176c070808b1c4637ac5d48c379c4a03cc39b878f186d31264cb8ce518322cf42d189fb142e14046728c19174e2d0459c8e0710d637e459b8ae91bae38047098b97135a269c4d489ab1892375c7008ce518322ce4703886b0c62285c49188dd194232fc3ef8a1b17b9312660f898517ba297449088c7027231245408a8b15262c846f5832f1b3203845b589d5136a34440c784cf11921a146234c4999ca30647118a5d130a28c459c8e07047e07646fc8b37142e14044d689a7135226ac1ac8b5117c616e45a58c4916e2324456581f3197635f455788b71642125454b8a791c1636bc4ff83a30c5a368c6a14c91930a2dd2751c32f1d45231e4908a5d14c628c443581d91bf22cdc4798a3b1196231c6488ccd182e286c77c8ebb15962abc6be88e715722c843d98a8b1626319c5e48a4f02f6294c1c98deb04f630b2624c6a91891) (q (ReplayFast.packedGroup 6 0x339460c8b61178e2e5c7538747018228841ac8b510df2166414d8115008a2d2c5148b711afa37e45498c85130606846c88b03001e23226fcc9f308a237e4438812d1e063ab46368ba90ff23bda4fdcdeb174e27ec7604add932232126bfc9911909346e5d68b61178e34cc79d4a13941225e44fa8a131a312dae0c78983119139364c188c89c733c1c50489791c71244e6728bad14420d645a88d79122628644f94b39978e2bfc575895315ce3ccc1168cd89e671e545928b5309da3ccc5f74aff953e274c5934dfd9d4637f40e74ed3845a3b4c20889b315fe32b260ec99718392d365a68b3896cf265c5b38e4d140139c64cb8e7096b3265c2d18b591cae2eba599c99716652cee5b58b3a9b93372459d4bd597aa346a6efcddf1afd33be4cb8cee99e7265c6794cf1932e33c26a1c9971a85345e4cb8d169c47265c5b34b97972e2cea4fdc99713f528864cb8a209bfb28244bc88ef1bc53a8e504897911e2378a71cc25d1bc53cee4a68f3a9227265c51083591dee3a2c3608ba89e7f2cec5d98bad172e3bac7538b411425367e79f8d9e9bf3265c510835916a23c9c6bc4eb3932e28841ac8b511e7a35e279fcf07141225e406b8de294273c1c50489790ec6378a5ddca0912f23c1c09c80d71c8e2eea6c4caa91b11384e4ea8c469bb7252c6ed4c1198223252703caa113a22c9a708c529052a2ff251dc747129630a26dec0fb1b793ab64388eac9a17342c51d4bf595223642700c52906a631a247fc52915cd234622e8a9519293be609c8ef89d5b15fc2e38b1c9687285c2808dd714aa29745908d19166e338a52dcaeb1bf530a649285e31c612ede55086191b12182c64a4b6395de2c5459b8bca983b2d9c5b0850a946323c447786b91cd629045188e51183938ce4b98b17119a38cc5c88f2a96772ce459d88eb16c62eda5eac8a51bbf1aec5a08ddf18522f5259ccb391832339452d8b431d593b9e77388ea919f233c46588d11b1937ee5b08b9f92f22e7c4754f0d92e62c5c7864c119b0a11ea60fce950e1e2d2a6eec8f11bba378a58acb0f16ae2f7264cc6b9193123ae2d1835911d62c546eb8c1f182237ec47f8e010afa2a4437c8bf491ff37ec47f8e111c0e1d1c40086871c26284c5a18ce518322ba4499892f1bae2d446f28a5d1e7e375c6fd8de514262d0c5a88eb3130a297450b850111fe3844703886b1c262e5c6fc8b3715d224842dc891315022a2c5498e3916423a8c6f54eb39696284c5a18ce5126224b447f8e111c0e08fc7598b71183220046fe8e23092a3b7456e8687126624bc6228ba9105639247554f3f924215f479f88ff1c22384c57489a90b72332447f8e111c0e21ac7098b97142e140465b8bf499932dac2548af119913cfe5a58edd1bfa381456e8e2316d631145d481070a862b9430181bd1e7e332a572c9711a7a2bec5724cb7924237e459b8a8b15262c846f5832f196d37f61ca881b1bf939260838af71c9137ee4d4898317da375c6f28b511306285c2808ba7168223fc7088e070e8e1a1c7098a13168633945748933125e27344b88dfb1d762d4454b89831bae379447f8e111c0e08fc343886b14262d0c6728c191c262ba4499892d126224bc4d389ab19ee2d2c76e8add1d662dc453c88151c1636b445d89b513aa332c5b58aab011219746508ba89d77248475d8a170a022e9c5a08dfb130623fc7088e0710d6384c5cb8a131686339460c8df9166e26b44d485b9143604e47118ebf17c6034c5498b711bd628cc1338a109d772d2c76e8add188a2ea40448e0516d6150c66586031a7634f457d8d8f19a227e416e8abc9437248450d8ebb157225dc5904cf794ba260c54b8e111c2626a42dc8cf71c72388c5b581391df530466088b9119ca30644cb89fa9d4325447504c11983e30444c18b0f181d370e22a8dc317b6277479b4e1797b629ac5718dc3076634125c1ca411462394457e4c119322304251ccacb159e32b2730c1a90f6a320a755c985199530466088db5132e3aaa71cc9a7135226ac71c4c1198222c544cb89fb183233945c88b2d1bae2bbc4358c3b1b022c3c59b4ac5935a26a42e88e2c9b8f1d8c76d4ecd95163b324bbca8b1c5a0c1c7824c11983e2c5452d8dd715de23ac22a8bb3132e27ec60c8ce5172230444bb8b0f166e36045968dc7158a1d8c7098b9713062a5c4d689a7124230ec3bb82a70dc63abc6b5862902e23b6c73083810d52206c51c8bdb1706385c5498aa301a62a226e3c5b91bae2bbc5878b371b0225dc6088983124230ec3bb811f1a62371c5208a310c52394446a4e398952275471c8b2299ef260c67b4dc79306371c46aca1f1516235265fce2d03792c462b08bb89c9729547254c1f962a23ac2d18c1f13222c42572cd8f13f1307e50b8501174e2d0460f88df11fe3844703863114262d0c5728dd713520d645a88923197e37946378e17171623fc7088ae511be381c318892318de385c5098b4319ca2d3c5d483c71c262ba45a88ed116e2034c0e08a4516d632a45ba84ed13663ac25c5cadd17be08045a58a9110ea1b745c54cbf942e14045d38b41183e248c46f88ff1c22381c3188e13172e284c5a18ce51832375c4d689a9197e37ea522ca9111be25340a78c21148a2d2c43a8ed6997f37942828cbf118e130456e4afd91de23c43144b1196222c546eb8aef12e2) (ReplayFast.packedGroup 6 0x2eb477586ad110a2c7262ac991190a346c7678bad172e26f44dd89b70d36270462a85b91d8e21c46d48991190a346c7618ecf175a26446428c550b723b1c43889c1172e28244dd89b711762c047058c2f1ce219747758a1315062d02761cccb1d9e2eb462a85b91d8e21c44e08b97141229e47388eeb14262d047538ee50182377c68c86a91d8602247804da99b5232d46ae8403185e253432e8eeb1252284c5a08ea7186a1d1c7388c75168a038430c89fa9d871b0427e8c82986b26445048a839d4e3b940608ddf1e72346262ac9c11322321434d8d1b1d9e2eb45cb89bb136e232430188bb001e2fdc57d8b011b7e2c0c2768c2f18aa2a0c6c8894d186a2b4c7228eeb1d8624a45098f0116821dec75387470b8e2cba4e0c69b1322321468d8a751b7e1be445d89c09d9f2d845e38bb30e8e29ec510835916a226ec4928ecf1afe2a5c4c88d1b190a3c0c4c88c851a363b3c50489791e562ecc43589bb136e2fe44c88c851a362a5c6bf8ecf124a2d845e38a0912f23cac5d9874714f628841ac8b51137626dc7598ef70d362ea4617861f043a19b45948af7196a332c4648a83093a0b642dc89c3136a2b4c48f8c69165e34cc3608b7a9d6726446428ecf141225e47958b6114420d645a88d79036214045d38b411d6627c45498f1b141225e47678a2106b22d446bc81b10a022e9c5a08991190a346c7958bb310d62fdc5c48b2b1e2a2f7278dc70717ba284c37c8f1a97f333945fc81b10a0230bc5d3821d16822ca457b8b2b1e2a2f72781ca291e063afc0d88ce51af23bdc5d4861f0afe300c63b8aeb123e0de457c82d91ce53afe50489791e5614045d38b411c722f72759cf07141225e47678a2106b22d446bc81b10a022e9c5a08de3120e24945b08bc71e563acc5ee4d9f941225e46cf4eb98c3e3ae26bfcee916823bac6bf8a130df23b3c754898516c22f1c6998ebf132e3a7a75fca751d7e12747324f278702212c5fe4ecf924a2d845e38f07141225e47678f271dd22d0465289f11bc6241c7758eb3976621ac6998f3d94be3662652cadd1d9e3c9c7748b41194a3b1c32e8ecf1e4e3ba45a08add194a3b1c4a689251dd62d845e38bb30e8e34cc4388c74994b2a4c3b885b9194a16645098eea9d9f2b747678d1b16c22564791841b13e23cf47748b4114263baa767cb77124a2d845e38a0912f23cac5d9874710d62b5c7678d331d6625344928f3d14be3b1c6cc865d10763c92759c9f11d663af45a08d7f144e284a759cee9168235fc5098a278536289a792c157165d3b3e7758bdd1d9e06c2760c87517e9346e4c8898319093b3e510835916a23b3c5a54ebd94420d645a88ba71c8e140468d8ebc91b7237c5a78f0096f73af45ee4ec3937226ec3c78cd29e4f3c9c5144ea3932228247518b411d862eb44788c851bbe2dec46d8ec113e6289468c8bbb1e773c5c5144a2593062a4437c8a251bed3b06510835916a23a8c5a08ec3174e14040d88c8513062dec4ac8b4b1d823cec7518b411d862eb45b08bc71a66391a79dcf3b1252391a760ca2106b22d447518b411d862e9c28081b1190a260c5bd89591696236c6728ef71752187c76048db9d462d045d38501036228841ac8b511af22dec642898312b2236c5a54b7b990a260c7518b411d862eb45d3850103622d84510835916a226e44db8b7b13e23c945a585b91d6628646428a2106b22d447518b411d862eb45d3850103623c945a585b916c22dec4f8898319ca2e5c75388c91176063c5808e0b169231545b88e0f15d6245c4f94a19990a28841ac8b511d462d047618bad174e14040d88f25169616e45b08b7b13e2260c6728bc7137626dc6bc8ef7143223245d489f3117628345808d33185e3a2c2bf8a289d673acc4f984a912272324628caf318a13c966428ea316823b0c5d68ba70a0206c46728a2106b22d447928c851d462d047618bad16c22dec4f88bc712263024514833915962e5c753830911b63c5c4f98e111e3d244e7518b411d862e9c28081b11bf2244a792cd791dee28645d489f30c3e3b0246dcc8513063a8c5a08ec3174e14040d88ce5172e3a9c34388db11b228841ac8ecf1e4a2ea40d4879d09fa315a6fccea316822e5c753830915963b0c19c8bfd175a2e9c28081b119ca30645b08bc714420d6405582951afa2b9c5e98f311d4228a40f98b7096f728841ac8b511d462d047618ba70a0206c46428b7b1696260c4dc89bb1bf23c9476780891996180c45d8afb1602333c6688c5513d230d26fccea31682282476188f11bbe37e468c8e491d462d047618bad190a2dec7558ead13e628841ac8ba70a0206c46728ba916a22d2c0d48c1916c22f1c5cb8ea70d0e0f1c46d88d911ae18643818f1718b139265dd8a2898b32dc46be8b4703c22f4c62c881115cd3ab651083591d462d047618ba70a0206c46728ba916a22d2c0d48acb18322e5c75386870182236c46c8ead145218643818b711afa1fe40f08c57127631b2756ca2106b23a8c5a08ec3175a2e9c28081b119ca2ea45a88b4b16c22f1c5cb8ea70e8e3c0c7564b7b952616e43b88b7a9d572a4c7518b411d862eb45d3850103623394510835916a235e477b8a19175227cc30f8ec1169616e43b88b7a9d833a8c5a08b971d4e1a1c46d88d90d8213f462b4df9959632147518b411d862eb45d385010362))) (q (ReplayFast.packedGroup 6 0x378c467495796c2398a74bc9dd173a2e5a4aac95512ae3a5a6f5c9f11bd630725e7c8eb138a2cd45998ae916c13bf64798efc971f2a445c74ad795ae2f3a70ec9551c3927fe4c3837913fd3d065688f40981b249456b8c0c9e1324847844cdf9782337a5e6c8f71799326e4c68c9a930326046c74ac193022b0255ac9f30a152d865b0850a9c0f11747034b3f859a2cfa468caa111a12e0e35c8b82984724946114e31924a38c25fdc92317f52e4e55a8b929c2316d47084b4f91be2d3a712ca8f1c49392e4908e4a9c2b38545cf4ac7958e39fc4674d8d93de3632753c9ef179931866308ce0922716645a54a7b95a6321a501ce231406142a614c94b18512fb64c18bec91d723ac4e3c9c714f6244c7538a1315ba3b3c663849d05b22fc454b8d1b14ea18346628dbe998f284c56e86f91d4e244c53d89c7152e346c53a8cc717e6399445d852519893b3e7678ea713e62eb45b28b411ad22b82662c259198a344256ecadd1d4e3b3c59d8b9b0c6227cc5d68ee7190a236c5844add95ba022450986f9137226ec5b58e4d16f2180c5f88afb1b99284e7538b6516823b3c4f98bad14263baa753cea715b93ba62548ec09b3f297c0ad8c1a9d4f3a9c5488b8e9d4f3a9c6cf8b411dd23c1c7234d9f9d4e367c5144f079e0e28244dbc25d027226f66308d189cff34644778c619322377a753cb971d4e03046308e7f190a26f44db8b6909da18b45fb8b2515ea3cd456984a9034225e45098b41180206a44fd8c611cfe32145b484ed17ee2c9479a84a915a606844bc8a13168230040d4862d15ea0d845cb8ea7018228244de89b716c227c427e8c8318d62b2c1c083eb08ee346462a8d61168a377c3af8ed31a8527ee5d689fb09fa320c56583eb18aa034c5a24979972e3a9c0608a0912f23cac6428a2106b22d447238eeb17ba2d045d681b113ea2d845a58d1913e23b741c08e611bf92da65b48b4118c239fc5568b971d4e0f1c4358f391c8e2ca457b8f3516923b1c5d3850103622d845e389211e722ca472e8a1d1c963214510835916a2133c3ca8b491ab22d4c5b585b9169606a468b8ba70a0206c46728b611226248479c8af7165232145108359045a2f4c7668a1d1c9600744f88a931672270c30c849d16e2332c4718b469a2f345c5738905178e2b9c4908a1d1c96056c4f88a93153e1c0c61f8c96920b056c4f88a9315fd3b1e5b585b91d8e2a4c4e1849d1a36332a763cbad1d8e2e5c482833913f52da66308e7f155a2e5c753868701823214510835916a22824577897913ea284c68c8eeb175a2d847958bc717ba06c46728b690b722bcc5da4b6996963b746b08dfd16d220fc3da857d1e722bdc6a68ccb1366311c26781bd18f208b402784111da62c7c76688fd0736365263ccc85035228841ac8d1715ce046463c8acf19aa32b43af8acb1e322dc272eca8b1cb93ce614b8c4719b2274c1168cf0955b28841ac8b51141225e456984a9034224145a58c0103622d045098bdd1e5539fe5108359141225e45d48e7f19ca2d0479581b114262f7273fca2106b22ea473f4905972e3a9c0608c8514122bbc4bc8991120a3b746b08aad190a06a479c8ad118aa3a8c7238c191a363c42751cc851d4627ec1c08c3d1d5124167838a0912f234644fa8ddf1682241451c8ee49ac332140d48ea31e0e23bc4828903121235840e74ea7941225e47538f3f1e413aa673081ce947332140d48bad17660304343879d09fa31e451c8c82990b244c510835916a228244bc8d79036214047958ba7168226446428ea914262f72754c9131d522eb476789f315222e3a600ca2106b22d445a58c0098ab28841ac8b711cfd244e4c8891294533ba45148c549227244c4c28e3915221be44768be30c06003c69c8a23040a29d45128dd116d938e671c8f0714123cec5098b411e2e3ba45dd825d1bbe346279dce391c8e3bac5a08d9f1e7538e676789f3175a38e47754bc587662f1271ccb6516823b3c4f989c7142638e44e08b4c9dd3271c7744c1994420d645a88bad174e14040d88b4b16c227c419c8a5f19ca30645cb8ea7061235f400c89e11dfe2f4a4f0cb971d4e0c24510835916a22eb45b08ba7178e27c42808ae70362056c6728b4b18320ce44f04eff803a3bfa774cb4d14523ba25b2cecf13e62cec5d68b64922726446424c559682284c7754af395e63932645c26f19153b3e7678bad172e2b5c62a8ea9124a253448989cb0a4235a45a08ea70e8e31d46fa8eea93973b3c5708913175a3154754894d124a26446428d1b139616e4763865d17ea1d1c597861f177e3c747804bf59d9e2eb44c88c8515c2272c37c8b971d4e2d045098eea9ad338e477549cb92263b3c5d68c551d5225344928991190a346c5cb8ad71396271c4648b6b0c0622ec0078b791ad234e457d8a23177e3bac5fa89131322321468d8ecf175a2e5c791895914262b2c1a6841b16823b0c7384bf59d8e197459787471d4e2d045098bf517da37bc6024ec393f63a9c52f8a6b01c20c2465c49139322321468d8ecf175a26e44db8ad310e23b1c2dc891298ab26446428d1b1d9e2eb44dc89b7138e31545a68ec31322321468d89b9137614842bf8e2b1e013b0e7618ad310e23b1c2dc8c5111913b0e7678bad138e31545a68b971d863b3c4e38c55169a1d1c6d44ec39d4e2d0471c8eea9b53) (q (ReplayFast.packedGroup 6 0x23e4569888518d123e62128b9b172e355459d8b731c9623e46fd8b6506b22d445ab8501174e2d044fa8b61180e30ec76a8a6311d62eb45cd8dfb19fe2b743054c0797362d941ac8b5116ae14045d38b411bf63b3a67fc29b17363254550895691f32e6c5b2835916a22d5c2808ba7168210944908dfb18fe1ddc7674a6396ca0d645a88b570a022e6c6fd8a95151e298a6aacb9b16ca0d645a88b570a022e9c5a084251bf6355461d8ece9aab2e6c5b08d5511f223ac5b2835916a22d5c2808ba7084a24846fd8cff0eee31fc5d78e7e99ff2e6c5b2835916a22d5c2808ba7168237ec66348f996ca0d645a88b570a022e9c5a088fb119e10944908b971c6637746e48e8d1daa36746cd88f9149603ac67f4d55884a2e6c5b2835916a22d5c2808ba716822d845cb8dfb1aaa23ec6038b9b16ca0d645a88b570a022e9c2658425124237ec568803f0eee31fc5498e7f1916255a6aac8eb1d1a3b546634c7f972e11545ed8dc31e79322e14d8e06975f2a5414d8b9b1c0e255a570cb971c6619744388b7315c134c666d8b2509da32a24f6c2e1188d38064928e00947b25745cd8b61126a2cd455289d7147a2e6c5b0856911d60fac5b2835917a233945b8875f1bf6393c6db4a3d86722b6c62f4a69929e29a256dcadb172e367c6e18bb898bf2d941ac8b51162a317a553caa70ebe3702534ca6902ea28f256bcb9b1d2e38cc4a68ad715262a7c6fd8b6506b22d445ab8501174e2d044fa8ce11bba27b474b8e33129a2b5c6988a9f17363a5c6fd8a93175e32546458ce51e1927b65b189ed192a325c56586ab18fe3c347328ce51696337c5ae865d086630346aa8c8298ff2a7c5b189ed192a2b2c74b8e33129a2d941ac8b5117a22d2c32e8477181a01dc6b68c7e93db11ec5cd8b6506b22d446fd89ed162a2cda5d7cb6506b22d445cd8dfb08f627b458a8b36991738cc4a68b6506b22e6c5b08acb0836135c2e288eb16e22d7422c8521184610640678d75191534c65cd8d3095af03ac56b4b15938e2c52624c9c7189136d64e38db49337271c4cd4e55938e3952727c9c71c9d356e4e38d5a91a7271c46948eb975e23aa70fce1f11d52d5e4e38b569a2b271c68a49cf938e273a673c9c719cd2cd659a88ea94e3271c5384b55938e2d52687c9c71a1d344e4e38933125a373c4694e41938e39025c8c9c717213bbe4e38b2c96ff2dfc4754c5f966e317a560ceef1581326e64d8d129a63179c4ab4c4f97361c7c4ab4d77899e38f25dcc6e31ae2047c6e48a5f17fa32e45338295177135566aa804694c7298c5054b3d93b6155c59e4edf8d4e0c6c76f8cd696c72e6c44e8956931b26244c68d129abb357430a4e33938e2d941ac8b51173637ec7198b631d4d38ce4e38b9b1bf638cc30689951326343a719c9c717a22d941ac8b511c662d2c6bc8b9b1bf62d5c2808ba7168227d46708d771cba26544c98ea7189e23346878ce7198e317c08f86e311762cdc6988d6b16562c8473c8c07158621d45188d18989f271c5cd8b97189e2cec5b98dfb1d4e2bbc5e58b3716ca0d645a88b570a0226544c98d0f0c1a392c72e8b20958735dc5cd8d91150a314c4ab4d69938e35a262fcb9b1bf62f2c5778ea6980f271c5cd8b6506b22d445ab8501174e2d046fd83df198d2cae2dc8985189a12745914d4f938e2e6c6fd8993132a353a6bbcb9b0042255a76ac25d1d352f464e38b9b1bf625cc58b8c4911b938ce4e388eb12422e6c6fd8b6506b22d445ab8501174e2d044fa8ce116c22e5c22a8995132626447538e4f119a356c6878cc71c662bbc17484ed001e1e5430687771af22f2c5e88b3b13aa3b546278ad313de2f6c6e18d99023e0a9c3718d571aee35c40438b2b138e11545cd8dfb132a264c687860d172e3a9c5778bcb16ca0d645a88b570a022f4459d8ed512422e9c5a08cc70eee313c4f78dc31b320a9c6038e331af233946ad879518be09e47778ba8965739e45958b6506b22d446bc8987157e2b0c7138ee2958723ac5cd8b3b13222d845d783650d362f9c56189be96572cac6e4825d0ad231cc6498cb912ca2c42595cbaf0d362f9c51689be97a3271c5cd8dfb16ca0d645a88b570a022e9c5a08cc7132a23344c989f519c22e5c5b98bd1138e21c45cd8b9716e62d941ac8b511bf638cc6bc898719ca26544c98d5b001e2cac1538d7515c21b047138ba89657271c5b2835916a22e6c6fd8e331af2261c5ab8501174e2d0466389951326343c3068d5b001e27d461d8b2b17592f4673c83df17a20b4c62f4ae1910a2c7262fc9c7173637ec5b2835916a22d5c2808ba71682331c08083df18bd313e4e38b6506b22d445cd8dfb1c6635e44c389951326356c54b89d50f2a2e6c62785df12ae29f46744d69932a264c6a74b659736372460e4ac793ea2b1a5d6cd191d4d39964778cc691ff27744ab8bc711fe27c2599cae9126a2cca5f9c9c716ad33164ba8e7915d9346e59d8ab515d2388a786c9c717223cac786495792ae23aa4aec95d17862e5a663cde31d4d3b3e6f18ea69cc723ac4e48ab51cc52b764e38e4e94273a9c4e38aef17962cdc59080f317de393c3054e7f968227d468c8ea693df23ac5cd8b6108ba24d459a4a6394c62f2a4afca4b12be3662467cb9b1bf623bc4674ddd938e2e6c6e48c1d06b22d446fd8ddd13dd234614d88d0919f) (ReplayFast.packedGroup 6 0x29645308edf141608b45e58cd7166e06f4590808d163d2cce5c28b5106b22b2c5cb8a111c46280c72c8b3305c2275a6aaca5f003a24f24ebc9d7154a38ec68584cf188d38ee4eb8d831c752cce5b2830912aa256c68d8b97142230745c089f11c222b9a508ca111466396a54ecabb00c62e141f58c4a9b072a941ed8dc09b73275c0d78db91b060f6c54e4de788a2116458e4955972e255460e8a031bce2f1a4abcb3312ad35d62f38b3312ad337662f886b19b9316e1168cd89d1b1ae423a89fc9c67321c4a28c8098bf38cc62f4a9d8ebe2a72697cd870f2938ce5cd8b971c6624846978e8d18b60a9c6ba8d55119e37746e488fb1aae021c3718d6b15c62f6c4f78b9b172e34bc7468d551a3e34745b08e331bba372412e8d2d1a5e09743bb808715c62f6c4f78b971d1a2574721856113a62b2c26e8d0915b22fbc3058b25188d34b66968d05149629345298a6d166a27446448257121a2dbc6398bdb1a5e2e6c5b2835916a22d5c2808ba7168237ec71983950816323c77e8f0d12262b1a639cc731596373c55d8a931821373e5bb8dce99132b8c5cb8d2f1d1a32245658efc91f723ec6954d759aea2cec4428de098b72e5c6978e8d1aaa233c6ee8dc91daa23ec6954efd97b62a4c7034ae397b627bc5cb8d2f1d1a35544678e331bba372422a8acd0b2a1bf44278ae31a5a34ac4e98e8501d6158476a825d1dfa133c23d811f15962fbc56c8c5b15aa335a5edcb971a5e3a346aa88cf1c6637746e4845517b631fc6ab88fb1a561ddc74b85951a5a158475b4e979a5e2e5c746845517b6233c63f87771aae355474b85611d6f137414a8d089d2f2e5c7198dc91d2e3adc6964d2f91f62e6c5b088eb1aaa233c5b2835916a22d5c2808ba7172e37ec7198ddd1b9234ac6978dc316e62cec5d78d211a522df473f8c3b1d5e0a9a694cb9b172e370c5b98b3b13de11546948b9b172e370c5b98b3b13de256c5e18f33045a3362694cae3153e2a4c64a860b164a34a2697c8cf17362d844758d2f16ca37744678d551b9234ac6b88b9b15c22cec5d78b7d15262e6c57088f9167534865cd8b971b862dcc59d8baf0eee35546908d23119e37ec5b2835916a22d5c2808ba7168227d46708b611c6637746e48f0d19be2a4c5638ce5051e30ec3b18171023e318c4b58b9d1a5a35bc6aa8d2316ca2f145be4d6f9ade381c5518b3516e222e45198e1c96fb0d645a88acb083618643818b4b16fa2dc45ae8db514661cec52e8c3b0ec6323247ccb9b1c0e255a6b8cd7111f238cc1538eaf1a9d23e66ee88cf1aaa37246958b9b15c22cec5b2835916a22d5c2808ba71bf630ec5d78e7e9a9f353c47c4d7197362b8459d89ef1bba233c6aa8dc91a5637ec5b2835916a22d5c2808ba7168227d46708f0d19be2a4c6b88a93173637ec7868ce515c22cec4f78d55172e38cc22a841b12a2106c54989ef15fd25465e18ae312a2298c64a860b164a2d8a6b8cb4b1ae22bfc565829b158e30ec72f8dc69ae32a4c5cd8dfb1e1a33945708b3b1aaa348c5cb8e3308aa2f0c571895114c635bc5e2cb9b1bf63c346728b6506b22d445ab8501174e2d047198acb053618645638b7114662f126b7c9ef192a182c592822d19b1233e5b2835916a22d5c2808ba71682233a697c455172e2f6c6aa8e331b9231fc08f82a70dc6355c6978d6b1ade35c470689511a5a03ac26e82951a122b3c22a8b9b172e38cc4a88ae316c235546e48d2d09ba03ac48a88eb15c22cec4908dfb16ca0d645a88b570a022e9c5a089f519c237745bf8d551b9234b414a84dd01d628f452f892106e624344878909033a24fc56d8c9d184a29ac6668cc096ff34ac5bf845517362e5c719895115c62d844a78b35154a246c51a8b6506b224041ed875f145e38d45e84b7f9e1a337c672833116fe06746948aab107e133c0de8ba91a1a2bec2a189f89c1b31fc6ab845517362e5c5ed8b6111d62b8459d8d551c6638345cd8b6111d62b8459d8dfb16ca0d645a8895d147a274c7868b4b189e311c6b482969c1b3a5c5ce8e0d1c2e2b34681833914d22ee459a8acb13a208b46984d03959a2f445b2835916a233945a58b71069a340a4fcc98113f12b764c188c89a07313c5b18b2509da32a25b1c22d19b134a64e989ed1a5124064e98dc1099e27b4694cb9b12ad31fe22a8b9717b6297c6aa89211c6637746e48c7f1b3e36743bb8d2d1a56254453389011a512b866aa892116ca0d645a88b570a022e9c5a08b971c6637746e48455129a2b842838d751aae2d8c5ed8c7f1b3e1ddc6968a671a0614ec4678d2a96c72f446728b63152638cc4a68d5517362d941ac8b5116ae14045d38b41172e37ec22a8add169621c456b8b6506b22d446aa8e33129a2b842838d5712422e6c5ab8501174e2d046fd895f17362e5c4ad8bc317a233946fd8b6506b22d445ab850116c6392c71983b316e21864509495f9a52257c3bb8ece95af2b8c56b8a5d19fe2b1a47ccb9b1bf62d941ac8b5116ae14045d38b4113ea2eb26a7cb63152633fe67f8d4f000d2b865cd8b9715c22d941ac8b5116c2115447c8ad30b6a2f6c49a8b351542301c5a58bd095bb301c531cb6506b22e5c719845514a62a8c54f8b7115c60ecc6944c079526106c64a8d4f000d23e6719894d124222146344d5592422e6c5cb8e331032355459d894d16e6)))) (q (q (ReplayFast.packedGroup 6 0x3cf66fd89f11d4a2e6c43589211e7a2ae45458e151c3e30144ea8dfb13ba2bac7368b0f1722339475289f1173628541ac89ad135239cc5ec8ea1159a2dc45928e4519aa32a466d8411038232fa592cc05135a26a42768427164a351c66d89e5186538566fd8e6d161e2e4475289f1142e14045cd886b142a0d645a88dd7135238546bc8b1514be392c77c8ed512422c8463089bd1b3a2a3421e8cc5130a281a70ace6d142a0d645a88b151bf62e6c4f88f3115d637ec4f88a5f1d4a2e6c4358bc713ba306c5734e6d9cda2cdc7528dfb13e22e6c435892114be241c56f4e6d942a0d645a88eef1cda35e470a8e1f1ce730144ea89a713562a5c4c3869b1ce62cc46a88d3d052e2b0270aceef142a0d645a88e6d1af22cdc6718ce11c2a33144918c0513aa3bbc6728b371bf62e6c3188a1506b22d446eb8aef134e26ac58b8a97130e1a7c6a882971d2a20bc3878ba9169612a471e4e6d966e338c6708e15198a37ec5cd86311bae2bbc46f8e6d19f62cdc6718ce11c2a33144918dfb173618c46eb8aef162e04046328dfb180a2f1c7778a1717ba2ddc6a28ae712a62bac4e98ad31b8131966328e1e99f72cdc6718ce11c2a33144918a1717ba3bbc6028dfb142a0d645a88dd715de2c5c0808cfb128e2d2c57584a913a63702736ce1f0fae39b458b4dc184b237046234d459bf627c45cd89dd15d63cc46a28e1e9c2b285c5ee8eef166e37ec4f88a1506b22d445e38b9b1c2a2cdc6eb8aef162e3bbc50a835916a22cdc6fd8bc713ba2b9c60289d31532285c5ee8ce31d4a27c45cd83091bae269c4d489ab130633a45818bf11a323c9c6fd89f114c23a945cd830903b228541ac8b510b722d2c19c8381197229345f44f279b262c8c5458ad30952287c7938b4a9c2b2bac4a98ae71c2a260c54b8c05134e26ac4ea8d51052e2f9a70acd791e62387c6a2894697b3299c5ec4ea59d4a385450a835916a22c52752cb3719c633846fd8bc71d4a2774573896912ce38546028a1506b22d445cd8dd715de26a47778a811af2352c5698b1709522d2c66c8afd1dba2fb468c8923121633125f6cce11bf62e6c3188dd713523b7451f8d1917da33126a5cdfb13e22f1c75289dd15ce1f8470f8c0513a609646e08c4699b31bcc19889389b8326a414b84cf1652370454289c2950327fc752cdfb13e22bac44d8e1f178e254c5738e15180a285c4d389a913563a945698eef17ba35144ea8c47052e2ca44e18a81130e35426a2cdfb145633945698c0513e22e6c3188a1506b22d444d48d79045a351427683391696336414b81bd1652352c59185b9198a2d3c5d4878f15ca0fa44be4d45964a3362752cdfb15d63a944f8889b1c3e385450a835916a2285c7778b1517ba2cdc4a3cce3180a37ec5e3895315ce08b44f88a671bae2bbc58b8947164a13b46fd8bc712a62b9c14b8af7037a28ac6728b77180a08b450a83591a8a27ac1f48ae517522e7c6628983199535166a58af71a8a375c5778b1719c63394602822d1bf627c45cd80c1142a0d645a889a91356143c4be890b01122b7468c8ba90b722d2c1c08edd1cc22bf24a3ca2b180a28541ac8b51128e3314491810119f62d2c2548b6299f7237c6fd8b9b0c62080462e4947980a37ec4f88b9b061228541ac8b511bae26a44858cd91a3212a45308b4b07023b746438afd128a251c147817119f52e7e6fd8b9b0c622d3a4bec991138e25f2752cdfb178e254c5738e15180a28541ac8b51134e26ac7778d791d4a27542678a97130e344252dc9911352242c4be89c78f1e271c39b89dd14b637ec4f88a67173e2ecc1e38a1506b22d445768a1712ea25c44e48cad19aa2b2c56680331bb61cdc4d689cd12e226a469d8d3d15f6350458f869b1b1e334c41b8da5157a1b745458e2c9bb706f46ed82f118f5376e6ed89f317ce336451689a1123e2b646808cf5003a35946218bdd165a363c5158ce51d4a334c73c8b711042237c5a58201168d26860de8b9f17660c244d689a71356272454b89a113462cc46768db314a229ec66c4c059bf627c44e48e63180a23fc48e4c059bf627c47318b9b0e8e30145d08dfb13e2398c2da8b9b10d62f1c50b89dd15ce367c5ee8b95143e3c144c38a86980b30a45754f05951627344d489c90c1a194c7828c051cb92e867318dfb13e22e6c4358a1506b22d445e38ba115d627745738d9f17d625346bc8eee97d737ec5cd87471c612e866fd8b9b0e8e30a246ecad3159632e2624cdfb178e27745738b9b0e8e247c4e98e630a42308a58bc9911b0125ce4b98b1718922372736c69f1cd9241e6ce89071b313a9e60588cc97972f2c5778ea697bf237c1008bde98cb237c34f8c649cb3317c4358c3a9703388c5c08e5917422b9a521ca8f01e6325a5cac295061216ac0168a59172a290c64e4b65910a24945b2874717d525fe4bf897b1a2132ce3058b2512ae274422e8c469bd737ac5cb4beb96aa2fac469498f931e26246594b3396a20d6456582c70e060fb40f98443170a255c599895b12aa2d941848b97142230744f88a6b1aaa28ec68d89d1142a28341708a0b12c6233c7238b41142a298456348cf919e28cc5d88abb1e560b844e88a6b06120ce46438ad9045a335c26781bd1b0a2c7c5428ede9e572d545ee8f2b1d4d233e7238b41142a2b1a505ca6b16ca0c2450a893d14a2) (q (ReplayFast.packedGroup 6 0x26ae55b82d30d8233145d489851c4d358e7128b891cda358c4ff8d8b1cc5358e4908e9915a638945c48e6d1bf62e6c3a3886b178e358c52e8d991836055c5738d8b13ba398c575894b18d1358e6fd8b9b10d6392c4908e9915a638946b18b891cda1d1c5e38a1506b2285c2808dd7135226ac5498d8b0ee2364c7318f411bf62e6c3a38631142a0d645a88e41140a0b4c5a54f41956e3d044c28bf1134e34645758ce312a6252c59b8ae718d22c3c59085d115aa187c5c8850f1dea33927a0ce251abe28541ac8b51198a29cc5158b91169639b42288e1f05363d0255bcdfb17361d1c55b4c3b9bf62e6c4358c3b15bd38666c58e62952b39b46eb8d1905363d0274cce25171239b44d488e4972f25346fd8b9b0e8e22146344ba5974a2e5a4d3ce25134e26ac74c4ab7910a2c726f9cdfb178e116418f8df29c4b389459b8ce319c239b455b8a951c32387c383852d1bf62e6c3188a1506b22d446eb8aef135a287c58b8e6d156e2a54383852d0df2382258bccc51246382458b88750d3e307a50fce191c3e37ec5cd886b17223bbc7848a1e935b39b455b8a95042626b44d38ea519de2a5c53a8a9f19d5389655b8e191c3e084c50b85011bf62e6c4358a1506b22d444d48b0f162a2e447848e2f1c4a2c8476a843d18c233145f8860d130635e47528985150e33ba4c1c9a9156e2fc43068e191c3e084c4d389ab1d4a33bc54b89831892344255bce191c3e084c50a835916a2375c55b8b15136e389255bcdd7166e338c68c8ab7142e26447778bdd19ca28cc52b8a1f1bae338c68c8e191c3e084c7368dfb1736076450a835915de26b44d48b171a4e38845b880df1b6e3052519c991166e386470f82131cda37ec5cd81d9142a0d646eb8aef142e26b44d48b171a4e035c72c8eef17ba33945b880df1466323c55784750e762d7450f4db7955e1cec5ae4ab79c32387c6fd8b9b10d638bc77c4b5d96ba09ec55b4991952639b270cc9911c31276e54f89db07b636da70ccdfb1cda2e6c4358e19151e2c4c61985d119de39cc7318925157236d47368e19151e37ec5898c3315722f1c2e88ae719de39cc7318353124a26a410989ad185a2adc13d8ad9173621ac50a8dd716ba33744ff8d991a0e29744de4cdd942a386473689a9042626b45478dfb162630b455b827b16ba0d646938b71186617446778a9f04b236dc4ed8ad919ba2e6c2a78b511bae2bbc50b8b151dde2f7459b8e1b1b02240c4848d191af21c545648ca908362d2c76e843315f932a62768ca89b6b33947778db513fe29746cc4b139cda2a3c54b89ad134e29d45898ceb153e33ba70cccdd142a0d645a88dd715de285c70c8a931cd9386670c8dfb0e0e39b45cd886b142e14044908ddf07be37dc6ef83df1bf62e6c4358c3b124239b450b85011ce633bc5ea8c0f1bbe0f7c6fd8b9b10d630ec7368bd5198a06844e44c0f998a392c48389831642303c5a14df79cc627fc725890716422d0c59b829b19c637dc67086f91989386658a8eef17ba2cdc6728a2b1b02349c5b88e191bf6287c5158b9b0b56076450a835916a2125c5c18a57198a32ac2dc8be90d522d2a655c98313522f8a70cce1919561c1c736829b0df237da655ccc51bae2bbc59b8d81152e39b427687070a5a26b44d384971c320a6c53a8cab19d6369c54f8cef036e32b2693ca971cda26b44d38d269ce72a7c12c8e7297ab39b430587070a5a2f5414d8a751956369c3be81a117dd377e6fd8e6d0c161c1c2968b9b10d6375c5778a170a0236046ef8c61166e2c8472589ff1cc606844e48cc50a0a346414d8a7519562fbc5c98da70efa33ba4ffcdfb178e067c38c8df29393260c54b8dfb134e26a44d589c30c1a2ca468889c913fe2754575819f1cc5272614b89c913a6316c67749c99bf62f1c4e48e631b621c646f44cdd9cda2a4c54b8e6d09da1c1c29689ad134e337414d8a7519d632ac54f8cef1626369c0db8cac99bb37ec5cd85ab03b2375c5778a1719ba2cdc6718d811a3239645ee8ccd1bae2bbc66e8b371b02338c68c8e591dde33946fd8a97042639b45cd81d9142a0d644d689a7135230cc2e88cef153e33ac53c8b71185a2adc13d8b5d0e2a1cec60a4ccd943e295c23a8b8319992c4e1098ea4985b39b461985d119de2a7c305852d0072262c3818c2c9867084c2968e6d135a26a46194cdd842614b47368a1506b22d4450b8501135a26a458a8cdd12422c846198dfb1cda2e6c4358bc71572366c2e88ae719de1c6454f82591ce6398a619cc33162609ec4c54e7393a636da712ce6d1bf62e6c4358bc7142e140466e89211c5e2c846cd8ab901d638945734ea59cda17447124e6d9cda28541ac8b51162a37ec4f88b9b10d62f1c7528d9f15cd3a966fd8e6d1d4a285c2808b9b10d639cc6fd89dd15d627c452f8c051c2a387c7368b0f172233947528b9b142a0d645a889a913563cf46bc822d0ba22f647508acd16e22a2c5c68a8b1bf627c44ee8aeb14ce385470f8ea517360c244d48411167e0c1c1b089c311ba32ba5c6ca79171a26cc6df8daf00aa11043168ac514b6143a5c6cf3d1bf627745758e6d161e2e4450a835916a235e45cd886b13e23a944908e151c3e297c4838a8b18c233947508b7117b22b342e88631132229e45c68983198a2d3c5d48b25138d2e3654b89a713562e32739ce4b1641) (ReplayFast.packedGroup 6 0x2c7c0968153190129ae53583eb12792cee59b8de71a362c547238b51168227d459d8e231bca2e1451d8b37162a346c6f38b511c8e2d044fa8b3b1bca2e144ab89d915422a4c44e8b3315762c7c438812d02a6320251dcdeb14760fac7088ae6963f2d6c3818c99192a270c23d817b06361db46c189550efa2c7a599c89d15262a845a88c111b0a2ccc306847b16b6270c64b812d15662b6449c4de592ae12540318de512ae2aa4711888510e236346148ae71702380414a8e110a520c8c48d8cd9184a0e0400c8cf914e234645ad878514ee32c26f2cdeb152622745db4b3b9c8e2d046134de796b2379c59d8de517992c364908871110a2c3260dc71918352c360cf894b18d1299e4ab8b5914ce2fdc7238ba71e12140450e88d31cba2c347174a679682255c5ac8a6716a22fdc4e88c9d159a2cdc549895715422fdc4e88e5d13862acc3b68cd7099e1e546638e8516a63b544aa8c97141a1df456c8b2116b61ae40c589fc959b18345948b031d0a33ce14b8cf2993b2d64533889d1526327459b8acd15422afc5ac8b0f0c1a2e243058c4b11a62f7459d89d1192a342c0308d84993b270c6f1876d1bce274466b8e6d052d312e59482970c1a2a845ac89d91c5e36146f38abb00c624c45c2849f1895299e59b889d16ae2c546bc85011e122c8472e8b29052e38bc59dcd1b167621c4442845116392f2e5ab8501174e2d044fa4cbd81e632f2629cbc118a6273a593cbf713aa2c9a59bcb371795398e22c8e62978f16d45e38b1d14ce250464e4c038a4224944428c03129a148461149878d36261a601cc0315cd320e4a68e0115cd33ce6798cd6956b248c51f4de79c46346c6f38b5891d72cec47589ff15692eae388847b192a325c3558baa92e7274414b8c46963727d467088cb1d4e2c6c6634ea7932a264c7534937926e255a6f3c87108a22c1c4a58ae709ba379a583c925184631d4731c31f15cd36367118871185222145738b811c023844294829512360c8c66c8c2519f23632606c94d124a303463a8ae71cc62c1a76dc501174e2d025fbc45d12ad32665c4860b192a2a844ab4e2f88ba27546234ed591e630747178ed49cd7234c23b8d129ddf1c7c4ab4d6985c2255a5e0c02112ad29c60288bc114e1285672c8ece97bf37ac712801d15d527fe0cf871915cd2a765ee8a0d162a234c5aa8b2100c60eb45b08b849c67391c7258a1c963f06dc58f4c5f9c66317a5cdcb9b1539241e4ff890699b3336462f4e199c322f7a6f3ca151bcd2e565ca8c5e9c0328547004b81942a2e02725c9ff1c9539b67368d689ccb39b47324cc79cda331a767ce6d1d9d367e4ff8d9e9dab27fc76a4ac79cda2b1a750cea118bd28ee51d8c5e9bc328546f04ef993fe3be2708ceef1c21295e62f847514ae07642d58e6b1482326273bce6d1ced30a650a8c289e1327fc7844ded93fe37b25ffce1917fd28fe70c8a3e9ca32fdc7284e679cce317a76ecedd18bd308e50a8c22933739b44cd4e559cda395274dc9ff1d353cc67988c5e9c9f39b47274d7b9af63b6a6adce6d1ab533e667c8c5e9da33b4462f4c1b93fe306a613ce6d184d35e66bc8972986330c44b94d159cda34524e7ce6d139d339e7368ce694e339b45384b4b969625ca687ce6d1a1d27d673689f49c6328547184d139cc6344a5fdce1917f52c6670c8b18927b3bbc49e4c259dde3092601ca151805303650a8c0c9843398c61049fd97ee27f265dcd7b197536664ff8d9897fb3bbc5fe4c9d9dde3272625cb9b1895321e7778c869b17362c6414c819b16320263ecd8b18f931de50a8c7698eb285463a4c6b9b1631aa58eca15163931a650a8c68965f28545974c5d9c32317258dce191635378e6f18bcc974b27fc52f8921120e2d5c2808ba7168227c67368ece9b3739b44e88d1499e708b46794e8d97ee00b47464b619dde29ac1f58339190d2cee71786ad16752b9e5738b609b2f27fc6cb8d9b14be27c447582db094a2e924f8c9f116c131b66c5847718d9378e73688f31bc535567778a671aa92f1e50a8b8095cf2b9c5e34e03942a380a49ccc5f110a21c449c4ae795d62b9a6dece6d132a264c687494998be25242ff8dbc931339b44c489951a1d3bbe1848c5e942b1d1c62f4b9b847e317a6fdc68718bd398e1e38c5e9b17030462f49ff90d6317a5fbc5ab18bd35ee0ec8c5e9c3318c462f4bcb9cda2f2a746c3ad1d1936ae472876d19ad261e4c38daa92e739b44b94e3386720c2406087f914d60fac7194e2598be21ac5e389f11b3e2b9a575c9dd15d539b67368e25171238646bd8bf713fe362c7314bf79c322fdc7128b891cda37ec5cd8747142a0d645a88eef1d32362c3b88e631c0a2d2a70cce25171239b44928e189af738945c48e6d1af6362c7314d7b9af62fdc7128b89142a0d645a88dd7135221c45cb8ab71af20b4c5c88eef14562c3c6628b3717e2338c61d8d189af735ec5cb8ad31d3135ee5fb8e6d142a0d645a88d7b0ee23a625fbce2517122fdc7368a1506b22d4450b8e9915a6358c7778bdd19ca28ac6c587711cc62d2c4d58e6d1c4a2e2450a835916a237ec6b18d8b1cc624947778e990ee22d2c5498ce515a6357c5fb8b9b0e8e26a46c98df3156229cc4c289a71c4e2bac5d489611d7137ce50a835916a2358c58a8e6d1c4a2e246c58e631be6387c59b8ce31529))) (q (q (ReplayFast.packedGroup 6 0x270c4ab893718623bbc4e88c4693872cdc4ab8b0f126e270c5ef8bf71bd6367c52f8b591e622b9c71183ef12ae0b846f18b411c6627b472e4bdf97ba391c5aa8b411dde27b4490cec11901297e5fb8deb1b3e297c49089c312ae2f7c5d289d1126e2d547778c47052e2ca47748e5a974b14045d38b411bc52f7e60e8e2317be2b9c5d289071d422e144f88b4105c22a9a4e1c95713a20b844e18b29052e311a4e1c95705c227444e1876d19ae39b414b49c392ae0b844e8893713862a146c38b3712ae0b8472e8bf71bd639445a08a15141a2c847468ece9b0f361c4fe8b5716aa20245c28c471da239526c3c9d11b0e1e546234e559caa0a5a4fecb37161e14045ee8ba71cb22d046634e519c8e297c72e8a1d1c66229c17e832f1ca227f452086bf19752fde4ab8bf713a2311c736829693db2744594829713d924a64948957126e25346f08b591c6237ac5508a9318ea317c6f38b291932106c5a58db91551379e59b8e231bc22d6449b8e5d1bce2a4c20d8c951c9e182a6f3cb4b16aa2e142808de716422b9c38c8e4a93b32a844ec855708363042554cb851bce280a62fca93154224dc6f18b41174e14045aa841b192a393c3054c759526255c55089291bc22d6430c8c951c9e182a6f0c94d0a421ab46f0893b18e938c60708e309bcf067c750492992ae249468d89d113da39b414b4abf961e2cda575c8ef16ae1402477c8ef174e2d02477c8ef1d9d23c64788ba7168138967128d9912962baa49bc957126e2afc32e8d1b13a227b47368296957f2afc6f58339125227446b48de7174e14045ab89371c8e297c62f8b85155234bc19c856907de362c4a28bfc9a5f2d645538d2f02b600745738e23125e23cc47a88f71266344c7358c6119be2aec6fd8c4495772aec4fb8d851aed24a66f389371a3624a47234aa793a22a9c72e8e329a5f274455480631a5e384a553c60d16522c0c5538cf29253253449480e118e92afe6f38ba70a022d5c49b8abf152622747238b65113a2a4c49b897311ca2acc4e88aa1138a379c5d3850116ae2d4472e8a1d1dc2361455d876d19ae0a5c3ca8b53192e325456c86ab15962d6c63e8de71c8e121c19789fc98fb04b472a8c7d1da20e545338b8496cb346c438894d0cba2d944948b2f18ea250c3568b59176e2e143fc8c6a9dc3133c7708baa92e72ca44b94de79bce2b2c5bb8edd168227d46708e6511e2337c49b86f31b15379e6f38a93126e255c7018e071a352dde6f38a9316ee2d0449b8c2716ce2afc56988711a36255c4e28aa11a2a23943b68cd7099e1e546858b531af632525bbcb77126d35ee5658edd168227d46708e6511e2337c6f38619022a2d645638ecf01ae35ea76ec9371dba346c6108bcf129229347334c21966e24dc76e8d1b1842388c43888e108ee19746068de71526255c44e8b1d1cc62d646c18bb71406067c58a8ed117092c7659b8aa1126e3084711887111c211dc32e8c0d129a2c7463a82c9128624a45738c6d162a3a845658d88964f32646c84d89970a32546c4860a9dbb379c49b8edd15262c9c5fd8d6911962d044fa8ce1157e34546c88c810df23a9c55a8cc69a2b18345c4860b1a2a366c5508d851a162b340308c9497f727144ab4b2792ae379c6b489371dba2a4c47088cb168227d46708aa112e62c9c5948d9119021be414d8ea716b22fec6634de7926e379c23b8edd11c237ac19c8b411bc6388c6408a9116362d0449b8de71dba320446589f519c2331c5c78923147d2c6e68d8b1b0cba1be46068b81130a178c5f18bc7040a2962640c9f51759379e6f38d1b1682309c49b8deb16ce255c1708e65067227d46708c810402248c70c88df11b23172640cb8f158e311c1c0829719023952478c8f11d9d32063798d8b9b160f4464048d991b2337a5c7cb8f1d4d379e7018937926e379a6ccc92514be03846cc815718d1299e30c8b589bcf255c6f382e114ce39746de860c94cf2cdc5338b0f17ce2cdc5338deb1c762d642b48a590672255c6f382e113a22afc58789551c762d6453389dd154a3c247128a1d183a2d046f14aa5966e255c5528a671bd629646f382e113a22afc5878b15141a2a745908d87075a36ec5b08565170925564aa822d19ae133c6aa8a0d153a2c846c283ad14a6321a5f3c8d30a022f745d38b211682392c5ef8de3183935567848d55143a280c5a08de29c77255c6f382e11c76379c4aa8be71cda0a5a52ccb3714be29645068b2094cf255c6f382e113a229f455f8aa114ce2a4c65988d1192a18644eb8955045a290c66b8297099e2ca457b8d49131223946c88c9b093a29cc4d88cca9bcf2cdc4ab8abf161e346c6f38c1b1a362cec5868b3316ae14045d38b4114aa346c6f38b3b161a2ccc5ab8501174e2d045e789571b06378c5014a559bd6367c5738de31c45306e469850117ba2e9c5868b4118362e9c5a08d9f15ce378c7114c1b9bd62a8444e8de31c46280c5738db918362ca452a8e5d1641360e44e8a93154227644ee89db1b062eac5c48e5c9667346c4ab89d91bce21c45a88b3316a2346c59d8b0d1bce2214492887112ae297c6cf80e11b322b9c58e80951c461b04498892d13ee2e6c5358b8512722aa424a89d903e60d1465384ed0c5a074c6ae8af512f6263c6ad493996b604b40558938966737ac5508a93113a2ccc5db8abb170a) (ReplayFast.packedGroup 5 0x346c49b8bc116aa14045d38b41161e2f746f18c1d1c4632547124e23966e24dc5e08b550a022c3c5ee8d691a362e9c5a08de31c4627fc7258b21151630745ac89c31cba18341838b891652266c5e48d391c4a081464c89db05361c0c678898b0ba232f272ecb37126e2f045aa8501161e2f746b48d1b174e2d046f18e2313fe392c72e8b209ad3270c6b48e131cda0a5a5e0cbc113862a4c5918d1b1c2639b414b4a9397822d644e18a9313b2255a591cbc1164639746f58e47166e2f045918e5d1bd62ba47128e23141a2c8470085b512962e545734e018b6a38046148ae69c8f30746f18b411c8e03847194b958a522e52712cdeb0b6a3892591cdbd0c192d664e1893716b22c8c5428b5716aa3c247238b411bc6388c4fa89851b2216e43068b2916060a5c0078e0f189a346c0448925167a27dc2bf8e6293eb2cdc7848e47168227d46708a0d11de23c449b8a8516aa2c8c5ac8ea714ae248c7848e471682378c7118937150a2d545918b59138639743068b29052e383c68d85db1406398a52bcb2114ae24844918f091c8e2d046f18e23126e2a145aa8b2316b2183459482971c1e346c2ed8b3d1cc5295e4fa8ce10f82295c66f8bff198d295e4538a57198d2cf64e18a039296280c59e89569cc7398c583893b18ed3c265918b591e123b545a08a1d1cba36f43064ed596b23b546634e0f9c1e270a542cb3716b22c3c2808bdd174e3b545a08cc696472cdc5ac8b0f126e2f045aa850117ba2e9c76a8b41198d36464e189850b7236445918a850fb2314c0c788c8992b22744ab49c39386346c49b8c95129a30c44698501174e2d045e089fd166e24dc4e18d1b192a253461888d30a022f045878bdd12ae29f44a5891f15422a4c54c89c31a3632544a688d30a022e9c5a08de29533388c50189ff1532392c5908e5d0c1a25fc4c68d0e93fb37ac4fe8dbd0c1927f64e18d1b0b6a30a44908de313fa388c64188d2992b2cdc5878937192a270c68d89371dde14045068b551b3237ac6ba8928992b30c4469850117ba2e9c5a08c95166e36646f58ba715262f045a089c31a3627fc7258b211cba300c5ac8ef9140216645634a019b3237ac5e08a931cba2e243058e57140132566f18e22940328045508c949807106c64c4d999386346c2da8d989ddf2e9c5a088ef1dde2cdc4ab89c31a362c3c49b889d12522f745aa89f519c2270c68d89251bc6388c6018b59164e16e44e84eef9bd63bbc6f18e2293a33a9c0a788df1632331a777c9c31a3616d47008eef15cd2c9e5e08a9308362c9a777c9c31852346a4e1c937138630c44698eef0a022e9c5a089d1052e2ca44fe892093a3)) (q (ReplayFast.packedGroup 3 0x3b6a6decdbd0c1a393c383852d15222fc437c82051c1126564ca8abf16ae14044c988cd16a22fcc5d38bad168229746f64993932626546de84cf0c1a356c67388cd17e62d2c760815d0042273a5a5cb4b1af2265455f88cd17e6237c5758b189af335e44c38edb157e249c1ef87771d36365c47581a113aa36aa76dcb571db6331a575cb571db52fce4c98bf315d6140473b8ce0930f29d44c348eb91d62afe5ab8bdd157d37b66f68cc69633249c1008b19198d2d465a88bca97e72d445f94d7996a235e2575caeb18152d5e5a88b5696972d445a54c8196a22d5c2808c81174e2d02575caeb16a32d441ac8b371ad2) (ReplayFast.packedGroup 0 0x132a2afc6de8c811cb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010001040182012000004000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010001040182012000004000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  have b96 : plus l z d 96 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ _s 31 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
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
  exact peel_all [8,34,47,58,66,103,106,114,134,157,160,169,175,176,186,192,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b67,b78,b80,b84,b87,b88,b93,b96,b104,b117,b121,b128]) rfl
