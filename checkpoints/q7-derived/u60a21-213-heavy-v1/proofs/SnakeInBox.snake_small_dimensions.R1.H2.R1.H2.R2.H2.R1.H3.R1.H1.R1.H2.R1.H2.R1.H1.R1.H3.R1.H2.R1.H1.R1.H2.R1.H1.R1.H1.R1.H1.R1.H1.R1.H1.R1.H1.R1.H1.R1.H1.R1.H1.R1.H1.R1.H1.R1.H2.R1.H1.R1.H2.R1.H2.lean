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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 132506789159081)) (.fork (leaf 53008689) (leaf 648721082183211673325238550535))) (.fork (.fork (leaf 55450203) (leaf 4522487)) (.fork (leaf 434515632827) (leaf 58039191)))) (.fork (.fork (.fork (leaf 96211495673895) (leaf 48185458718)) (.fork (leaf 4211023) (leaf 67626072694811))) (.fork (.fork (leaf 120407060602907) (leaf 38521659407)) (.fork (leaf 1084509830362490931464203714614) (leaf 140204577906811))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4407803)) (.fork (leaf 120406926319643) (leaf 26))) (.fork (.fork (leaf 4571561) (leaf 4456929)) (.fork (leaf 464718308107) (leaf 66528305913909)))) (.fork (.fork (.fork (leaf 4489629) (leaf 53746059)) (.fork (leaf 56628003266567) (leaf 649))) (.fork (.fork (leaf 647) (leaf 54155709)) (leaf 96214716899343)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 31339772813337)) (.fork (leaf 4235779) (leaf 441898509007))) (.fork (.fork (leaf 62127843418129) (leaf 4424081)) (.fork (leaf 54494462076) (leaf 4506057)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 66526963769417)) (.fork (leaf 47830836371463) (leaf 625))) (.fork (.fork (leaf 123709622509781) (leaf 134702322327605)) (leaf 51944013910)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4506063)) (.fork (leaf 69826572574823) (leaf 136904835670185))) (.fork (.fork (leaf 136901614280873) (leaf 4456937)) (.fork (leaf 57088803) (leaf 458677773053)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 47834057990151)) (.fork (leaf 69826572574767) (leaf 69825364418639))) (.fork (.fork (leaf 137997233119323) (leaf 68725987057749)) (leaf 1049843277800734667185996464168)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(incC true 18 37 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 473980461859)) (.fork (leaf 45636067449) (leaf 53331750363153))) (.fork (.fork (leaf 62125695672337) (leaf 44025258081)) (.fork (leaf 124801482793059) (leaf 66524279119897)))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 18144022437911)) (.fork (leaf 55073325) (leaf 46574649350))) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 54893079)) (leaf 136904835801289)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 39033669476355)) (.fork (leaf 631) (leaf 52642485))) (.fork (.fork (leaf 134702591025205) (leaf 69825364353055)) (.fork (leaf 124808194449539) (leaf 56515293)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4588013)) (.fork (leaf 123710025162959) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 99509896388629) (leaf 53689057392)) (leaf 861672762837928402911926845468)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 89620063739907)) (.fork (leaf 439213826761) (leaf 466060649233))) (.fork (.fork (leaf 4407775) (leaf 136904298930389)) (.fork (leaf 827006209981051255601953816590) (leaf 130304812884013)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 124805778268291)) (.fork (leaf 4432411) (leaf 2163392811492445440261135065858036871672676356))) (.fork (.fork (leaf 100617059377319) (leaf 131404458745903)) (leaf 673482905652376172523805573128)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 43488321625)) (.fork (leaf 58399683) (leaf 53286355050))) (.fork (.fork (leaf 140202833862871) (leaf 55810695)) (.fork (leaf 1143928535060736335292688089166) (leaf 473711993635)))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4276553)) (.fork (leaf 58384647) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 117111747322053) (leaf 1158785629216065251710269030484)) (leaf 4571537)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 671)) (.fork (leaf 131403384741935) (leaf 4522393))) (.fork (.fork (leaf 435992208065) (leaf 4407751)) (.fork (leaf 68726792233005) (leaf 66528037642313)))) (.fork (.fork (.fork (leaf 55794309) (leaf 1247920940039705221737177612408)) (.fork (leaf 56908557) (leaf 4211019))) (.fork (.fork (leaf 54663675) (leaf 1134023806189564056888371396682)) (.fork (leaf 4530727) (leaf 58384767))))) (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 41877512257)) (.fork (leaf 4588027) (leaf 65427989127267))) (.fork (.fork (leaf 47832447049751) (leaf 886434585716887172541300916262)) (.fork (leaf 1247920940039705215139034103928) (leaf 99517815234611)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 99513654485043)) (.fork (leaf 66527500755017) (leaf 4407755))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4571565)) (leaf 101717107974313)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1138976170883411369896696709196)) (.fork (leaf 53823291506) (leaf 4473305))) (.fork (.fork (leaf 96214717030447) (leaf 4456873)) (.fork (leaf 4505993) (leaf 125909316690019)))) (.fork (.fork (.fork (leaf 154) (leaf 4342113)) (.fork (leaf 138003407855771) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 53328528793617)) (leaf 436126442177)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 70927023808625)) (.fork (leaf 1188499817268455153417153937504) (leaf 62127843434573))) (.fork (.fork (leaf 4440533) (leaf 62127843418185)) (.fork (leaf 123710025179351) (leaf 4587999)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4243789)) (.fork (leaf 56531679) (leaf 53332287234073))) (.fork (.fork (leaf 44) (leaf 54712833)) (leaf 95115071070253)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4473301)) (.fork (leaf 44535523123217) (leaf 55974555))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 39192829977)) (.fork (leaf 53331750395977) (leaf 69827109511223)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 69825498701855)) (.fork (leaf 58384761) (leaf 4440571))) (.fork (.fork (leaf 4571573) (leaf 4243797)) (leaf 4588001)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 56351433)) (.fork (leaf 1228113899115946189564484649072) (leaf 4243717))) (.fork (.fork (leaf 57056031) (leaf 57252663)) (.fork (leaf 139103322218701) (leaf 7129)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 58384695)) (.fork (leaf 1228113899115955198964373258352) (leaf 72018481422339))) (.fork (.fork (leaf 464852542219) (leaf 140202699579599)) (leaf 30238650343447)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(monoC true 25 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4522465)) (.fork (leaf 99509359501333) (leaf 451026428647))) (.fork (.fork (leaf 17044108140551) (leaf 817101480593356630685620125706)) (.fork (leaf 99509627953173) (leaf 633)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 693292364427729395758477246472)) (.fork (leaf 136905372803273) (leaf 58219437))) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 460154348287)) (leaf 931005867666333555936184696888)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 38655893521)) (.fork (leaf 458543538941) (leaf 140202833862863))) (.fork (.fork (leaf 67626206978075) (leaf 4538829)) (.fork (leaf 4440573) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4358521) (leaf 1188499817268455153417690808416)) (.fork (leaf 24740152582149) (leaf 69823216607263))) (.fork (.fork (leaf 14844279480323) (leaf 4440541)) (leaf 911196409186092209084383756336)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 136901614280857)) (.fork (leaf 4571549) (leaf 136904298930391))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 140204578693311)) (.fork (leaf 822053845287203943693542785036) (leaf 135804250415303)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 990414902064898750246649135120)) (.fork (leaf 583) (leaf 107212249784323))) (.fork (.fork (leaf 4374801) (leaf 4505987)) (.fork (leaf 439079592649) (leaf 4555257))))) (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 56630151028807)) (.fork (leaf 29138736029701) (leaf 139105067032699))) (.fork (.fork (leaf 95111044505613) (leaf 58384657)) (.fork (leaf 54876693) (leaf 57432909)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 69827109511255)) (.fork (leaf 1059748007188411278803332268172) (leaf 577))) (.fork (.fork (leaf 53795217) (leaf 62127843434569)) (leaf 85214231765019)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(monoC true 12 5 (by decide)),(monoC true 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 53582199)) (.fork (leaf 96214716899371) (leaf 99517816152117))) (.fork (.fork (leaf 476933612333) (leaf 95110776053773)) (.fork (leaf 457066963705) (leaf 464584073995)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 62129722466349)) (.fork (leaf 4506001) (leaf 53221707))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 123709890863261)) (leaf 629)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 476799378221)) (.fork (leaf 4538777) (leaf 45099130993))) (.fork (.fork (leaf 44964896879) (leaf 5014111)) (.fork (leaf 105015105675311) (leaf 871577492225609516479219892256)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 110512261177481)) (.fork (leaf 132507057627309) (leaf 121510330736797))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 4407683)) (leaf 250)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 846815668756404478836625424406)) (.fork (leaf 443643552467) (leaf 140204578824415))) (.fork (.fork (leaf 16079800114231795843) (leaf 442032743119)) (.fork (leaf 54303183) (leaf 53762445)))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 452771472107)) (.fork (leaf 4497955) (leaf 58384671))) (.fork (.fork (leaf 47834058006599) (leaf 58384719)) (leaf 45631544647683)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 812149115899509319876720771140)) (.fork (leaf 437334549187) (leaf 4440477))) (.fork (.fork (leaf 138003407790235) (leaf 53188935)) (.fork (leaf 53332690001951) (leaf 54499815)))) (.fork (.fork (.fork (leaf 4506029) (leaf 46732801155093)) (.fork (leaf 68727329169461) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 43433863553039)) (leaf 4596271)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(monoC true 6 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 139104127393965)) (.fork (leaf 4588017) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 139104664330421) (leaf 1129071441200555326253214793800)) (.fork (leaf 4407731) (leaf 70927023824991)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 4522493)) (.fork (leaf 70926889525345) (leaf 53331750395921))) (.fork (.fork (leaf 96214716899367) (leaf 136905775325399)) (leaf 1188499817268446144018875940960)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 136905641074869)) (.fork (leaf 70926621089897) (leaf 43431850270727))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 43354087511)) (.fork (leaf 58006419) (leaf 585)))) (.fork (.fork (.fork (leaf 4563499) (leaf 4227345)) (.fork (leaf 940910596906454227163330347068) (leaf 106115557138605))) (.fork (.fork (leaf 51132995575877) (leaf 56629748359175)) (leaf 599)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1143928535577245169356555534414)) (.fork (leaf 68727060930605) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 57285435) (leaf 106115288703145)) (.fork (leaf 1010224360840251973481320841240) (leaf 43433863536647)))) (.fork (.fork (.fork (leaf 4407735) (leaf 172)) (.fork (leaf 4424129) (leaf 14844950634499))) (.fork (.fork (leaf 130303739125805) (leaf 140203907735759)) (leaf 136904298930377)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 822053845287149898848545570828)) (.fork (leaf 52212482138) (leaf 53332690001999))) (.fork (.fork (leaf 49796268086) (leaf 55417431)) (.fork (leaf 98) (leaf 4309321)))) (.fork (.fork (.fork (leaf 673) (leaf 18144022454295)) (.fork (leaf 455456154355) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 4473267) (leaf 945862961526514563876414799934)) (leaf 111610833232003)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 470758843163)) (.fork (leaf 25840603750407) (leaf 4506059))) (.fork (.fork (leaf 106115288719541) (leaf 437737251523)) (.fork (leaf 4506061) (leaf 137997098901595)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 96217938927759)) (.fork (leaf 105015105871919) (leaf 461630923525))) (.fork (.fork (leaf 44535388905489) (leaf 4538781)) (leaf 123709622509769)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 15976151900248694787)) (.fork (leaf 62127843385361) (leaf 76424849481731))) (.fork (.fork (leaf 17043571204103) (leaf 96210421866511)) (.fork (leaf 45501833335) (leaf 30239724199943)))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 128107668906121)) (.fork (leaf 80814775779332) (leaf 4473303))) (.fork (.fork (leaf 95115071037453) (leaf 58384687)) (leaf 4596271)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 25839664226311)) (.fork (leaf 124805644050563) (leaf 43891023967))) (.fork (.fork (leaf 54352341) (leaf 466194883345)) (.fork (leaf 58186665) (leaf 4465183)))) (.fork (.fork (.fork (leaf 56728311) (leaf 4227441)) (.fork (leaf 4555177) (leaf 43435608825863))) (.fork (.fork (leaf 4358513) (leaf 116008879808643)) (leaf 1158785629363639204299945443412)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 5218911)) (.fork (leaf 4506031) (leaf 66526963769429))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 120406925860891)) (.fork (leaf 911196408632676376074215096368) (leaf 70926889590881)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 70927023825007)) (.fork (leaf 80823433846787) (leaf 117110136348821))) (.fork (.fork (leaf 127008828317795) (leaf 1138976170883411369896697168012)) (leaf 42336097181701)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4301323)) (.fork (leaf 4432411) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 450892194535) (leaf 4342033)) (.fork (leaf 4497955) (leaf 437468783299)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 70925010329681)) (.fork (leaf 871577492225609516479488393248) (leaf 70927023808609))) (.fork (.fork (leaf 457201197817) (leaf 679)) (leaf 4407799)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 132507191861423)) (.fork (leaf 112711552868493) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 107211712913411) (leaf 139104933028021)) (.fork (leaf 693292364427837485998026178568) (leaf 4489665)))) (.fork (.fork (.fork (leaf 51809779796) (leaf 931005867666333557036501631032)) (.fork (leaf 767577834835439090877182820374) (leaf 53331750412305))) (.fork (.fork (leaf 53332689936415) (leaf 53385567)) (leaf 53332287332425)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 56138415)) (.fork (leaf 911196409186092210184164016208) (leaf 70926620958809))) (.fork (.fork (leaf 42145980485) (leaf 478410187567)) (.fork (leaf 4309361) (leaf 4555261)))) (.fork (.fork (.fork (leaf 53332286906393) (leaf 127008828055651)) (.fork (leaf 473577759523) (leaf 119311307448473))) (.fork (.fork (leaf 56548065) (leaf 99513654517813)) (.fork (leaf 639) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4268551)) (.fork (leaf 464449839883) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4505999)) (.fork (leaf 46732801122309) (leaf 1228113899115955198962762645616)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4424141)) (.fork (leaf 473846227747) (leaf 85221748859011))) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 1143923699357457876775989264462)) (leaf 70927023743073)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 970605442699177659059233914888)) (.fork (leaf 4489725) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 451160662759)) (.fork (leaf 4407703) (leaf 120406926254107)))) (.fork (.fork (.fork (leaf 54860307) (leaf 26941189365777)) (.fork (leaf 4555201) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 69825498701903)) (leaf 47833655336967)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 62128917192781)) (.fork (leaf 4260169) (leaf 56154801))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 56335047)) (.fork (leaf 4309253) (leaf 106115288703129)))) (.fork (.fork (.fork (leaf 53598585) (leaf 42414448713)) (.fork (leaf 4391241) (leaf 5021876))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 123709622395033)) (leaf 58384743)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4440493)) (.fork (leaf 69823216672815) (leaf 478275953455))) (.fork (.fork (leaf 119311441764505) (leaf 112711552966797)) (.fork (leaf 5014110) (leaf 4456841)))) (.fork (.fork (.fork (leaf 4489677) (leaf 117110136316053)) (.fork (leaf 935920755438411884356153589818) (leaf 4538849))) (.fork (.fork (leaf 51407077454) (leaf 4211027)) (leaf 4440557)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1064700371882249584611865968782)) (.fork (leaf 110511187435657) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 40132468775) (leaf 767577834835439091427274178582)) (.fork (leaf 134702322458677) (leaf 4260113)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 56711925)) (.fork (leaf 437603017411) (leaf 55040553))) (.fork (.fork (leaf 4530727) (leaf 455858856691)) (leaf 99513654485013)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 1129071441495734758279361364040)) (.fork (leaf 69827109511271) (leaf 47830836387863))) (.fork (.fork (leaf 53926305) (leaf 89619526868995)) (.fork (leaf 57645927) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 475322802985)) (.fork (leaf 1163737994057491022556762914902) (leaf 4538831))) (.fork (.fork (leaf 58203051) (leaf 48933972287513)) (leaf 140200686117039)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 827006209390692394298373619726)) (.fork (leaf 96218744217647) (leaf 55630449))) (.fork (.fork (leaf 53565813) (leaf 4473271)) (.fork (leaf 53331750412361) (leaf 4243805)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 56498907)) (.fork (leaf 72019286728707) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 50601672770) (leaf 48930482233367)) (leaf 452368769771)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 54122937)) (.fork (leaf 66526426865689) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 55990941)) (.fork (leaf 812149115899509316028228730888) (leaf 119311441272983)))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 58384727)) (.fork (leaf 30238247673863) (leaf 1218209169838954549289179250796))) (.fork (.fork (leaf 58384665) (leaf 112705109844037)) (leaf 53332555767885)))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 435857973953)) (.fork (leaf 70927023825015) (leaf 50064736314))) (.fork (.fork (leaf 4571585) (leaf 51272843340)) (.fork (leaf 58384717) (leaf 62129856897071)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 136903761928345)) (.fork (leaf 52883652708) (leaf 56875785))) (.fork (.fork (leaf 57662313) (leaf 4465183)) (leaf 653)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4456945)) (.fork (leaf 1005271995260933923337441165334) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4374809) (leaf 58384765)) (.fork (leaf 53778831) (leaf 54843921)))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 681)) (.fork (leaf 121506572230797) (leaf 16084304263614980227))) (.fork (.fork (leaf 106115691372719) (leaf 911196409186092210184164016176)) (leaf 39035280089091)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4325657)) (.fork (leaf 931005867408065628105368862776) (leaf 140204444672215))) (.fork (.fork (leaf 55614063) (leaf 1242968575345848894931856703606)) (.fork (leaf 56171187) (leaf 53975463)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1228113899115955196763739390064)) (.fork (leaf 4309265) (leaf 62125695688749))) (.fork (.fork (leaf 140204578660475) (leaf 137997233135739)) (leaf 47832446984199)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(monoC true 6 4 (by decide)),(monoC true 12 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(monoC true 7 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 455590388467)) (.fork (leaf 136905775308983) (leaf 70925010280481))) (.fork (.fork (leaf 106115691307167) (leaf 134702322065461)) (.fork (leaf 99517413531813) (leaf 57629541)))) (.fork (.fork (.fork (leaf 4538825) (leaf 5021748)) (.fork (leaf 130) (leaf 4358445))) (.fork (.fork (leaf 53205321) (leaf 124808731320451)) (leaf 4522491)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 673482905652448238364382052360)) (.fork (leaf 4210951) (leaf 131403384938543))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 12645390409731)) (.fork (leaf 52822711) (leaf 1262776220732490710621275799678)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 1158778375661147563935220793428)) (.fork (leaf 123709622493385) (leaf 65427854876743))) (.fork (.fork (leaf 99515801968661) (leaf 53614971)) (leaf 1109271653573455062324326301760)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 54680061)) (.fork (leaf 136904298930329) (leaf 4473337))) (.fork (.fork (leaf 48453926946) (leaf 463107498759)) (.fork (leaf 1168690358493065901385463300184) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 52828443) (leaf 55777923)) (.fork (leaf 101716973658265) (leaf 53332287348821))) (.fork (.fork (leaf 4473239) (leaf 4292961)) (leaf 62128917192777)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 52228882915351)) (.fork (leaf 655) (leaf 438945358537))) (.fork (.fork (leaf 123709622493337) (leaf 827006209981051255601953849358)) (.fork (leaf 4587989) (leaf 47832447000599)))) (.fork (.fork (.fork (leaf 4325757) (leaf 54483429)) (.fork (leaf 615) (leaf 443777786579))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 92919001391241)) (leaf 96218475782191)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 871577492225609516479488393296)) (.fork (leaf 57105189) (leaf 4227401))) (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 70926889590897)) (.fork (leaf 66526426767385) (leaf 693292363247137775041065943048)))) (.fork (.fork (.fork (leaf 135804115935383) (leaf 55024167)) (.fork (leaf 4210975) (leaf 61029808201775))) (.fork (.fork (leaf 7194383321030331514884) (leaf 17044242358287)) (.fork (leaf 1138976170883411369896697167948) (leaf 4473257))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 55433817)) (.fork (leaf 130303739076653) (leaf 124807791796355))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1119166712108022117865006071876)) (.fork (leaf 48934106603603) (leaf 4309255)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 68725987057741)) (.fork (leaf 4424149) (leaf 4563499))) (.fork (.fork (leaf 4587981) (leaf 475188568873)) (leaf 55958169)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 4260129)) (.fork (leaf 693292364427837485998026178580) (leaf 39058595863))) (.fork (.fork (leaf 140204578889951) (leaf 139105066262651)) (.fork (leaf 645) (leaf 47380054034)))) (.fork (.fork (.fork (leaf 58384713) (leaf 1010224360840251973481186525208)) (.fork (leaf 101716973494325) (leaf 53328528744465))) (.fork (.fork (leaf 461496689413) (leaf 432904823479)) (leaf 4210999)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 96218744414255)) (.fork (leaf 53331750035473) (leaf 443375084243))) (.fork (.fork (leaf 44535523156041) (leaf 54319569)) (.fork (leaf 66526426865737) (leaf 657)))) (.fork (.fork (.fork (leaf 4506097) (leaf 53401953)) (.fork (leaf 86322065793051) (leaf 53025075))) (.fork (.fork (leaf 58384725) (leaf 56695539)) (leaf 841863303177095435342177665044)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩,⟨⟨(endC h 41 true (by decide)),(monoC true 22 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 139105067180253)) (.fork (leaf 1143928535577249675705230868558) (leaf 16084238292916330507))) (.fork (.fork (leaf 56367819) (leaf 4440565)) (.fork (leaf 4407759) (leaf 4440525)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 14844413698051)) (.fork (leaf 4424105) (leaf 72019286745091))) (.fork (.fork (leaf 42334217707533) (leaf 226)) (leaf 46843117578)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4506089)) (.fork (leaf 68727597867061) (leaf 57072417))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4334095)) (.fork (leaf 40669405231) (leaf 931005867666333557036501762104)))) (.fork (.fork (.fork (leaf 4538837) (leaf 47245819920)) (.fork (leaf 4342093) (leaf 58384737))) (.fork (.fork (leaf 140203907735727) (leaf 1084492905179650891422031331382)) (leaf 56892171)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 46440415236)) (.fork (leaf 57613155) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 52228882915343) (leaf 62129856700463)) (.fork (leaf 68725718556749) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 601) (leaf 4235779)) (.fork (leaf 85214231748619) (leaf 1242968575382764907675556167798))) (.fork (.fork (leaf 4276505) (leaf 85218258280459)) (leaf 985462536780692576485103419406)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 472369652513)) (.fork (leaf 16079734143533146123) (leaf 66524279136309))) (.fork (.fork (leaf 4424177) (leaf 29140078338053)) (.fork (leaf 4555181) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 54696447) (leaf 133)) (.fork (leaf 55401045) (leaf 4366867))) (.fork (.fork (leaf 99516339658901) (leaf 42280214599)) (leaf 18144022437905)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 53331750412365)) (.fork (leaf 56187573) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 4407727) (leaf 871577492225609515379708264480)) (.fork (leaf 139100905971885) (leaf 643)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 742796666782183246296282071052)) (.fork (leaf 46734143692805) (leaf 127008827564131))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 47782756376)) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 57269049)) (.fork (leaf 95117218521101) (leaf 40266702889))) (.fork (.fork (leaf 4538769) (leaf 4555189)) (.fork (leaf 4440531) (leaf 87421711769627)))) (.fork (.fork (.fork (leaf 54139323) (leaf 4473289)) (.fork (leaf 635) (leaf 46734412161093))) (.fork (.fork (leaf 575) (leaf 693292364427837482149534138376)) (leaf 53942691)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(monoC true 25 8 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 67626341195803)) (.fork (leaf 128106594902153) (leaf 140203773255855))) (.fork (.fork (leaf 43756789853) (leaf 470624609051)) (.fork (leaf 66528440279095) (leaf 836910939368709853920291733522)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 62128917192783)) (.fork (leaf 48934106505241) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 467671458581)) (leaf 4473241)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 55827081)) (.fork (leaf 4473335) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 42682916941) (leaf 54628696190)) (.fork (leaf 443509318355) (leaf 4473333)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 62129856897103)) (.fork (leaf 54532587) (leaf 86322064891931))) (.fork (.fork (leaf 70926889607261) (leaf 72019286777859)) (leaf 61029942616163)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1084509830362490931463398277174)) (.fork (leaf 58022805) (leaf 95118293082253))) (.fork (.fork (leaf 4587983) (leaf 4456897)) (.fork (leaf 4227353) (leaf 18144022454287)))) (.fork (.fork (.fork (leaf 4399639) (leaf 467805692693)) (.fork (leaf 140204713140347) (leaf 42334217674757))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 452637237995)) (leaf 4358525)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 54335955)) (.fork (leaf 123709622509721) (leaf 70926621089889))) (.fork (.fork (leaf 136905372803241) (leaf 812149115899473287231209766920)) (.fork (leaf 4522397) (leaf 85218258296859)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 66528037642343)) (.fork (leaf 1129071441495703231432567619656) (leaf 4440501))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4555249)) (leaf 55056939)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 72018749874179)) (.fork (leaf 4506093) (leaf 58384753))) (.fork (.fork (leaf 122) (leaf 734096635537178628)) (.fork (leaf 52229017165851) (leaf 713101823203226734181224775704)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 43085619283)) (.fork (leaf 665) (leaf 15971647750865510403))) (.fork (.fork (leaf 4522423) (leaf 34638307647519)) (leaf 58383297)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1109271653573446052925511303232)) (.fork (leaf 53959077) (leaf 4489713))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 472235418401)) (.fork (leaf 43432789811215) (leaf 4456849)))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 62128917192721)) (.fork (leaf 139103053652125) (leaf 124806046703747))) (.fork (.fork (leaf 139103322218653) (leaf 53332555735117)) (leaf 85218258313243)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25ce0ab86550e3a15041da497185620c5a4b7c6c7054525b638b85cb0efd25ae1ea83f092d3172c0b449678a821a4c38e86c70caa0a8c0ab88ef08fd25962678963852a00424b0c2a5071200324afc787052a1df24aec7150849226e39e819a911b102c44686670266226a446c88d0276066c4adc8170f2122a622788a892b30c84114888312af087c1614955929e15ba4a9c1b3043e0b0c199842d0ce125461ba84650641253e3ac85029107220c0924885910a01f24a6c6211135227e33d889e929713dc3584949895608424a3c5bd06d925160668664928710240b24941857e008a49fc7670a2124f613d861c92770f2c09749398d8211c249bc1c10ae924d6193808e92671c3c25f493187060382497c2cf007124b639c84e2925709442fb4929874a040a493c6a10891249617d805e924702dc327492187ea054a48fc7750a312476142862692371b1423c4919839e160248bc135111d245623a888e922715f4447491189ee0642487c4f70a8d2436447830f0919242e447807109192146428888e92131014447490782c2223a482c2bb111d240e00f888e92031d8c44748ff8a1a223a47ec3c9111d23ee096888e91f307ec44748f7911e168444848f5911e0d4c44848f3911e02cc44848f1911e054444848ef911e0a9c44848ed911e189444848eb911e0c6c24648e98dba223a473c493111d23960fb888e91c713dc21148e189ee0e3c14d48df85aa224246ec7411121236e12b889091b3224401281e891af1c4444848d58cee2242469c42111212346447851b1121233e44883d3111d233644881d1111d232e4488583111d232644783391121231e44884c9111d23164488239111d230e4488749111d2306448857703d122fe44881db111d22f61a188909177135444848b9848a224245bc4f702b5225644a80e2916b174c0f948b1852a0eba443c887082208a2446c89b079e188438a84250e7a2232459c67109a60f5c457842d066622cc4438863114609341a08229051210440e580e9021a22c2459c21f058608a2458c49f114d22be431844f115122b643285590186229a455c44f10ca22a62d788a78fda0b2a451c8830eb2200c40081b3024a140c44448a58f7622943dc882f1066228c24048a590621c9a451c7910a2a066c38a84250e791e36362847903bd1e4637387910f161e34348839700c60d6a3c8c8810ca202ec2d380630d221e441cb48a1913622841e78715084a1884446873d0336018c41983969143226c31087b7102b20bc240489b898205cc44fc5fd03361b9c44e889f0f1a1e4444d489f913e08042aa85fd04aa066c3938063102a0e5a44fc0bb06b61944440878b0d2122763c787931137220434888998b4e194244bc21f05860cca44ac32b04fe033c2b387550876028c36980b10c95224e1808396911f1b8c44748918936223e2b28312911b22343da88310e4d2236417848091170c843ff856e91130c84438856e910f1c04442c6b911071d64138488189ee10da43fc50507c921f630a83e490f7049c1f24879882e0f9243bc18f07c921d61f281eb027d21ce1f28645027d21c61f2829f027d21be21a848c90db0b94246486b80821232434c59709060d32433c59703ba0d32432c59701420d32431c5970e520d32430c3e502aa02a242fc3e5055202a242ec3e5002602a242dc3e50eee02a242cc5970b360a6a42bc59706a20a6a42ac597015a0a6a429c5970c8e0a6a428c6f50919213e162848c909b123401681e89097123439881e89093123412381e8908f12340c681e8908b0a6c03d859690870a6c37f859690830a6c2588596907f0a6c10e8596907b0aac054483b802e02a241cc0a90e46190241bc0a90482190241ac0a903021902419c0a905ce1902418c0a900861902417c0a90e9e1902416c0a90b3a0a6a415c0a9015e0a6a414c5130919209e13e848c904b187c246482385360f34054482185361b0c054481f853603c4000481d85361a14000481b853610c40004819853605f40004817853614cc000481585360b740004813805e04fa408c735027d203e26e813e901b092c09f480b83de04fa404c13f0f020f92403c13f0a4e0f92402c293027d200e09f81e107c9200609f872d07c91ffe09f85eb07c91ff618481e88ff712940f447f9841a07a23fbc05506991fd636d834c8fe719241a647f187de0d323f7c34d0d1e165a3f6c34d0622165a3f5c13f01d619023f4c13f0d0219023f3c13f085e19023f2c13f02f219023f1c11103d11f8637581e88fbf128c0f447dd83d2014c24647db891e07a23ecc1e903da12323ebc1e907d212323eac1e9028a12323e9c1e90a4a12323e8c1370c811f3e23d86408f9b161c32047cb867e19023e4c0990c811f1e38f86408f8b133432047c38c82157405447c18c8201ac05447bf8c821bbc05447bd8c8216dc05447bb8c82032405447b98c820ffc05447b78c820adc05447b58c82006c05447b38c821d7c05447b18c820f1405447af8c820e5400047ad8c821a3400047ab83d2093c24647a98d3e07a23d3c19703d11e9617c81e88f47000402c86408f43000424b86408f3f00040fc86408f3b0eac000479b88a200023ccc55b00011e5e000866d05351e5600085ef05351e4e000869705351e46000843f05351e3e00082f305351e36000805105351e2e00086d90535) (ReplayFast.packedGroup 6 0x270e20188af878e267625d889b91360bdc4ce49eb820227ac4578953138527ae42f88ae913700dc2a682cd1135262e4c5854d083620740f948a1914227aa4c5c98b13d7206c09d489b948a07ca40cc81913d6226a40cc81903e5226644c88a18f160dbc450489b9316226640b813a910322644404a5394ee294c2124a7794ee226c3cb879094ef1e5453a8726948b207c5224a7594ea29dc05486ab053529de53b86410c2e02a253bc0010d7e0a6a53aca7514ee0004236829a94ef190413b80a894eb02a408a829a94e7249410986a294e325240f1489392fe066c40e881909ce1cf435288930e4d29be41a8877088208f4146890b11fe29a2536c78b1142207c1b7813a94d725043794a69924e11fa52ac85710a62952533c85710aa24c42064a65926a216442980ef122a17c24b1c92311d6246c4b1863694c712541484953900620044a949d1924a1a8a4a7c91f034922b64a483b90fe613f2528c2e106b922a640f81f31152037440088030ae2294445588ad0ade253c4e84a5194a2142a530c841107e057c48383e0911b02c44464a5f936e053a51bc737146d297639e844a915b225c45548898452207c0f988a5111215341ba841b0ee2022438d8619115a198c36585631357179c3a848a5914a192c4d580ce94b7158c3314885910a08a24cdc0890ac6266a456c8ad0a5e19c252cc93110aa215c10b48899002200c4444a5786fa232425c489d9246227252ac86d0bb9294e3db8815019e159c3aa843b01461b4c058864a915f113c1b08289013a060c08b820f003a11bc33985d30ae207cc28588af14a30dac1eb845909a60ba23c5c0bb06b61944348878b1101254e4a98a4f912e2552454c81f10ca229c0f9828901ba15c4285836b08b20ba4269834107ae093442f88a8949b155c17548a386ea1f943f488011006228c44484b303ce021446e8142935f26bc22f48158e2a145440a4a4b8ff20ad405f4a4990a2249c31a49579146255c1144a4782d6111a522c98b0275290e42889270d99232e02688cb0c1d290648d80df0b52182a4d5c0b1135526764ce864a947f0e241524a3d9236210441f848512c7258c31e489d8bf6227251dc34911e21b5251cc9230bf628b251bc56906b928d62e7849101b128ce00681d301ce28c64a2886d03ae1d0a517c94510da075c3a14a2d91d618f44b1878c9343268418b4a2b944625943c6497d854625f43c64a2992361f7c20e8118944f06cc2594a2590a211fa511c85310aa05fa510c11d0df5287e49388510efa19fc1ed85b10e8526fe49388510c6922d614a863a938709344e18183022e083c00e846f0ce622d42b888b3137d225e4388321112e08a250ec9cb0c11260e493885113060ed250dc92710a20ecc0eb83db0e8628664ca800c929b0dbc4a6848090bf19c4216885f0665285e158808c90bf21d442f4a1591ce1a0c253485f90be1ffc2b78229129e284e16181b3043d284646f878291170dd418e84650c26222a507c5630195201611080091009283632b83d69417214c42a8534941327cc199842d0ce1229e43289a5114d281e49a8782940b0f540a549f9928a27e2501c8af07ad27e626f89f89403251c2b549ff88b216e40c949c7938e19c24c1c98308fd27f6325859f07bd220e0428321110612ca4fdc54f11f127e623487d6936b11641b5850b037a015c04487610a96186433186ad136a03f420c81f1067a024c4f849f791560f5a4fac613063927ce1df81b3043e0b0c11449f1870e2134072499d87e62672446c13d1119221e44384769387270c0ec49a5934a127a444c3bf111127be38d8771045127b60f989eb883615324f4c2950831279e48284a70c7a18244f2c3890005278e49f850f1022058a4f0c6190649277e04d89dd81ea0a72416c9331059276e1ab845d02dd276614a84ce93af0dd4444c31d08ca184c44449d5925e14e24e9c2950dd9254e4a9822893a3254c11449cf8afe17424e6c2150a29217e42f82289373142c4dc49cb83a61c824e4c52f0ab1271e199842c930b261436949c5921a19ba44ec8eb113922464928890911f1c943a8489185fa154c44880ed111d270e3bc8207134b04344d28887039526d60448619136a198a4e0c50b0ae126c64d8845e937f142c17489bd88b20daa4ddc8a90c6200d24dcc1bd00ad22161618885010926de36385de936b1164356836b01fa142c4d981bd03e2015a4d9c73311ee136a4d8c04b0c9603dc2cf83df068926be1a280f70095217e4398321112f19c44418897085920b6416885910be051a4d6c0c30d9526ae36989a98ace028c21d8754934f16bc1eb49a581d219c24d1c10f13430ac4146499f928a0d724cec487111b1cac0c484fb062a22324cdc6630c3126661ea8140932f25a428f49958712039a4c9c1ab1323192c0a6859f0c71262e4c5878b0d220d6c450836f0ace1d5421d80a30da602c4325498f900e0bd23ebc6530fae080a4c6c1190f8e06a24c5c8810ca202ec450836f0ace1d5421d80a30da602c4325498991361c9a4c3c5670c961d54058843b0da6028a4c2c0b10c95258e4b1878693070a8c07a86929303251423e8742913b241431e48938f2a224c44e4975924e25d24bfc8190f2125f6363814e92f7209c43783590bb925e614a878692db209c42b88530da225b433e49778b961c5a4bac11b0c69)) (q (ReplayFast.packedGroup 6 0x279e419883113121e423c5c5c10f722e6c59087bb0f1629744ae895b139925ce3df890b12e5220602483970d221c9c26b81c50bb614b44404923924623ac4f34967924e21444b3494b8092252a51ec923147928b64918a2c930724fc4c14b1f80920e5c348872705a62c7a5edc049072e1a4426b803b110128e64828a38946f25143fd8a369437251450d498190d626024e2c80701ea1c0c4e24b05871208fc5824ac3852a1dbc5614afd8f7e0fb41028afc97b30ac419a8ae297af201c2e5837913892f562e5851715852f4e2e5839316092f463df85cb0caa2bf25e7c807044627125e6c80700fe27125e5c807096a27125e4c4d116092f1e3df85ad15f92f163df80c115f92f0e3df835f15f920ae415891d04552f06415891d01b52efe4a381ae977b251c0914bbb925621540dc4bb9927a217404849d58fd627525dbc7e512760f425dac9470d6d2ece493885107b52ec649388510d992ebe49e885d0385208648c8821076d2eb647589230c792eae49188eb03c92ea649188eb07c1218649d885b020d24be42b892f10c216225d3c857125e21840ea493392661ebc397490f80920e5c34884e7163d29864918a60925324a4429890e922324a4429891093d7192c0a689eb092a148a446c64b111a0532531c64b13d6298a4e6c13b139a12024a6c94d02752886510813a974b04ec10a827e974704ec1b783ce9427284c1144ba184520a0c11b4b9f859600d42d78630934b0b2c01a89a50a39269e4d382ca935b26b41654797849a0e843cb87250089223e447824c94f329e4121824c915f03f40c988af0d5a032a4e1c9c3034e03f2507c193141e22ba4e0c1f3138203725cec481019e14525cdc02909012e66190808508ca171a4fac0850ade27d42e34a27944e02125cbc53b0741226e2a5805711361d841924b958a961d84044499d933a09e42a549e180ae278444d48878ce21744443842c939327243384b938ce200f40334b918aae1d1c30048b78aae0d8c45b4b8f8aae0c0a5c6c5570e992e2e21e84f0971310f40db49fb81ea27ea427c0f506ee213a5c3c0f50f092e161c480d5109d23861c4858511c12e0e1c4845697030e243164b7f871200ca5bec38904b92dee1c4854296f30e241944b7787120cb247cc29500b623e25bac29504dd2dce14a862896e30a540dd4b6f813e04aa5b6c09f03091f6e37b869b0fb5236637b839f11b12dae37b819c96d31bdc07c4b6787da066447c4b6587da1724427498f856200644c748778562110443b4b6385620ef25b0c2b102612d7e15886c896bb0ac42844b5b85620c8a556c4b7050e2ab25acc4b704b618025abc4b705012d5625b868896a712dc2c94b51896e0e9a5a7c4430cb222da5a6c4430ee52d2e22185989693110c2744b478b1e07141184b458b1e0cac1c2489f8b1e1c5444f4a5d8e4e135c16981088f171c9c26b8a5d0f152d0e2e5869910ed2d062e586df11f12cfe2e58413109d2cf62e585f89677172c1a74aa58f122a9259cc0fb11b12cde29588d88fdf0f8c3f74b35802a2ab2599c69515592cc61788600965f013c45b4b2d849221da595c39b10ed2ca63a28558964f05643654b258c320222591c0cf04fd2c8619580e291030ea44404b1f8d4a22061808880945724b45154a1f928a287a49ac93f076925b648d896c946b247c51a498d92362632525c9451495285648f8a14942324d45084937926e105258ec93500092c6e49c833a963325143a14b17928a13aa58ac94505b12c4e49f8268926324c410b4b1192620dc2587c9310b852c3648f87069617246c3684b0992361212583c91b0c6d2c163ee868a9607246c3054925924a107a580c91f0b9d25264a483b895ff24d41ce4afd9216055a57dc9350be12be649f84f895ef24fc3064af5923e0c32579c93f07692bc649b82b295df24dc0634aed925a0b7a575c92d02fd2ba648f84a695cf24b42194ae592921d5a3f7c7ef0a912b8e422809695c324940824adf9292122256ec94901492b6e49f876495b3247c06c4ad7923e089a56ac93f02c52b4e49f840695a324fc15e4acf929209aa566c94909f92b2e496806c959324b41854ac7925a1bc2562c92d03452b0e4688622958324c41984abf928a02fa55ec94507f12aee49f850e957324fc0104ab7923606a255ac92d08a92ace496855e956325142d54aaf92361aba556c7c10c552aae48d83b09553246c22d4aa792360462552c8090b992a8e4988472954324c40e44a9f926215ea54ec92d0a69263e404875a94d3214453448a3926a228a505c92d1415288e4968a22944b249c51249f984c227e24d9c935136528ee4a48a3a916f230445b48d991b2263a465c9491195295e48f8a56953724d432188cf07cd1f5e4a287d692eb21444ba4a7594ea0bb23f4c9350fca1fa414788bd07cd2a66428890114d12a5e4a28258952b24c4386869d02ce11ca549c0fd0d5a198a500c5b514012a461c48460951f1b3c1824a6591ce299240ac893084a207c40a8215027528064338a00951b24942eb4a8b924a0e02544c91b04121212543c77d10a229a2455c86d0cf9229e453828909a60d041eb824d10be22aa542c77d15070a542b94a818b4a27c253fc3a10cc614ec2b14a7d906220cc3c68a2b14f7148447082b10bc91e2e100878a944316442f482ef144129e6279879780de) (ReplayFast.packedGroup 6 0x62c2a2881d15522adc52b87a1083a1e943d68b1e98cf2f3c40a47cd95521f3452b4c6587222a5a631ca570f4a318609c818695af0b6c1d6838d15262e5c44288bb0c66235c56b4c5f871a221262ec955098e225a62dc88f13fa316652d8c59088d216e26982e9137a2c9452d888f189e2e7c35a86fd09fe216c4ff4c59964a05aa616c81f164227f46164c57936e2c6242ec9b902d5276642a885313b1216e46189ad10aa215c42d885d186e31044e784c308fa25c449849d993b2024a5c3c83511660ba442c885314b62a4c5c38b9698ab04844e74c21909e15e24ecc9d918422baa629c85710a627c44ce4c518cf229ba620c85710a63102627c95310be223a626c81f14c62882625cb251893223c52d4c478f4220743da816d163d2aae23e8b1091070f0c15a865f11052bb642a885313be2bb2554caa90faa2aaa622c8c3135a27cc4eb89c713fa280c223816b164a296c447887310ea222a621ca2f172931064f88b94987f0cdc61ec8df166d30ee3fe8b36987322e40c34c3790ea21cc50989590ffe255261ac95512a130ce42b885310da1772618c0df1551277e4ef8baa9337230c4d689d7133530be41a88b305d226f4417881f02d62e5453187a7144230745cd499b906a27cc4e389fd1406111c447899b02d530b64d78ba497b7215c429886d0bb925fe40e897f0f2729743c787930f2a2f6a615c00f183130a63d387b70f6a1514555816d030e309e45c8b2e984b2e944fe89ae970f2e1c4d949a590c6269260fc81f11262d144bf8a6314421dac5a3881d105e2e6c3da8a5d138e27cc2a28c1f0faa037c5544c23939621544298a23184308bc5734c1f938e27cc2a28c1c97b322cc1748a4513862a4c600cc01111d2e1e48a8b86979f1f7c06f8aa8983b1f7c06f8aae970f0b1c06b8b8713d20dec485881d1206307410d866b14de2f3c4248bd8983b240c5384b9f889e230c4318b9e918729144d58a7914b6300257fc85910a6245c57f4b2f87ba2cba5eccb6711862f624d3cbd10efe2c1a4d6c86313591fb63f689a6983706c45d44aef90b2215457749e797de1eec3dc89e7105e2e6a470c8bb16012b863b68ae090630ecc5d94833906620c447049e7968a279a53dc87d162521fe43f8b12914324142fd884d0f1a28b40d88bfe95c7230c14a81cd15c522664d48a6d1132228448285fb145a1e344208a7a981f0a6431f8ab109be1fe44658897046625525c7c47d16312fa64f08a5b106a223a58ec8df16392b4624c8ad0982f21043898529175a2ea411788e293f7242c513895103fe244c4fd88f9179e21345e34b39937a2c945ca8b3918322a4a59cc9bd164a2e540078a92921f1e3c3c9890e94f320d453c4ab18e96137c5584c198f5222f459748a789a6229c4a989f691132c9452d82e9172e26f454989ff172a26e43678167032a2aca425ca5b141e26740b389e090f320ec43c884b108a20fc4818a690a3e2cf45a089151112216c4818a69001a279451f882f109a1f7453b895d12b6206c40f884110da169460c89c7110e27cc31f8b391832271c4f9886d110e240c43c885b14d2147c5a188451076212c41f8b4111a21f7449d8c11112d2ce66068a5b164a27b46048985164226a45ce87b5175a2ea4117894113c22ce42e2826d182d2ce63f0874b133d2226430890310f221942d28a69001a27945308b0498331694436885b120629a428f88451076212c41f8b41122a00344f28a3f105e21346018c0514ee257440f884113ee301c60c885b180630144f789f7120629a400689e5147e20bc42687dd14ee25744ad881b111218fc59c83bb09fe12bc5f484d305d226f45c7888f108222944d889b90cc22ea25c7c81f14b62c944f6898497d326a45918be9173a2c8444787b5182d2ce63f08841175225043a5899e91131f8443c885b120629a428f88451076212c41f8b4111a200344f287dd127621041df888912a2223c15a8a5b16722e3c5d68ba9045e250460789e09833273c4f98957014e223c52d89c3164a27b45298c09130a2c844d48b9d0f6a2eb45d4822f128227841fe8c1912b6206c3088373182d30665638acb051e17d429f4c1794ba283c60ac0751615304e422884101a62a2a608c2b5166d303e1dd8abc91170efc4454c0d9806301c4998953111d302e417895d181226145a289a9017a2e72499c865134b1fb44d24b1d963a28441a3893298132c8c5f5c985135129de53b8beb0f1e1e4c4874c0790ca113c5cfc7ed173d301643289ac980726ac53c8a5b114a300659289b0935b27244d64bff802222c42908b5b11ca20bc4a78bc115d12ff64328bfd135b1fb44d64bfd9392275e4eb89ee97f72e543a58a3697ef2fbc3dd87b917ee2fe45f54bf78f722fda5fccb45105e2e6a5f1c7eb0fca2f8c5ca4bf7913e20bc4e6494d8f761ee45f4882f17d625324d8c16b13da111c4d8894a95d323945744bf5888e26c25f9c979002220943c64883944e220c438895497d7206c5f54bf1905e27325f7ca630b8228844d78bed9152111c4fe4beb9312256a5f4c95d0f7220bc5ce4be791fe2eb25f2c82f17362d14472894f15d22f063858bc097c7042c3ec86a897c3196c5884bdf91fe06c40d58bad12be29224a5c7b9102929d63de87bb14ea14fc0c3894a93af200c40083bf13ad2f765ee87b9105e27325eec7bb12ba))) (q (q (ReplayFast.packedGroup 6 0x27cc31f8bfa997b32f44d28c91105e207c449895d135e27343db87b5104a280c4e389f3031632ec49c8cb7110a235c52b8c6115b132ee417891f104a242c40e8863197207fc41d80b914de075c1d98bb1001a147c3be8a05147e26545b88a8307322c2c58c8af707f621240b8887b196e23fc415892517aa32ea65ecc91103e26bc5d2889318de2d1265dcae311f132e64b38af2996f240c5348a87001a25e451f8b0b07f6057c5d44cb595262b5e47480b912e531be4128a99001a28fc2fd878c994f2aac659c075023e25ac5854c91934a324465989a5194e324463787a7140627f4223816b164a217c45982e9137a271c4f9818b0a8a1f7c56b89b9196a03444ff8c2312720e3416d88851526235c45d8ad8996b1f7c50189c713e6151455b4cb39406217c45982e9137a27f4223816b172a1694414885710a627c40e38a0515fa23bc5344cb1940a2bf4657c8ef14d1322e501885f11660ba44de89fd088e05ac5ca85a51052215c42988e517862ddc5404c23984610e46454ad78f4e06b455b4c6f94063134417897f16422e6c4fe844702d62c9452d885f11660ba44de89c713e6062c63789b915ae32825c3cc2308722bca56bc93915ad32866118ca098df3134417897f16422e6c501885f11660ba44e389f318de24e42d982af060e2a4c44288e901722e1a656c4691957141c5274ca99406271c4f9863f157e1fc455e484791ca2a6428f8bd1109a28141cc828d16c200344ca882f126a2c4c50d8b1904be11f45dc4b3993e624ec0ff80b912b22a4c3fe8c3c994b1a745984ca79406269464889c713e6151465387a7194a221c3f18121156d329e4fe844702d631343b5897f168e239465388e5192a3134417897f16422e6c3db87b5140627f4223816b164a296c42f88b305d226f44e389f3014e1dac40e8a99001a265449a89390bc6097c0bd89b9172e2a4c3678b39108e22040b383a313fe2b2423e8941162d329e64f88290b4a2f4428f8a98994b1e9c4178a03138e27cc2a28c4d1126329450189c713e615143d387df19462c0a652cb45191a2e6a651ca0313fa111c0b58b2510be22cc174885510ae24642ea89ff08fa2c4408f8a051531327e5018887189a20bc4bf8b2117361edc3da8b2514b6217c45982e9137a2a645028399193e24e42f1825f02f626e45cb8a930ad2253a64fcc4d105e25fc5908b9b0f6e1ed45928a5b138e27cc2ca885f11660ba43b5881d15e62bdc0ff80b9127a2ce453788810cf205c411689ff172e19a429b84e11581253e3678846992b20a42d28bdb18c72ddc5e14847938e27cc053885f11660ba4626876b103a2ce456283a3110124d654c8a0507321df4458800d16fa2dec4808c4d105e25fc5908b9b0f6e1ed44728b2514b6217c45982e9138e27cc3b5881d126a2bd457b81ff017224745378b3903ae0ecc50d867902e2220442389ff10422e5c116845309c224845984bcf832a1b3c5624bc18cd62e5a648ca0310be22cc17489bd138e27cc2a2889312ba207c42b8853135e2e94590882f12fe273464887df01be2f045e78c6312723254443826d129e16944f881c712ee28142a08c9e929f226c6118ca09783207c4d78ba5164225fc5018c911126257441789cd10ae214c5a288e51782207c4d78ba5164225fc449895d105e27345018c8f153200343be896f15222dc4458894e9783221c5e088290b4a2bf40e38a809943003421c8c9f95e632765d881ff19370ecc5374c9991fe29a264ac85f11660ba46478c95192f23fc5344c95933a24e44de800d140a308c1cc889b15e616cc649c0b9152532464d7881f1126257441789cd138e27cc2a287a71919323e2d2882910da2f6c0e3857915fa26dc47b8a2f138a29ba646c7df01be2c0a5e0c85f11660ba44de899d153228141cc8bc104da01dc44d89ff0bc6322a5e0c7df138e27cc2a28c3099172bdc579867903fe29ba4a7c90111ca20bc4a7899d01be1f7c472885f11660ba44de89c713e6151439d8c311606226c3d58219178e27fc0ff847d1915253e574894f17be2f02645cc5114b121d611a8a0514d12bb620085e315d930d6449881f174a2d1447288290b4a2bf40e38c3290e727f4223816b164a296c447887310ea30d2644c3c3056a293a643c8351801321646d89488f9f0eec56d87cf14ad30d61e182b51869318645c8c60941723fc5054c838f6e1ed40c58c6b18da061a505c4e5141530de61b8c5a99032e945a24c0189a60ba45228a0f13fe3002555c85510ae01d455548ab904e215c42988aa98ff07f429b8adb14960f0c5274c5d95b62aec24c8c5c98fb315c3594c798fbe230c4d68893103e2e9440a8c79168a037c52d899d18a615e44db8c6313e6271c5cf86fd09fe283c4e7886d08fa2c62631c7b70f6a15140c58c63160531c646189ad14da26a4449881f10ae214c5d2881518f2319c5a28a5b0a8a011c5b68b25133a0efc5c4807314ae05ac3e783d9088e2b5456d8991132627bc40588fb18e2254263dc86d171d31d641a8c748f9b15140c587cc98f3252c41a888e98b3313c62c89fc98ef313440f8b21174a20d441789af173631d63dc8c5a98e70b6c5494c699406271c63489f2941710044efc9df141531c65d9886f001a2ddc0ba4c6f8f6e1ed40c58c4d0ed62074635888118db22e43d48b2e98d704e452b4c698fbe) (ReplayFast.packedGroup 6 0x335449d8cb1038e05d266ac82f1922280c4e389f30dae151442f88b305d2284c449895d103e29f449c86030942197455c8cd510b2215c5928a930dca26d266ac16b088e27f44d78ba5139a2c843e88aa912fd29f64f18abb12aa1d7444b4c2f9992280c42f88b305d226f44e389f30a8a207c5ca816b088e27f44d78ba51642319c4bf4ad190d62bee4898bd69993280c6488cd3110e332442f88b305d2271c50989f3104a2bec2ff8319081e2b44412890314d2003451f89951616329c10489ff162e0ae44f04ad1910a29c444b895515a2329c4ff4afb999220945018c9119a6221c4e389f315f6280c6488cd3110e33244128cb695f72214538895910d630bc57d4ad199221af4412882f1406271c4f986d71126257440f8b2513c205ac22389fd135e2e944e68ad1127201a453e4c2f927630bc6588bcd0a3e31a64788a6895f7324450189c7142627cc538889712aa1af441786d710be22cc1748c4d1126278c55c80690cba126440a8b9b135e2d144fe88e51532111c28f816b12d22c9457d8a92946729545198ccc985f24ec2638bd112b223dc4358bd69783278c56a8955127a0d540eb83b31782263a632c81f13fa26bc5d282e9112624e46608a93018a2d142fd8ae894cb29945494ccb92760e2c62ecbd111d22a4a4cbc8e90dca330457e837a94fb29f45a24cc994063244669888713b633246488a03138e27cc36b8a13189a20bc4cb893918ba265c49c8a03135e27f4223816b1922217c45982e9137a271c4f986d71426240c534800d140a2654665889712b225544358913179a24ec4f1831918ca26e262ec88514e2225c4aa86bd18ba1ad42ff897f15a230ba62ec939140626bc4fe844702d62c9452d8c91138e27cc36b885f11660ba45098c4d11262aec56d8c5d071602d45cd8a93172e2c84089897f18d22d1257dcc911406217c45982e9137a271c4f986d7142621644298a65110a29c444b895912aa245c57d89390d06278c18c89b899a7280c4e389f30c7e284c2318c890fc21fec3a58abe99a325bc5e34ccf905221b442a885710a62c442ee858d199b0bfc5374ca383fa2b52617cb9b1641265e50189af105e27f4223816b164a32444e389f30a8a224c4cb8a03135e27f4223816b164a324442f88b305d226f44e389f30dae284c4818a690a3e1df44b488b519822a4c665838b112e25644aa891315ba0ae44dc831907fa278a4cbc885132e25fc3d387df0d6a30bc5578ca3168a01a463449979922280c4e38a1313e629c444b89550d7a256443586d710be22cc1748c4d0ed62c844cb8b9b0bfe103c56889ff00d211f45a38b1914322a624cbcc911406271c50989f314e2225c4aa86bd0dae217c45982e9189a1dac42c885316422e6c24c8c5d157201a432e893b168e2a4c54c8997136529c626387fd0eba29c2665c90314d200344ca880714de075c0af8b169983216442988e9122a2bea664cc911406271c4f98545103e2e94590897f102a1e9c35a8c1c94e3236c59b4961935e3202656ca03138e284c656896099231efc648488994ca22125fac16b17ea2e9259ccba5152626bc65ecb25148f291c4fe4c6f846a047c501885f08fa260452c86791659324664889a518de32444d28cbd1672269464788889673276c50188870ff627f4223816b164a217c45982e9137a271c4f9863f142632ec3f089b916720b6c1c68a93110a23d444b895508d22ac259cca03110e2094485885f11660ba44e38863197207fc59c8a6f12b2141c1d988851762240c006877d140a28fc58288b507322c2c5388af698df2094501885f11660ba44de885710a631bc4fe844702d633145ca4c6f904a215c4298c6f0b4a2a0465881c698df280c637882f103e224c4ae89af139a2e94412886710c626746648cc11272267452d885f1166271c4f9818b112608ec3028b45172e18cc52b4cc191fe29a40068a3f13ca2e0c3c68b0b09ca0fec6604cc99406221c412890b10be22cc17489c713e6218c65c893b03fe02e4537895915260ecc3fc88df17622cdc006877d140a141c51f8b05116a0e644428b0b15ee240c5384cc7909a2c62662c5a51502330e65881c6998329ac5d44c6f904a20bc501885f11660ba44de89c713e6062c449895d103e323c5ca899d02d6111c4fe89af174a27343da87b718de2d146608939196e31ac442818711ae22e456c4cc1904a280c4e389f30316217c45982e9197202e45498cb71176221446b820b15b125863fd8a03138e27cc31f87e1156123d646e87fb066e141c59b4a7184e621ec5c288f514e128463678a10911326946488a03197a27f4223816b164a209442f88b305d226f44e389f3014e329c4ff8889127225840ff80b914de2a4c0eb83b31762003451f89950f1a2c5c276894119812226501885f1166209465389c713e6029c65c81ff017229bc0eb83b317620034502899507322c5c57b894102e2282c4444cc19372059c65fc6cf158d2586412882f1962259c3b4823516260da45dc81d707662c5c5d88941001a147c51f8bd10f1a23a4276888898c308245854cbd93b632f4648882f104a2694630887103fe32c465c896716261da41b48bb900ea23fc4b08b0a98c32094485886314de0ecc5d8800d147e2c14585827311d62e124b0c96114d129f61298a7c9977280c44387e110be22cc17489bd138e)) (q (ReplayFast.packedGroup 6 0x324442c885313662be45ec893d0d9e2cd45a781291612061a547c835148a24ec0ff80b912a22f643fe8a8e98c31a745ac4b098d3a2b0264dcc91148a1e9c449895d103e26bc64689cc955f0d2c2a28c91148a230c4d68c7712fe1e9c3ef8aaf183a24642ea8815135e20d46078c01136e273c3fd87e5111e296c592816b088e27f23f2c7e50fd6067a4dbc85510ae11f4588811f0d6628144db8bb11302326a61ec9f3187a25624ccc5fb12c5291641a8a4498fb213463e48a18bf622844cc8b0917592fd626982e9137a2fd45924aeb90aa214c5754c0f92ae30da544c7bb18b52ee61b48bb894bf24145764b098cb60fec58c8a5f161126664cc8979046a00445448b1898af01d44b68b0b10de148462b8a6e94ab18cc3cb4c49906a291442b88531501291626982e9137a29145ca899d13623122515c4e514553146589897b18a12bae2f18aea98c720a46318a5492c3134c17489bd148a26e44d88be897eb296c44787e70f761ef43f58be3152a0f740c34aed8e762bb251cc8251471265e5ec899711093046472823b12e527e60d58a48936b280c4e389f30c7e284c4da87f9112e27e44aa49b58fc2280c4e389f30c7e2ac2664c939105212841fe8cc9110928ce0068b77104e28ca664c997152532466488a03138e27cc42f88b305d2284c66489b5182222145278bf51156221c3f08961181d2fd650189c7142632446088885149e33244da885f11660ba44f98bf518c2280c42f88b305d226f46648c91136a26746178825194e27fc1b98a0b1135318644387e1181d268658889a114d1304666489b5185e3244501885f11660ba460888271156221c25783bb12d627fc4f0890314d2003451f84e50f19304666489b5185e3244501885f11660ba44ce890314d2003451f8995152230444ce89bd155627fc1b9889b05723182608c887095e27fc03a8825161525ae4138a0310be215442b807512da2c2c437852112d62cb462bc9710c5e2c42630ca97162e213463049b5985e33246488a03138e26d44428b3990be22cc17489bd138e207c42b8853167220a45e0888709fe25fc5908ba5135e27f4223816b18ae27cc3ee886f14de25641d988db17623044006893b16ee310262bc67d038e28146588bb105fe326a59cc9c71426293c42f88b305d226f440f885510ae2e544ce816b088e27f44d78ba5164225fc27f86fd110e27fc23e8b39163208d40bb8a0512e22ec41b28b109783215c429886d0cfa071c2bc8a05136e2ec42d88b18967327cc3ee884d10d629bc4ac83b311b62ec459b851f1276178462e49b5999230bc6488a03120629a40068b77132a271442f88b305d226f440f8b95133a05ac22389fd135e2e94590897f0c2213fc37e889b110e27fc15c89b4938b215c42989f11276217c45982e9138e27cc40f8829138a0bfc372867d110e25643ee84ff182225fc46f8b39164131fe52389ae936b11f458b49c59052215c429886d0cfa15e44db8b1903ae29bc48982ff13892fd64de8893103e2e545fa89b4983f1f8450189c713e618fc509885f12aa2cb41708913157e1f745e64cd5947e2c1a617cc2f1406335444387e11922271c5098c8913e6217c45982e9183e31fc60f8cc9140633544438c2f104a1f8464889c7142632244f986d710ae214c4818a69001a28145bb8bc10fc2280c4e38a13191224e453e88970ff232a25e0cabb127605d43ee8ca898ff22146078961904a224c40f893900d2128432e8ab915262c944f0816b088e28ac4fe825312c131964ff89e0983f33245018cd5110e30bc3f08c91138e284c644885f11660ba44de89f31126207c5ca816b088e27f44d78ba5183e280c42f88b305d226f46648b9502d6111c4fe89af102a267466a8887185e1f8464889c7142632244f9863f0dae240c534800d0a3e1df454889691162319456d8c7f127a12644ff895500ea2f0260fc885181e26d603489b5168a09944b78a98978318bc5334a7d800e280c4e389f30c7e284c42f8955165a0b8448987d712822b72617ca0319aa221c3f08c91138e284c64489f3185e29f46648a0319aa221c6178c91138e284c64489f30dae215c429890314d2003428f877d16ee274c5e08a03138e27cc2a2881f183e2c940b5844713fa26bc5d28b2118ce25fa5e0cabb127627c253ec885181e324450189c713e6151442f88b305d2207c49c865d15722a4c592816b088e27f44d78ba5102a2c84618897e95df22c45744ab99052216442986e519620dec4d94c1f905224e44cb8c911406271c4f986d710be22cc1748a5b152602ac35d80c5183e2ae45cb88e5127a2f4457782ff0cd629ba66accc919aa280c42f88b305d226f44558b9502d6207c22389fd135e2e944ce8c91138e27cc36b8a13104a205453e8a0310be22cc17489bd199233544558b9502d6111c4fe89af102a20944ce8a5b1922271c4f986d71426240c5438a69116227a428f828d18ca2f0449d8ad117a225644748c5694fb221453e8893127201a42508b451136094c5154a7d94fa24ec658811f149e2b6c0fe8aab13fd335e4358958936b26744de8069094219745a2889b152624041298a14949f1d7435e8a4e98af178454948ab90da22ac4b685790412315a66accc91406271c42b8853185e21b44148cd5199230bc414886d10ae214c4818a69001a2ddc33e4cd5910a) (ReplayFast.packedGroup 6 0x26bc6078ad511fe30ca56ac9cf0fc62ada3e6c829106a1b5c2a28c9118ee224c4ae881f174a273447f8a69001a147c3e68bd112761b945ec8ad50a8a1b3c5548c19188d2b564b08a2312722b543e88aa8986721b44148a69143600345378b7705fe30ca3e6c8351922224c47488e517b22d1406287cc9937324463b897f0fbe1e9c40a88c3135a27bc449895d103e326c2a284f50a7a1d4c5b683bf13e6275c6228b5516d62d2403989af139a1edc4ec897f1922325c00689950a3e037c3d38815166a20d446189ad13de32445ab8951100a126456d8a2715a224ec0308bcf13c52cd64b08401152e2c5c43581d714dd27664e787fb18aa20145258c791499326e3ef8ab698f314dc4ea4c5587860b8455f4bcf87fa2f625abc7b70f6a2d5c5aa84c70ffa293418289d507ba07f40c3869d0d0e2b0256dc4a10d7a2b6a526c4c70ffa067a544c835151120564178815149a324442b885318ee25fc5e78c55173e217c4e38c59135e20a463c8c55173e271c4f98c9b179d31e6443812104da258452a89f1038e2bf44728c791272276252ac93b05fe1b944ac8bd9191b1fe461e4c55979e324463b897f102a230c4d68c55179e33146468c9118ee25fc40a88c3135a048452a89cf181e26ba52ac5451126257440f8a55139931564f98c549447215442989cb15ce08bc5114c8d99362f3e6488c7712fe2054449895d103e29143d38bcf173e271c62c89af139a2cd46464815905e3244449895d103e31dc4bf87df102a26dc57a88290b4a31aa40acb9f138e31644f989af0a8a30c44e649b795ea324463b897f149a224c4ae881f136e324463b897f118626b44f7889312ba207c40a89f3188a26bc4e68bdb1476273c29e87e30ff62dac55e87f1157d26de5cf8c59135e2e944e687a7138e27cc2a2885f136e221c3f18ab695eb324463b897f1126257440f8a450f4e2bd46488c7712fe29143d387df149a230c4d689ef1126257440f8aaf077e27cc4eb8c45135e27345768c1d139e14f43fd8b6b0e962afa57acb9f138e31644f989af0a8a30744e64a4d905e2932667c675030d293646189ad192231dc4bf8a4d199e2bd45268ccf1936324463b897f118626b4449895d103e331c6488c7712fe29346678c9b1612258441a854510aa215c3dc888f14b62c940b5844714aa33145cf89c7110e01dc6008cc305fe29bc4ac83b30c5e141c5d88885001a1df44818a9116e22a0c52c8b11127a176443d83fb0f2e2ccc6464cc39052215c4298cc313e1331e4e689af18b2303c5cf89cf0242331257ac9f3138e2e7c62accc517b63152599c0df0f6e1ed453689a90f4a061c1508b330b7e2644492882b0e762f7a662c82910ae214c6624a55992231dc4bf87a719192c26414885710a606b41368887198a2e7a64dcc911126257440f8c9b192231dc584897e993727344d78c5917b62e7a584c82917821e9c2a28c8c999f29346488c7712fe224c4ae881f199e324463b897f118626b44f7889312ba207c5ed8815077e27cc4eb8c45139e26bc4e688290b4a28ec3a98047171231ac5848c9b12c1333e5cf885f138e31644f989af0a8a2e944e689b7110e1f8c6184c298a0e25624dbc8ff1052324442b885310da29a40068b77132a19f454b89b70a8a32444498c29168a2aa454c891906fe00346008b771522333a4dbc40112c1326e2d288290f7e215c4298cb11972071c1c685dd144e21bc283895096131e9c2d28829103e26bc5d28835112632c41bd8b09168a2394668ccd1153120562a288c3135a2f6c6488c7712fe20a42d28a3b102a26bc60789cf0fc631ac3d38ab698d732446618c489477324463b897f18ea26bc6334bdb9052169465881c717b529366488c7712fe224c4ae881f148a1e9c5268bcf173e271c62c89f3135e151464689cc949b324463b897f0fbe29143d388c3135a27bc449895d103e2abc1df89f313ae31144e389af173e2e944e688350f7e1edc60e80df09ea14f43a98047149a2d545b58b49169a2e2457689cf0ff62edc4ea8537133e250413a8a27120629a43be88b5147608ec1c68531168a25846358bd8979f324463b897f148a048446189ad13de2f3c6488c7712fe29140d68961118626b4449895d103e326c2a28c91148a31dc4bf80d1106a300464887df148a1e9c4db89191605326e4eb8c45135e326c5d289cd008e20d45c48a54979f2f3c59a89ce979f324452288c3135a224c4ae881f0f4e04844e78957186e26bc64689cc966b15144f94a3b9206324441a888f14b62c940b5844714da26a451d8add122629bc069866b13221e5c2df814900ba2cd25dbc19f089a202c0fa8bb695db25fc6488a450f4e30740238b89106a207c4d78ba511262bb46488a450f4e30740238b8b17121d4c5a48a4d09ea037c41a8893151e2f3c5848b4511ca2a6457a800d0a3e30044ca8cc717a12bb64b08a5594aa24045764a5599422d1449c83ad14a9331e23e8cc69613324442c885318d62f644d989390342295652a8a56979f0dec50288ff14d131ae3db87b50d9e22ec2d98b4f18d6061a57ac8351922239457a893902f6097c5ec8bcf0f2d2bd64808a990efa22c457a891d140a0e6428f896916ae1edc3da8c9110b2214c58489b315f22f6449e88bd166a061c0408c6096132a643be88b112022bd448e8a050732147c4b487b70f6a)))) (q (q (q (ReplayFast.packedGroup 6 0x214c51f8b7715222c2c33e885b163530ce03c8a6e9093324452288271532003451f89e518cd2c6e03a87dd190e17144cf47cf99222f045224c5398a6230c4d68c910f9e118c18c89611636324462987cf08c6205441288c3135a224c4ae881f1092273c4ab8c37135e2e944e68c33001a28fc5fa878c963727cc58d89ce9093324462987cf081e321c40a8825194d1f3e40a882518a6230c4d68c9110ae214c3e78815104a314c64888c3135a21244d78c59181e2e7c4788a0b139e19a46438ad5001a28fc03a8b0a909320544128c531922224c4ae881f174a27344248c91102a230c4d6889302ce15a46438c83102a20946534c83939e320c5a28cc106f6281464b484992c221240068a3f09ca1e32424c8ff14d11f3e4f989c7173e23c43e78849139e19a447f8c8714d2219c0068a050b4a2ddc1cc8c508f7b20d43de8c5a91e3324446189ad12c2059c2b48c87139e320c47847cf9532094c4be4c83904a2a640068a3f1829314e40a88c3135a27bc449895d103e314c62289af139a209464187cf15c6003451f84e50f191f3e449881f118626b44f78c45135e2e943e78b450f6e1ed44f989d7192225843748b6f1126207c46189ad13de31144d78ba50f9e2d1464889610dd21ed43db8815104a0efc59a800d147e26545858209196e2c5c58c8a2712821f744358bd512a200fc26388db0eba236259ac8ff14d12b8e47f8a689637282c40a47cf902a209454c800d147e17ec3c64b6f939e1cdc5ea860705c62e2c3e88b6f0b761f3a5eacac715960f7441dc5f5030d23b6480882506ca06ac5ff8b0691e71be45564c8398a627cc4e38b9f190620544128a99001a28fc2fd878c9907212440a885110c623fc534800d0a3e0a345028b61073223ac4ed8c8290cf2094534800d147e2c2c5028399051a2d843be8b7515062dc428f885110ce218c641836507f6082447988ed17a207fc5378a23071a0eb4013882b131e2a345df4c83904a28fc585827300ea2e145e9887110f707fc5dc484993e6271c5cf8815141623c6478800d132a209451f8b0b04122c644358a6f10920d941fd8a0507321df45b9828d0a3e214440e8863196e23fc43d8c83107602e40138bd51636263c47c807915c521ee5378a8316e2214440e886315e62b5c57b883b17aa05c443d88f910562cd2641cb1317a228de0b888e916352cd64928ae290e721cc3fd863f0fc21d2c55f4c5398a6205464888c3135a2cd460789cf104a18fc64887e115aa003451f8a910f1a216c51b84e512c12cd659a889312ba207c4d789cd102a209464b881f135e2e9440a800d147e27943c68c911126319c6414ccd90ae214c17f886f0bb927e647d89f897eb32445fa8892986723fc5344bf58bf6320e2728b4519062582629cb35102a314c5fa8a3318662ec447783b319992fd66488825194e321c41a8bf502d6111c4fe4ccd999a318a61cca5711a60a2c61c8ad898a73244449895d103e26bc5d289cd141625846418b4512022282641c6e919052b5647f8a6897732bcc5dc8b1290b7215442b89430a6e321c03a8b10966b324446189ad166a26bc62c8c0f173e216c6488b35135e31645cf8815104a20d46478ca718022fd40b5844713f9216e4e787fb1922205441288350c7e1f8442d800d147e2794585807507f6300429b899f128223fc5d4485b904a2ec453483b306ca23bc5378b0b03fe2f443bf4bf58b2a0d2c6488bf514162582478c825176229a41d9836511e229bc585886b03fe28fc5e54b359126257440f8ba5166a27324cbc939102a209441a8c91060e16cc4cb4b35966a324440a8825106a18fc46189ad192e003428f8a3f13ca216c4b48c91102a20944498ad5102a20946334ad5968a33044b084e50f19216e4e787fb0fc22c2c03a83fb180214dc4cf894111fe2ea259acc91102a209441a8893192e003428f8a3f13ca282c4b08b35102a20944b488931982319c5a24b35938e2e7c59a882518cd2cd65a28c83127216cc56b8bd89937022c2a880f31581330641a8c91190624e418385b3110a33045ec4c678bf622741fd8b06902b20bc648881518ce31dc4bf84ff0d6a326c2a2881518ce324463b897f0d6a1f7c37e8c870c22258452284ff127e230c4d6889312ba207c42a885710a620d44148b35139e255c61b885b111e26bc0b58a5b139a111c56a800d0efa2ddc5488b711506314c33e893b05fe1b943ee8a6f12b22f641d9862f187a2c4452c875d097a0fec2ec887b110a1e5c5208903103e224c4ae89af1666273256ac8ff1449326e46189ad13e62cd44e74c67905e20546488c7712fe319c6488c7712fe205446189ad13de224c4ae881f19362b5464d8c9118ee25fc3e6881495ab27cc4eb8c45135e273456a89cf0fc61fec62384f50a7a2dac3e88abd0fe22afa633cc91148a230c4d689ef1126207c42b8853106a20a4633889312ba207c2a28c710a8a1f7c6184c71939a1f7c55b8c91135e2a243cf87a5030e10745544c67877e27cc4eb8c45135e2e9463384f50a7a2cd44e787d118e220d449d82ff0dca25445ec87f916d931c64f881c715fa23a44728bd918e203145a24b35992229144148bc093b314f45b5874b157d319e4d78c6697cb2f7c5f247d187861f425b6c8df11b11f4615a8804988f1f8c6184ad591fe30ca3e6c5450f4e324446189ad0f9a) (ReplayFast.packedGroup 6 0x32765028c9d19612bfe2ca869d166206d456047b1902a224c4ae881f174a273459083f712fd327e6268893103e327c3d88c9f18ee25fc3d388c3135a2bfc4b08a23193e2bfc4b089010fa9288e5118c0f13de31644e78c450ff604841a587e510e6178c482873b15d228745754a238fbe1e9c40a889312ba207c4d789cd0b52288c5cf89c7110e27cc09085451319288e2f18a991446003257fcc9f18ee25fc3ef87a7118626b4449895d103e06b457f8c9f18ee25fc0d687df0f4e230c4d6885510ae2ffc4d789ef188a151455389190baa321c23e8b11023e281454c4bff993e31dc4bf81ad0f4e205446189ad1126257440f89cd17fe20d447285a90a8a1d4c02383bf13e62d245c58901138e29a45cf800d0a3e27bc4ca8969151e21644c18bd117b224e442686cf152e25045634c9f902a3134449881f1406217c4e388b313e60ba42a289bd193e1e9c3ef8935193e1f7c3d38a0310be22cc17489bd138e27cc2a2889312ba207c42a88531212327c3d38a03138e27cc053854510be22cc17481ad17fe31fc4d789fd088e05ac5928ca3140626bc4fe844702d62c943d389c713e615143ef81ad10be22cc174890114d228146378c52994726944808a6911ca003428f899512d2328c5328941186e2562484c9091406217c45982e9137a2054449895d103e272c3ef87a71406217c45982e9138e27cc2a2890114d228146378a5f13fa111c0b58b2513fe03442ea8aa694bf1e9c4f985451126257440f89af139a263406889ff14be27824e5c9a50b5227344d789fd088e24040b587d5137124264438cad19a6048444289a5047624244c689cd135e27f4223816b137229a400689cb0cc22b9a49acb45174a2e6c4d785a913fa2694223816b164a24d44dc8ca1071a22146568887131a03444ff8c6f140a23fc53449358f4e06b44c64c5393fe319e2ea8aa6993f280c42f88b305d226f4626876b103e25fc5908b47174a26bc4fe844702d6327c501881f12fe2c845d289af13fa111c0b58b2510be22cc1748cbb18ce0c640b389a513fe31bc5028a9898cf280c40f897f16422e944d789fd088e05ac65d8b25189a2e6c47288150f96271c4f980a710be22cc1748c6718a6319c501881f12fe2c845d289af13fa111c0b58cbb164a271c4f9834b10be22cc1748901126a211c0bd81ff129e2a4a629c9a5120229a4006851f132a25a4532895910d6314c54b8ad1128201843e78a92993f26e4501881f12fe2c845d289af13fa111c0b58c9f12021f5264fc88719a6327c4d24ca39406271c6518cd7152d1f56200873b13bd253e5ef895898cf280c40f897f16422e944d789fd088e05ac65d8b25189a2e6c42f88b305d2319c626897f16422e6c3db87b51406207c5d289af13fa111c0b58cbb164a296c42f88b305d224d449c817b04be2a4c4a78b9698cf2404534800d0a3e26546338b3d12d231343b588e5102a1f1c3e487b70f6a280c4e389f30b2a17b4509881d0faa1f4c3d587a917a22204444889712aa326c079879d02b9319e633847d13fd1ec65a28ba5173631d44d7487390e62e7a57fcaff0fbe1e9c40a88c3135a1ec43db85a9131a151427a853d0ea627cc5aa8b6b16922d344e787370ff627644cf8c79176d2bfe4e689af181e27bc4e78c450ff61cdc2a2863f133e0f045534c7f9406271c4f98545197631fc5ff4ad192d2280c4e389f30dae217c45982e914262b4457f88851526293c32e8ad299472cf44b488e5100e22245378bd103ae213458a4c378f9e2a4c0308afe8f9f1b3c1fe8ac698a724ec1c58aff1525319e4d288e5167a25a450189c713e6029c42f88b305d21eac5e8888912b221ac0308b151526250436783fd158d22264d28a03138e27cc4038a711112218242cc85910a602e40bd89b294cb280c4e389f30696217c45982e914e22f7c532888497ff224c4ae881f174a2734590897f0f4e1f7c4c64bdf8d9e1ff419b830491db240441285fb11da2f7c5248bff001a27946334815905e2052408c5370fc22e7c4e389f31426165431f84450e6e267c3eb87f9112e2554408880d158215b43f74bd58dd22f52648c225133d205640a8c9118a6291441388c3135a224c4ae881f0f9e30dc4e78ca318a620546488a45104e25f464887b9103e31d44d78ba518a6205452288270f9e230c4d68c37139e3314449885710a60eec39b8849168a23fc3748a69001a2ddc58d89f1093a2dac49d87d1157525f64be89609947273465189af133618fc39b8b1b001a2b8a651c96112fb13944be8ae2957712a455d4c3798a620546488a45104e3314449895d103e27cc4ab8c3703161b5c4d789cd19462584571800d147e13943c64ca3906a32444478a5b164a05ac22387b70f6a207c4d78ba5104e29b44d4889319462d143748c3914ae26444c9891d0c6623fc57181b10f2e00343be8b77150633346198924994720d44138c9111ca2a64006851f147e2f44585893b0dca01d45ec8c8707fa0dcc6514cc5992220546298a45104e224c4ae881f198a2e7c4a989c7189e316452d89af164a27340b5844717ea1edc3da881f135e2e944f9818b106a20546488a45104e29b44d4889310922d1447f8ae3132e00343be8c3914ae2ddc5418991132624743198ccd03622494619879697eb2584571800d147e13943c64b1b8fc23244522882710ae)) (q (ReplayFast.packedGroup 6 0x256452a8bc1148929564438a550ff2141c4428ae9173e271c4f9863f0fbe09b439b874b133d2ba64b084cb0e762ba2637cb9b139a2d144d788e518b2303c63788e5148a20a42d28bc316ee3122637cb9f120231bc3728bd9144a1df45b888b111ea29144148bc091eb273c47a881504ce266c0538a890f7a1cdc1fe8ac715960a3c41d48f591ea258257fc219154d31be4148bd10a3e2892646c8e5105216946684a7d85fe2f4255cc90111ca20a4501885f11660ba44e389b5110a132c54c8ab90a3e28145498bd114fa24ec17f8c8d112d1f5640a8a0310be22cc17489bd193e224c40f899d172a05ac22389fd135e2e945908b4512fe1f7c2d489a5120229a43be88b10faa20542d489a51406271c4808a69001a2a44502851f11ca1f1c4f9854510be22cc1748c6f102a1f143e387cb0f6e1ed42a2821915fe2a9c3d2818698df27fc637888704da2a9c3d58bd103fe29bc317867914b11f5644d85e30e762ba264fc815118626b464f87d50f6226bc4f78c450a8a20d43df882912ce1f543d889af140627f4223816b164a217c45982e9137a230c4d689ef188a151464f8815189a20a45ed8a03102a1f1405e8c3513492f6e5cd8b2112fe1a9c3d389a50b4a30d45ed87ad110e1f8c090892d154e26e43d08799030e2e1c6158c7292cf31dc62c8c0f0f7a2a244bf86a70f4e2e7c2d28bdb139e1f8c0908aa712ce32c40e38ccf102a1e9c4d788c3135a27bc62285450fc6048455380a70e6e309c0c388ff0f362cbc0188aca999f25845c38b13199a0b6c5378bd90cf230ac6678c86986b26bc4e38bdb110e169441489fd088e05ac592885f11660ba44de88c3135a27bc622818b186a2e1c49c82db071a2a4c44288bb11ae2c0261ac9b90ad224b64d789fd088e05ac592885f11660ba446189ad13de3114053891f125a23fc534800d0a3e27945bc8bd111c623a45d58a93128232fe2d98cbe8fab327c62688c3135a224c4ae881f0faa31dc4bf8c350faa31dc4bf8c9f189a224c4ae881f192a27a464f87d51126207c63a88290b4a26bc5d28b45120223945e8851f14d127a65cd89cd168a26bc46189ad13de31140538545181e273c09087e30f4e20d43de8a89105216944728bc513d221645ec897312c21b3c39b8aa718322acc3cd8186986b30d43d388151126207c2d48b9f138e313c4f98a5b0a8a2c940b5844713fa26bc5d28b4511ca24044d088870fc604844c64c35973627345a289af18b2303c5cf8901106a20a44728c35105229a4006851f132a2f4417f8a3114dd30d64e78c3517a21b945ec881504ce26bc46189ad13de31140538ccb0e6e1f3a665c961120228943be88b116e223d2608c00f183123d64808c4d11261cec5f24c358a3e2a624d0c82914d2003428f899517a20bfc5188a6e965f26bc46189ad13de311431f854502421f8c3fd87a710aa215c39b8aa7165e267c48c8187128619d44d08c8692e716944148972992b31344498c95186a31d44d74c95973632545a247d5993e205462688931406271c50989f30c7e1f5447a8c9f189a224c60887d51406327c5ed888702421f8c3d389c713e615144c64c1197362d1441485a511ca2f4428f8a9891eb269413385a917362d1447a88e510522a64006851f132a2f4417f8a3114dd23d644387fb0fc6322455f87f1157925ce49f85e311ca25ca64ac8e519291f56501885f11660ba44e38a13193e2054626876b103e25fc5908b47174a2e6c4d787b50f6e1f2c3e389fd088e23940b58b250faa280c40f897f16422e944d789fd088e05ac5928c9f1052239442f88b305d2271c4f9893f192a16944438bc515fa27a40e38859152633344ac88f5182222123eac9a512021f54501881f12fe2c845d289af13fa111c0b58b251052217c45982e9137a271c4f981e70b2a2054626876b103a21b4534800d0a3e26545e88ccb05fe1b9454b8b1914de256454989430b1a1ff453888df13fe30f4442840f15822a7c30d82b90b16281c4dc88bd11011f5644387fb19121f5449d82ff0dca30f454947d590522f4428f8a6891031a744404c9f902a230c4d68c9f0f6226bc3ea8c9f0f6226bc40a8a0310be271c45982e9137a27f4223816b18be1a9c4d28c23140620544e386a7134a1f7c3d389fd088e05ac5928a5b10be22cc17489bd13e6062c2a28ca11406217c45982e910aa215c48c85d513fe31bc23e8b1118fa3272650caa7035a03444dc89ff194231bc49c82db075a0e345028a93172e221453488bb11ae23ec580877b13d5308e65d8887137232b4442838d1941317e5018c9f0f6226bc4fe844702d6217c45982e9137a271c40a8c4d12fe2c845cd80bd134a317c50189af102a02f44d287c50f8e1f2c3db87b513fa111c0b58b2510be22cc17489bd138e27cc0c58c231406271c4f9885f11660ba44d789fd088e05ac5928c4d0ed620743f28a0310be22cc17489c713e631343b5881d0f561ea44408c9d14451f96613888111fe29a45028a22984726e4650893905b60e3454988851176235c5804c5f9976221c4dc8cad18be32823eacc0f18ee27bc62c897f188a1a9c3d387df0a8a2e7c41a87bd151223fc534800d13ca26543ea89611846100458b865b1751308e4e7812114522a9c0c385d51856321c5ec82db18451f562a287a7035a309c5148186944731bc4ff816715fd) (ReplayFast.packedGroup 6 0x27f44d78bf3120a303417489270f4a1f7c5928a5b13562ff431f81e70a8a255c3dc87b3180a27bc53b8845107e210448f89bd17de26e45818aff13fe2d6c4e7826d154e0f043d8885111051ec639f84270f622bf45494b038fbe296c4d58c0516062adc2ea89ff04da273c4368874981b29d45928a5b12ae26ac602883f10860ba44de8c0d0f561f645b28a7710822fba5b2c9b9043209b44ff8b65139d1f661748b25181a1f644de8aef13720ba43f387eb14b626ac5fe8595083a2f944ff87df0c7e255c6028b5b139e1cdc3a5899e97e71e2c44e85fb17e52d964368c7b046a242c5b24aef94ee21045f74c0d883a1f7c5928a5b13562ff42a28957180a20fc42189bd14522c0c1338c0d15de26e4136884e97cb1a74551484f939e21b42d2890b11ca20a44274aef8e76178c5774b5b90da21d643a8b8e97df2fbc3dc891f18921cec14b89e516b618245f248838e6e1f5c441861b14d21fa43be8a9311ce245447c4bdd97ba20e441b878f164a296c26982e9137a270422388e3121e1e4257fc7df15fd2f763c78b2514b6134c17489bd17ba223a542c78f18de2a143c78b251312296a610cc210851264e4c8899310572d6c50b882a950b20d45428b2514b622a422384d305d2223c4f38a7513fa26bc48d8a2d0f151f56485883f108621bc3ea8b8511ee2f2a516c8271152111c5928a5b129a26ac5fe818b135221044de88ff145a32a45b889b913222bf4469828b152627d62d988e0950b20d45928a5b09a6223c454844713fa26bc53b8bf905d2246c3c58827164a296c4d58bfd03ce21044de88ff15fa2a4c5428a2d13712a162d987e89953209c256811b19522c2a4fcc9f9150a2a323c5c81b105e1e2a48dc91b11fe2de40068a6896f321044f289bf16f12e864fa8ba095df20a42d288e515de2f124c4c4d305d226f45ee888f106e20e43c8890f11c62704223490f921e1e544c44bdd97ba26bc4fe89c1088d27d61df8803100227d44388b9891c720d444787b913fa26bc5f8cbf112b92f9e3be8a4896f321044f28b7911c62f9a4dfc8ff137d32a60a7896f17611e3e4f6882f0f1e32a455c8c8b14a6262c53b895d189a2c7c6378829108220d44c3888f123e26144d48b9d045a04e452e8bc111fe28b45b88afd17d222344e1876d0b66238418f85f516b129766378a53130e20d44478a7712ba31344c58b1f10321e4452e8a7712ba26144d48b9d07ee04e4116891f11fe2dc457e888d138616fc3b688bb19920c7c5a88b590fea2242570c8d305162b824dfc9bf17cd1e3e4178ca91572322c3c74bad975a26fe1178ba8971323e45e24b39927216cc56b89c28f1f29dc3c7895d10321e4441a8987111e247c4c58c6f130a26a45ce8b391052242c45c898714f2301441f8843123e20d448d87df0f4a037c1fb8b030a8a011c1df8b89199222344f781ab11f626fc46b8a27182e2cfc4378b4315a6304a4dfc8fb108a2104586891d151a285c14689be967329745e08b390f921f145b8888d183e2fa445c88ff15fa270c2d98a35063e11ac5a88b8d0fe52ce66378987106a223c59c8829108228b259ccbe914ee25744c289a9173a22e448f8b71111a0f642df8cc9063e11ac5a88b8d11fe1fca57ec8e90f96289260fc829108228b25e0c91f11a62dc444647f3805622443fa87f3144a147c5f58bc1138528b647f84e514592dc64228841035623ec4fc877d16e22a0c415ca8b151a021c4154ad3942e0a345d94ca994a6262c40c8ba3121e1e42664c8d307b22c325e0c5b3051e2b225f5c82911d21b945e84ab99572227a604c8270f1931363da8c4c99ab3354006489f93da227c53b8c091689227e5f5889e957331bc5a389ed14a6262c40c8ba3121e1e425a3c90111ca1f2c51247d590520bfc437884f909e2f1a3e5c829108a20fc421886510a2003428f877d170a2f445a0886f10f21b9456147b1917a1ec2645cb2113da3022626c98513522e725d1c95d17d72fac5d14c498e762f9a3d8c28f169d2bfe2ea8afe933324144cc490f921e26224c3c987129931be26982e9137a26745ca8a5b106a223c4a689a913da26125fccbef0f722fe264fc815193e31bc3d889af189231bc41a88b305d226f43d889af193e2054626885710a627f4223816b172a20a4645883511660ba44de89fd088e05ac5ca8829102a215c42980bd134a32740e38a8099172e6c590897f0d4e269464e81c71501312663b8a4518b225fc41486a7173e32740e38c4898df327c6378a0310be22cc17489bd138e284c64f8815189a224c4ae881f1916280c42f88b305d226f44e38a13193e2054626876b103e1f2c3ea8b470faa20a464f885710a632740e38a80968f26942d4897f16422d1c5d288e5135e27f4223816b164a2ae464f882917812ae64438c891572280c4e38a1319121f8441489f30dae217c45982e90776332465489b515a61fe4442893b112e2bf460f4ab993722ae454c8b39001a22145bb89c499172e6c4e68b21168a26bc4bf88e5191627f43ef89a5088e099c0b58b95105229f4501885f11660ba44de89af13fa111c0b58b9510522f0253ec887191232a454c87f90a3e29f44ac4c6f98ee25fc5228c4d118626b4449895d103e20d463788151126207c63a85a9135e2e945a28a45191a2e7c4e3890111ca20a441a8a990a3e1df45e888b105fe))) (q (q (ReplayFast.packedGroup 6 0x5ac59288b305d226f45ca896b115627fc4438537180226e4272866113bd30063db89af13de31142ca87a30f4217142228aa094c720bc64f4b9b829e20943c649cf904a1e324dacb25140622cc17489bd172a26d44558886906b2b2c56385f513570f743dac7b70f6a061a4ddc9bb13552f6641a8bd8935b273c4d649d793ae26b25f6cbed17352cae41a8b2a965b20d45964877906a21da5a1c83516851e5e41a879693df27bc4d6488f906a223a459c83511651ed6449881f0f6a2fc23dbc893103e1edc5f8485d90ba111a4dac83511660ba44b589b50b8a27fa640c84b190130964498b45103e3092425c8151126207c05e8bf097d311a411988ca8faf1cdc3eb485f88d225523ebc4af09de1f5a4d1c7e10a0e2ac2616cc2d12fd2ece47f89a31765313e47f89a5173e313c4a9885f14b628845f4884b193e2094531899d1156221c2e28c0100ea2c2c0a7896f1449298e42f81670ad2300465388869097254c5108be9189e31dc47f811b1492003451f89951522212c6278a5b10be06b410c826d133a300463d8886909725fc2568b0b104e291442585691556221a510c8ff105e327c27288250f1a053c4b78a68939323fc5e8851f144926b64d589ad18de27245064bed8b8226bc5f68a63144126ae4d58a5b164a29e44d8898698ef31dc63749f7938e207c4fb8c6f89a60ba4637898914ee1e2c52b894d0f862fe425689050bf628f23e1c94d0f86300c5fe863f0b2a301445289b1164a255c3f587e71082210c4de88ff12be209c521495f92be26e4256811b12ea31b40068a7516fa2a5422989ff08fa273c3f08bfa900719e4589494d91da26f441288a9088e27f44d787c318062ff42ca818b180a27bc45289b1164a25344d4880310021fac3f3884110862fdc5b8899111a6258c47f89b918da29d41458a9513ea27fc5498075113223a44858845107e018448b8b88913325444aa8a25076618bc4d14a5794ae27b45928a5b106a223a61fc7fd187d295e3c58a57104a261444c48c5918a22e4570879092c720944b14a57905e295a49ec939127a2bda603c1670d3a2b2a4afc8ff137e257c4ba4c4b904e1e3252bca57113e20d46254aa58e32084c5524a5794ae1e2c4c48c6f106a223c52d8b2513da2094420896317d229dc4ae8c0714ee25746268a5318da14fc116813909b22dc444685bf0eda22443fa8b30980f2e744c289a894af1e2c4c48c6f106a223c52d8b2513da20d444788251082258c5f48a7712ba29e4504898513522e746268b71111a0f64469882511fe294c53b8a570dd22ce46034a5794ae0f6423588b70a7e08b43b685f51721295e52b8a35181622fc45d8c07138602e45e8851f14d1258e47f84e5137e258c4bc836517cd290e256811b1616053c4b78a428f17262463784d30f1620bc40c478b9152111c4fe89af0f160ba464588e50f4e1f0c6018bfd0a8a22944d88953108226f451489010f86300c5fe834b114a26c45928841137a30445498a1515fa26e41ee81ad17c528a653a8a290d6a06b4603891f1371322e5bc88ff001a29a23c8c7b50f6e14fa40cc819131229dc4ae88170f22206c6378835111e296c59289ed1916294c62687930a7e263463485450f4e28a40d68be910822a6400689e5137d247e2f1891f0e76248a4c6cc6f1312205c3c8881b106a223c52d8b2519161e4c40c89ed14a629dc4ae8c4d0a7e31a448088e514ee25744c289a9173a29e450487a71216211441f884310ca1f7c4c6890114ee25744c289a9173a05b453c8c05141227bc3d38a53108a20fc420886509ea1d4c0238b4917162d1c5aa83bf0f4e20d4447888b1202239441a888f1216201c4fd8a99001a147c4f28b411752312448b894117d2270c0d6898a9117222c4a88a85001a147c50289e516fe2cec4b4839918922fa448881ad17be270c05c817b136620b457c4b55980e1ad45aa884510822474005888d035627e25aac5a916aa23cc4028a85149a00344ea89e5155a31240408c6117d126364c68a41035a301c5f485e3130523ce24c88f2905b05c4416498b8d9e0d9c5634c6993122de447f800d14d1206640c8b2514b620d44474819905e262440c88170f22206c634898913da227c4c5883518de1f7c4478a7712ba21043d485451822270c50a8be917ba2e744c289a88f5323943ef87a914f229dc4ae8841141226144d48b9d179a29e460289ef13e60efc48088e512161f7c3d48845107e210429e8753008e2da45a488bd1716270c50a8be907ba06b45a788cf119a23245138b6b0f5223043fd873719221f6a513c9cf14d2003428f89e516822ea453089171282289c4a88ab310161fd45724bcd97ba29045f48c070e76178c49149a39346114a5b3c90b108a20fc48b806116ce2f3250ac90118921cec4f286091429260e4c18a69107a07fc05c800d0a3e1df45c28b4110f22b0a4c5cb47131120664c4891f11fe2de40068a6898d3322c3c94ba187ba1ea445c8c27169e2e841318307158d2c7619b8b1c97af28146348bd69313262452d8b251032262c3c88ba3121d202e3fe880b060922de45c87a9116d2ab604581fd155922f63d4800f117a2d3a633c7df01a2319a5d1c9ed174522de1ee88b697bb1e9c0d6898c950b2404512478f9052003451f878c98df31bc3c78a8517ba20d45928a5b1152111c42084d3111e) (ReplayFast.packedGroup 6 0x1f843d189ef1126207c4eb8c45111e26bc5d28b451672327464c811f001a216c51f899f182a01946438b8b180e26ac5634c57905e327c4768c80996320bc64f8b9b12de32624b2c82f193e1e8c5108a0310aa214c4a0873712c213944b248ef905e327c3d18a2114062154429886311de26ec658882f193e1e8c42a885708c612bc62b8c86996332c44a0873712c2139454e878c9963288443188ef137627bc6588a211406334c5ec886311de26ec5f680a7105e327c5018c770f6e205440e884b010626bc544896312c22b2c563828f0bea2c7a5f6cbed18e932c662289af19022fb641788ed193d31d6417889319022d144d78c7517d92f1e3d18bc712de3262477c7a30b4a27242d288ef038e1e8c65848ef9442280c4748bd9117e20bc64f88ef09ca258439b8c090f4627bc449881f10ae214c5408ccd0ad21b3c5378809191226bc5d2894b168a32fc303826316a620145a58b1c991320bc4498c4518ea029c5f68cbf168923be4178c9f0b4a1e8c3c6877f029e2f444b788ef144930262d2882f193e1e8c4728bd10bf61dfc6044cd38f461b9447489c88f1f20bc64f8c810bf61e3c64c4a21938e284c504863f11d622cc17489bd10ae1f845108cd3121620bc3d18c9f19121e8c510885710a625ac3d18a2110ae214c55f8a81193a071a55fcabf144222cc17489bd105e327c3d1890b141218fc51f896311361cdc42e88b305d21714625485d947e1f8447588b305d2217458589ff04e614dc5c287dd133d2afe0068c9892d726745408c9d038d32264d28c89102205ac5928b9512d627fc29b84af14962afc4ac87dd05fe25b41398c20902320bc64f844713fa26bc4768c80989721744ff4c819126207c6404cd3944229146698a63103e31644d78ba51442224c4768b451096312c522882710ae214c51f8b77182a2a046438c4f1021312e0068c9899a7258466988ff023629240068a3f14c613946254cd392c6327a510c9c71412029c449881f1442334c62c89af174a298c4838885106a28842318c4e906b23b45a2896312c21c24183883492c723fc41284e512c60ab41fd8cd51491241e5318a2119a6241c4b085691442334c4e38c59135e298c4838961103e2e943fd87e11426282431f8953128a20544498bf10f8e1f144768c99168a00344258c6d15221cdc40887b5133e29446438943036a255403a8a67166217641d18796920f241c33084e5175627940068c98944328843d189db138e251442888ff1932003428f877d16ea22d46568961145625043848a01110928ae65689610ad2271c64c800d152221443d187fb13b61f845098a090c7e25144758863133e29444a1853712aa28ac4388679160a299c1398b84995b271c64c877d116a2dd40068a3f0a3e23fc42887a30ff6276c3f08a090c7e2514656888514022504616894513b61e8c42888ff138e3264006851f0efa2dd445a8cad110a28044a08a91147e1fec3f08a13141218fc45982e9115622cc17486690ad2305463248ab9156267c52889e1128614dc4aa87bd13fd30b6616899f10ba14dc5154a0193ca23ac4318ba91836119c59f8b0510e2244c56f8a0115b9217660a8a62985b22cc17489bd024215a442e8c2c94571f8445982e913fe22ac4f047a3905e209464f4c678f4e319c64347bd90aa215c3de48ab94121cdc3fd863f0e96267a3dec6791261334e66989a48f6f20bc3db89af0f7a280c45588870f46327c5198c989157327c41288ab11fe01d4585814f12de2892455c8b305d21edc4d789fd088e05ac59289ff09de1edc4d78c9f104a22ac51588b305d227f4223816b164a27fc4de8c0113711e8e3db89af13fa111c0b588b305d226f45ca88ab193e209451587a3137122ae45982e9137a1edc4d789fd088e05ac4558a21137125963c68a9d92ca2a72455cc9f0f6e26bc3de8a0313fa111c0b58b2511660ba44de88ab193e1edc4d787bd1406271c4ef88851426225c52789a5059224e44f78c4505321e8c647888717d232aa44bc7b7135e1ef44fe844702d6225c4da48ab972a25ac45589ff110e14dc60047a3993e20943db89af0f7a27f4223816b164a27bc62285950f461e8445982e91976329c4ff81670d0e111455048978f6e26bc4f78c45053224e43de82c91196280c4fe844702d62c9452d89c7142622cc174809504662e5c4aa889714e230fc4d281a11525277e45982e9137a1edc4d787bd13fa111c0b58c9f13be26e4412885510ae29e46538cbb00ea2c2c290877f12e225dc5878b11199a21f45374a79993e29e445982e9137a1edc4d787bd140627f4223816b13be26e4483882512162c944e389ef188a0d2c3d1879f11d627fc0b387d7110e057c54387b7135e1ef45018c9f13be29e43eb888711660ba44fe844702d62c944ff89bd1372059c52d89c7142627bc622859506961e8c3d0879f0a6218146478bde950f26945438a6912f200345198ba9149a119c4ac886b17092f7e5498b9717be065444b8aa30dc225523ebc8b305d21edc4d787bd13fa111c0b58b2513fe26f44dc81671272296c4f78c450b2a029c3d187a10fae2694298860515262e5c367819515421fc455a47d791660ba43db89af0f7a280c4fe844702d62c944ff89bd1372271c50989ef188a18fc64487d693bf241c272866113bd29e648387b7135e1ef450189fd088e)) (q (ReplayFast.packedGroup 6 0x263c2d28ba712621c145df8bbb0bc623f44154c29851a2ec24e3c9f713e613640c58a77108a21045a2882b11ae0c1c44688c514691fe64fb888510ca221c3fc89c718511fe642887f9107e21a4420884310ca23fc5c1800d14922cac4378829167e14a42b08a6a94930ecc5244a8b908a21a442081ab15151fe644389f7110a27cc45382e9137a284c422886910821fe44ac887112aa2ac43fd8b9513da137c53988ff111a06ac5c181bf0a022a2a558c9f713e618fc5584a8b95162a340438bbc970723fc434884110ca27945c18a6b975226fc53547f993ee27cc31f87f88f27075c42f800d132a2c5a4a4c94112722522572c82f17392ade3d386b5156d29ce119829909b200ac46a8a73118e2b9242fc3b3176124ce41e8b3f0a3e2ec244fc949101a2b3a431c863113d20ce431883298df24cc63749ed90c627b2566c65d1599289643189f313ee20cc00688ff1449271e43889c71426217c442481b90361e4c4ad49c7938e31ba443cc6f10ca221c3f649c7938e1fb23dfc7bf19712c361fb8b0c96cf23a44358b668fab20a417f87d4925f208c4974887910e113a4e3c9c7089d2dae3fd85690d9e0c1439b87e105ae2dac3a5899e95af24fc56b48c58b7e231262ac7e118a92ac63f08ab094831f7c52047f98ff2268a637cc6f10c7218c475878f165a321c5318a21160e0fec139889d12161e8c472852917a62f42583cc8714c617ec596878f11d6218c48587a311ca2c1c4cc89a70efe119c5e94a2194422cb44438c0f135e315c5cf4bd383fe2f4c59f4a6394c62cb451089ad13e615144438a0318ee2914633897e94c7298c03a8c870bf6215442b8b9b139e2774290889d12e22f82643cb2d1442221c5018a631932003451f8c87165a303c4d78a21135a27cc449881f174a2d145228887140623fc40a8c99001a27943da8a21165a26b44ab88871406223c5488a0f14b62c940b5844714da26a40d8899107f6248460789af1932003451f896f1126207c5d28b4514c627cc5228b9b161613943d58961184e2c423dacbad12c231b43da8ba91282029c60385f305823292643cc870f463052588c7b505163292548c3fb0cb632640068a9110aa215c5884ca594422cb44d689f30e1a3292596ca63165a24144504b2d965a252c4d78c5913de3114053848b11fe282c64c8a47001a147c3be828d13ca26545488b3d116a2aac65e8a891406271c4fe844702d62c9452d882f183612841648aca983722140af8c1b175227ac32d82ad162a21ac43b8add0f1e23dc48a8861178d2b7656e8adf127219ac5b08a4506321edc4598baf172e263c3268195128e2b1449b83dd0f5a0fac0c34acb948a0c642228aca95132a2447f8bf913de31145228c6d0632029c3db8bd5030e2504386869d18362ea44e689ea92972cb45228a6d1352224c40f8ba5129632045a289a5173e223c50489c711fe282c64c8a5b014e25840068b2518da2794548816b0f6a111c5558c870e1a1a7448c8a451282057c60383071109246660d8ba91322273649089cc97f3224c5fc888f14b62c940b5844713f927361458b30983723f460d4cbd91660ba44ff8cbc965b3264006828d12de28145488b610d262aac59689cd088e05ac5928a5b11660ba44de8a0b1372291464c800d15222aac4ff816712de1a4c4ca8a3f11fe1edc44981d714362c5c426894102be2c2c48c8ac1111e1f9c3dd87eb13ae2fe45f28ba11652283463788c317262c9a5f2c59517ca061a596cb2d105e21ea560ca4502ce280c50480a70b2a1a1c2228ac1127a2b2a4e6cc990a3e0a345b0896f0d2600345488aab105e21ec5228a0b139a25846438167184a1df45b98995127e224c40f87bf0f4629bc4718b3903ae2c5c4a0815f146e27bc522893b0172270c3678cbf11763044303826311460efc5a98b4b163a254251bcbd1197228dc589487b90e221ea4e6c893103e280c50489c713fa26bc5d28b45105e062c40a8c99001a2a445558995147e282c49f88b305d2224c4ae881f139a1e8c3e28b0b04122c5c4a0815f110a235c58088d7102a1f14053818b148a22cc1748c6d060e1ed451a8c0711c222fc45780b9178d2c064f08b0111660ba46494b01960224e41058cb4948b1e3c51088b305d226f4449895d103e29144ce8b95140605ac50489c7110e111c0c589fd135e2e944178c9f139a1e8c40889a515362d145058c9d1932226c11a800d147e2c2c1048b1702be221418388d7146a324e45f88bb19262f1a54dc78f148a280c5108887120a2282608c1e7014e1edc60886cf15362b243d785f5030d291e45982e9137a26e4523478f8f1e23bc5198c988f1f303c4d7878f1442221c5018a81103e303c4d78ba5135a27cc0f38957111e23bc413889310ae214c43189bb1932003428f8a3f16ee1e344bd85fb09ca25645a289610b4a334c59c8bd117b222fc19b8a1095032884443885710a6218c5408c0f135e315a540c9bb19322a045bb800c98b3218c4dd89a518b1303e5108887135a280c60748ef905e327a510ca21140627bc3db882f193e23bc52289651962118c62b89af188a2a2405388ed12c631d45ea8960996328844b28a0311de29143fd87e1105e327c3d18cb109ca25842b48b8b0c7e267c29b885b1966321a5c5ca21140623bc522882f193e2e7c65884e512c215a42fd89650ff6) (q (ReplayFast.packedGroup 6 0x1eac489891510c233425b8c7fb13da26144d4882f178631bc53b8b7110c6302c462888c9037206c4128b8510f22f4445f88e516e2218c6058cc911191fee5e18c6f0ff227dc48187fb14d2147c45382e9137a2c945ca88290faa2fac3ee886d12b22a4c44382b50bc230f25e1cbc3109a284c3fc890314d2147c49d887917a223945bc4bc39786210c41f885112762e1450987f9120629a428f882f107a2bec5a14a1390a224ec41f8843142621343fc89030ff629a44b78693051a2d8449d8b8116fe27945bb8a3f10ca290c60a892f10f21efc5dc8531071a21c449489f114c22c12509c82517091fee3fc893b13ca29843fd87f91206284c534882f104a210c41f885112762e1443c896f0d260a345b08825127628fc43289db160a30544388bb88ff731bc3fd87f91276279453047fb910e1f843fd4a139276284c5bc4b438ff2240c534851f12de1a4c428883f10862d0c1d989330ff2240c534851f16860ecc4b78693140a24ec5be8b7b1082210c43288791792075c2298803104124ce499893b16fa2dec4208843162629ec33c882108a5284e3fc89f7120621444f9854514ee2574422883f14d2147c5098b231642206c3d387df105e2e7447280df16822a9c4898a4102422d0c6378887143608ec42688790f7d284e3fc893b13ca284c3fc890314d2281428f894513ee26a44c289ed164a1fe448188511276279445382e9137a211441f8841108621944ed88e51682244c48a895917922a4c5c283370f562dac5d689b89427298444347fb88c61fec4fb89f30c7e284c62a895510e2256415a8a4b0fe22af249dc00d0ff2240c53448c593ee27cc26c818b14ee25745ce88c519911fe63fc893b11ba31bc4fb8bb3130a27b44c08885114e0ba44de89f303fe16944ac8c3b17291fe63fc8399140a2bda3fccbb3114e0ba44de89f70ff22374637898513da2c944c08a1313e621fc45389f7176626144f68b2511ba31bc3fc8af316260da453f8939130222144f982990ffe13144ac88cb10d6250454b823517ae10aa43fc95510e229ec43f89591762003428f89951632310c4268c3f18b923765d9898513da229c17489bd11ba2e5464c88dd176626144f688a705d226f45ca87f910be00344ca8a30993332644fb8a1312aa1fe45d9898513da2c944c0888513e6229c17488a9088e00343be899518f627fc2d180f316ea2a944c84b7596ea2a0c47d8a8a9053214441f88430faa20a45c2800d10be2caa46ec8dd13ee1fe45d988a705d2284c4f9888514e225644388955121a26144f68b2513020a644548447108a20fc4808a990efa2a0c5ba88e515162d9c47c89911526234446a8719159923764fb87f91766229c1748a1313e62214538895910e225544c289ed164a26044548447053220bc5b8899111aa1c6446e8a9311fe2d9a46ec8dd15992f0e428883f108620a42d28b85178600346574bb393522ecc5c789a9164626043fc89f7110a27cc3ee884d10d621b44ac88db166e24ec4e488e911ca27dc50987ff12aa236c4038a77168a235c59088a705d2257441f884310ca289414c84d90316267446d88d7144a0a6410588ac933b2a4c592899d13da1ff44c28b37135224ec57287c11216217c5b8800d12de22344ca8693118a0f64586881b104a2e1458281d7162e25245794b8f99322e3c0064bb398de2ecc47f89f710a22c8c59089f30a8a229c17489bd14ee257442089e5137e2ea44a08ae5156e27944c087f913ee22144f9829914ee20fc4208843104a22745c28b4510d6235c0348c8512b12ade40d8b790fbe037c2d488e5156e2aa43088a690f96226a5d9c00d19312e3e4ca882f0ff2214441f8843170a2c6441e8b8f03ae16c45d8828d12de2d843498bb89877236c61d498193ee26044c289ed164a229c17489bd110a284c5d9887112aa1af4637880f102620343fc886b1152111c4f9829909b221a442087931322235447f8979143e26e45ba89d305922ed401587ef13a22244495844501fe231c48e89ff14fe227c168893915e12bde47f8a68930326a44fb888514262ecc43889550d7a31bc3fc8a7712ba26044178b9c930321c43e081ff19320034146896f132a2d84349898117711e4e3fc8bb310d621c447d8a1f15062dd4545497991fe26fc4bc8a1e97672ecc4a087f913ee256450987ff0f2625525d9c9f712b22ecc442875d18de284c3ff895511b61fe445382e9137a27cc4548447108a210442181d7076620bc5d8800d051a25bc4ca8b7b16fa1a4c2298b19162e213420088ff15ee2dc45bc8075147226a44c2899313da2c944dc89ff088a1a1c1978c6c94731fe458b8401105e27dc44289f309b2062c45382e914ee25745918ae5168a28e446b89ed138e22344f088c5146a24e41058ad7152531b601587ee94731fe44fb888513e60a6445382e9137a29dc4208a39162e2d1420088d713720c1c6368acf0f221fd43fb822d02722cc25d9c9f7110a1d746378a130ffe25543fc8bb3114e0ba44de898513da23fc6218a1910612ece4d487f913ee284c3ff895503ae229c17489bd1082210c1d988ff176620c4006828d12de27944ca8b7b0d2626fc5178c43113627b447f89f714261ffc4aa83b31646221453b895d105e2b944e38af7905e210451c88210cf22bdc5898c290c5e2114434881710822d745af897116c6) (ReplayFast.packedGroup 2 0x23fc534800d10661fe44fb890310a224ec4f9818b14ee257441f884314d2147c5e18c6f105e1fec4f68895130a26a4572881b14ee25744fb87fb13da26144d48ae5178631bc3fc890314d2147c59e885113e61514422883f16e22d1c4728a411682))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010002040182012000004000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010002040182012000004000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b96 : plus l z d 96 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ _s 31 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j19.mpr trivial)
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
  exact peel_all [8,34,47,58,66,103,106,114,134,157,160,169,175,176,186,193,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b67,b78,b80,b84,b87,b88,b93,b96,b104,b117,b121,b128]) rfl
