import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1005271996146404661023355322390)) (leaf 4424161)) (.fork (.fork (leaf 57056031) (leaf 119311441666201)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 127008827564131)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 4235779) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 881482221023039860632889884708)) (leaf 40669405231)) (.fork (leaf 44535388905489) (leaf 4424141))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 65427854876743)) (leaf 4440493)) (.fork (leaf 4211023) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 136904298930391)) (leaf 4227353)) (.fork (.fork (leaf 4374801) (leaf 138003542139035)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 455724622579) (leaf 70927023808609)) (leaf 250)) (.fork (leaf 135801968418967) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 70926621089889)) (leaf 53332555767885)) (.fork (leaf 4276565) (leaf 56498907))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 140202699514015)) (leaf 4325655)) (.fork (leaf 37934560485379) (leaf 30239992635415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 54712833)) (leaf 4309361)) (.fork (.fork (leaf 53332690051161) (leaf 7129)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4227425) (leaf 53328528744465)) (leaf 134705544077493)) (.fork (leaf 4432411) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 50064736314)) (leaf 443509318355)) (.fork (leaf 575) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4587983) (leaf 1010224360840251973481320742936)) (leaf 69826438291503)) (.fork (leaf 58384761) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132506789388489)) (leaf 132507192058031)) (.fork (leaf 92918464454791) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 56679153) (leaf 34636696870927)) (leaf 911196409186092209084383756336)) (.fork (leaf 1188499817268455153417153937504) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 807196750615330164414538596358)) (leaf 131407277777123)) (.fork (leaf 57105189) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 122) (leaf 54843921)) (leaf 57269049)) (.fork (leaf 635) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 57596769)) (leaf 24740152582149)) (.fork (.fork (leaf 4489613) (leaf 56515293)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 4555237)) (leaf 96214716899343)) (.fork (leaf 122609976598687) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 26)) (leaf 105015105675311)) (.fork (leaf 647) (leaf 47245819920))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4260209)) (leaf 4260129)) (.fork (leaf 56908557) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4456951)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4243837) (leaf 4456849)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4374841)) (leaf 4555235)) (.fork (leaf 123709622509721) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 62127843434573)) (leaf 4260161)) (.fork (leaf 51132995575877) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 48453926946) (leaf 18144022454287)) (leaf 41877512257)) (.fork (leaf 665) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 42280214599)) (leaf 5014110)) (.fork (.fork (leaf 123709622493337) (leaf 657)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4506029) (leaf 461630923525)) (leaf 30238650343447)) (.fork (leaf 58384693) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 35736342749209)) (leaf 693292364427837485998026178568)) (.fork (leaf 48051224604) (leaf 4260185))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4211031)) (leaf 54680061)) (.fork (leaf 4506001) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 78624276406403)) (leaf 98)) (.fork (leaf 812149115309177476872504115208) (leaf 475322802985))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1049843277800703140339202981928)) (leaf 56138415)) (.fork (leaf 140204578824383) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 67626072694811)) (leaf 4456879)) (.fork (leaf 4325729) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4506083) (leaf 110512261243017)) (leaf 56351433)) (.fork (leaf 123709622493385) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 66524816023605)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 57729796874309) (leaf 62129856897071)) (leaf 55827081))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 4440571)) (leaf 4407799)) (.fork (leaf 693292364427837485998026178580) (leaf 64327672045637)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 51133264076869)) (leaf 911196408632676376074215096368)) (.fork (leaf 4276505) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 57285435) (leaf 4440501)) (leaf 1084509830362490931463398277174)) (.fork (leaf 583) (leaf 4538829))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 140200686117023)) (leaf 645)) (.fork (.fork (leaf 4276601) (leaf 56924943)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 457335431929)) (leaf 4325755)) (.fork (leaf 68727597867061) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 45099130993)) (leaf 4292939)) (.fork (leaf 70926889607261) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 4440523) (leaf 57629541)) (leaf 4506085)) (.fork (leaf 70926889525345) (leaf 911196409186092210184164016176))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1158785629216065251710269030484)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 85218258296859)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 136903762043093)) (leaf 4596271)) (.fork (leaf 464449839883) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 40266702889)) (leaf 4555181)) (.fork (leaf 140203907735727) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 476933612333) (leaf 443777786579)) (leaf 463241732871)) (.fork (leaf 4243835) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 441898509007)) (leaf 54876693)) (.fork (leaf 105014032031895) (leaf 4342113))) (.fork (.fork (.fork (leaf 54696447) (leaf 64328745918563)) (leaf 4210991)) (.fork (leaf 100617059360903) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 140202833862863)) (leaf 4210999)) (.fork (leaf 35737416622125) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4292987) (leaf 1158785629363652716749034913876)) (leaf 119311441764553)) (.fork (leaf 4342093) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 56695539)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4587973) (leaf 1188490447982663666200514658400)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 625)) (leaf 55958169)) (.fork (leaf 57613155) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4358523)) (leaf 56171187)) (.fork (leaf 136905641205941) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 56367819) (leaf 4473303)) (leaf 67626341195803)) (.fork (leaf 935920755438411884356153589818) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 140204578824415)) (leaf 99509627953173)) (.fork (.fork (leaf 453979579121) (leaf 4555257)) (leaf 4227441))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4571571)) (leaf 599)) (.fork (leaf 4260169) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1257824460501553204927940493436)) (leaf 4522491)) (.fork (leaf 139103322218653) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4342099) (leaf 29139004465157)) (leaf 35736342700049)) (.fork (leaf 66527500755017) (leaf 70926084087873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 121509793800333)) (leaf 53331750395977)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 473711993635)) (leaf 172))) (.fork (.fork (.fork (leaf 4538837) (leaf 58219437)) (leaf 4391251)) (.fork (leaf 4391271) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4243717)) (leaf 140202833862815)) (.fork (leaf 1247920940039705221736103870584) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4407775) (leaf 118211393151111)) (leaf 4407803)) (.fork (leaf 4342047) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 140203773255855)) (leaf 57731273482279)) (.fork (leaf 106115691372719) (leaf 4211015))) (.fork (.fork (.fork (leaf 4588005) (leaf 4587987)) (leaf 53331750412365)) (.fork (leaf 458543538941) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 61029808201775)) (leaf 4358509)) (.fork (leaf 443643552467) (leaf 4456897))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1228113899115955198962762645616)) (leaf 62128917192781)) (.fork (leaf 86322065793051) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 43433863553039)) (leaf 72019286728707)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 51129505521691)) (leaf 44535120453701))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 4325753)) (leaf 931005867666333555936184696888)) (.fork (leaf 96214716899371) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 990405230067978467210733617168)) (leaf 965653078595662189055595044870)) (.fork (leaf 58203051) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 134705544192197)) (leaf 4473301)) (.fork (leaf 99517816021045) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4522393)) (leaf 4407703)) (.fork (.fork (leaf 4489697) (leaf 62129722695761)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 48933166964805)) (leaf 95115071070253)) (.fork (leaf 437334549187) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 136904835670185)) (leaf 4325661)) (.fork (leaf 95115071037453) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 4440525)) (leaf 4211047)) (.fork (leaf 48934106505241) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 95118829920301)) (leaf 66526426767385)) (.fork (.fork (leaf 140202833862871) (leaf 1262776220732490710621275799678)) (leaf 4489627))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 851768033450251791294591041560)) (leaf 861672762837928402911926845468)) (.fork (leaf 4456905) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 85222151577731)) (leaf 53331750412361)) (.fork (leaf 4530727) (leaf 42414448713))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4366867)) (leaf 139104127393965)) (.fork (leaf 4555177) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 43891023967)) (leaf 464718308107)) (.fork (leaf 4358513) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4227393) (leaf 56875785)) (leaf 96218475782191)) (.fork (leaf 62127843385361) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 55630449)) (leaf 454248047345)) (.fork (leaf 131403384741935) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 836910939368709853920291733522)) (leaf 851768033450220264447797690392)) (.fork (leaf 123710025162959) (leaf 96216999387271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4342045)) (leaf 69825364418591)) (.fork (.fork (leaf 4440533) (leaf 140200551833759)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 467537224469) (leaf 454113813233)) (leaf 85214231765019)) (.fork (leaf 69827109511271) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 139105067032699)) (leaf 123710025179351)) (.fork (leaf 4587981) (leaf 4342097))) (.fork (.fork (.fork (leaf 4309357) (leaf 53332287234073)) (leaf 4456945)) (.fork (leaf 46734143692805) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 478275953455)) (leaf 4407731)) (.fork (.fork (leaf 47834058006599) (leaf 140204577906811)) (leaf 53002939))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 827006209981051255601953849414)) (leaf 452368769771)) (.fork (leaf 18143888236565) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 57990033)) (leaf 4391289)) (.fork (leaf 1079557465668652625655670014100) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 140203907735783)) (leaf 110510650499207)) (.fork (leaf 473846227747) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 4440541)) (leaf 54303183)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 980510172086854270676569718796)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4424189) (leaf 53331750395921)) (leaf 42336097181701)) (.fork (leaf 1158785629363652716749034520660) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4440477)) (leaf 639)) (.fork (leaf 137997233119323) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4260223)) (leaf 831958574674898568059919368264)) (.fork (leaf 4276533) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 4506059)) (leaf 70926889607285)) (.fork (leaf 461496689413) (leaf 4235779))) (.fork (.fork (.fork (leaf 51809779796) (leaf 72018481422339)) (leaf 671)) (.fork (leaf 85214097530891) (leaf 4358527)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 119311307448473)) (leaf 123709622509769)) (.fork (leaf 69823216672815) (leaf 4587979))) (.fork (.fork (.fork (leaf 4342109) (leaf 66528305913909)) (leaf 54335955)) (.fork (leaf 69826572574767) (leaf 122610110881991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 1138976170883411369896697168012)) (leaf 4309317)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 132507057823917)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4292989)) (leaf 105015105904687)) (.fork (leaf 53823291506) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1049828770395719859609753681960)) (leaf 57088803)) (.fork (leaf 457201197817) (leaf 56711925))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 121510330736797)) (leaf 123710025162911)) (.fork (leaf 83022322917507) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 931005867666333557035696324664)) (leaf 4506061)) (.fork (.fork (leaf 130303739125805) (leaf 55531042086981)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4276597) (leaf 4571575)) (leaf 61029942616163)) (.fork (leaf 4407711) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 443375084243)) (leaf 45631544647683)) (.fork (leaf 61029808365639) (leaf 54483429))) (.fork (.fork (.fork (leaf 4538779) (leaf 99509896421429)) (leaf 55433817)) (.fork (leaf 458812007165) (leaf 4538781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4358503)) (leaf 139100905971885)) (.fork (.fork (leaf 4424177) (leaf 458677773053)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 128107668906181)) (leaf 4571547)) (.fork (leaf 4325697) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 139103322218709)) (leaf 4587989)) (.fork (leaf 464852542219) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 58039191)) (leaf 792339655980340863884071403552)) (.fork (leaf 55530505150469) (leaf 95115071168557))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 762606125262424593148619816980)) (leaf 1247920940039705215139034103928)) (.fork (leaf 4210971) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 990414902064898750246649167888)) (leaf 85218258313243)) (.fork (leaf 96218744217647) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1138976170440675999679115264076)) (leaf 53330676293649)) (.fork (leaf 68727060930605) (leaf 4227421))) (.fork (.fork (.fork (leaf 49796268086) (leaf 118207768879239)) (leaf 4243821)) (.fork (leaf 4538783) (leaf 475188568873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4292929)) (leaf 4571527)) (.fork (.fork (leaf 118208171532423) (leaf 931005867666333557036501762104)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 1178586625400023222798062420060)) (leaf 111610833232003)) (.fork (leaf 99509359501333) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 124807791796355)) (leaf 69823350956063)) (.fork (leaf 4473267) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 128107668906183)) (leaf 4227357)) (.fork (leaf 4497955) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 70927023743041)) (leaf 52229017165851)) (.fork (.fork (leaf 623) (leaf 58384767)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 577)) (leaf 91819355463811)) (.fork (leaf 53331750035473) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 66528037642341)) (leaf 4358525)) (.fork (leaf 53330676293663) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4374849)) (leaf 822053845287149898848545570828)) (.fork (leaf 100615985488007) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1025081454921766890906921844766)) (leaf 58186665)) (.fork (.fork (leaf 120407060602907) (leaf 585)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 140204578889967)) (leaf 1049843277800734667185996464168)) (.fork (leaf 56630687948871) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 66526963769429)) (leaf 1138976170883411369896697167948)) (.fork (leaf 58384725) (leaf 4276553))) (.fork (.fork (.fork (leaf 53926305) (leaf 643)) (leaf 119311307415701)) (.fork (leaf 121506572230797) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 47830836387863)) (leaf 98416693764227)) (.fork (leaf 113811198697607) (leaf 43085619283))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 48934106112023)) (leaf 473980461859)) (.fork (leaf 112711552868493) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 87421577420827)) (leaf 461765157637)) (.fork (leaf 136905775308983) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 4407791) (leaf 4276569)) (leaf 476799378221)) (.fork (leaf 4309265) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 455858856691)) (leaf 54532587)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 89619258433539)) (leaf 4325657))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4538849)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4489725) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 55531042054213)) (leaf 139103322218701)) (.fork (leaf 100617059377319) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4243781)) (leaf 34637770743823)) (.fork (leaf 473577759523) (leaf 4260153))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 4374811)) (leaf 54494462076)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 109410601984131)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4342041)) (leaf 841863303177095435342177665044)) (.fork (leaf 631) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 57730333745221)) (leaf 136904298930377)) (.fork (leaf 140204578660475) (leaf 4227345))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 53762445)) (leaf 1119161876109595754168954421316)) (.fork (leaf 105015105871919) (leaf 123709890863261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 137997233135739)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 42682916941) (leaf 11545744547843)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 673) (leaf 822053844696854088489839919116)) (leaf 473443525411)) (.fork (leaf 4374813) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4588003)) (leaf 1143928535060736335292688089166)) (.fork (leaf 1168683104938148213610415063128) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 106115557138605)) (leaf 44535523156043)) (.fork (leaf 130) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 55974555)) (leaf 1015176725534081272640691126410)) (.fork (leaf 53330676293661) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4522395)) (leaf 4227333)) (.fork (leaf 931005867408065628105368862776) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 118209782145159)) (leaf 87421443301511)) (.fork (leaf 4374789) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4571561) (leaf 137997098901595)) (leaf 1064700371882249584611865968782)) (.fork (leaf 35737953558581) (leaf 34638307647519))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 123709622395033)) (leaf 4522421)) (.fork (.fork (leaf 44535523156041) (leaf 4260113)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4489629) (leaf 4538773)) (leaf 70927023743073)) (.fork (leaf 128106594902153) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 841863304062557166928214507588)) (leaf 66526426865737)) (.fork (leaf 55528894341157) (leaf 4358465))) (.fork (.fork (.fork (leaf 4325659) (leaf 57219891)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4424129) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 127004935774343)) (leaf 57645927)) (.fork (.fork (leaf 51407077454) (leaf 95115071037483)) (leaf 4473223))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 85221748859011)) (leaf 4571537)) (.fork (leaf 76425118900227) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 140204444672215)) (leaf 4588001)) (.fork (leaf 99516339658901) (leaf 478410187567))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4506057)) (leaf 767577834835439091427274276886)) (.fork (leaf 35738356211759) (leaf 131404458745903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4260151)) (leaf 96217938911367)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 33538661785629)) (leaf 4276563))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 673482905652448238364382052364)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4588027) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 911196409186092210183895384112)) (leaf 53332690018385)) (.fork (leaf 990414902064898750246514917392) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4555261)) (leaf 4301323)) (.fork (leaf 4325725) (leaf 65428391780451))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 708149458509379421723259224078)) (leaf 4440531)) (.fork (leaf 1010214688548219814063071363096) (leaf 4522493))) (.fork (.fork (.fork (leaf 4325757) (leaf 58384737)) (leaf 871577492225609516479488393296)) (.fork (leaf 70927023611969) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4374835)) (leaf 851768033450251791294591041608)) (.fork (leaf 45636067449) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 4538769) (leaf 437468783299)) (leaf 5218911)) (.fork (leaf 51129237069845) (leaf 96210421899279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 140202699579599)) (leaf 4210967)) (.fork (.fork (leaf 136905372803241) (leaf 4309321)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 4358445)) (leaf 58383297)) (.fork (leaf 127007083520135) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4473337)) (leaf 4522397)) (.fork (leaf 132506789404841) (leaf 4473289))) (.fork (.fork (.fork (leaf 4407727) (leaf 5021876)) (leaf 31339772813337)) (.fork (leaf 4522457) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1188499817268455151218130681952)) (leaf 53778831)) (.fork (.fork (leaf 58384665) (leaf 4489665)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 44535522664463)) (leaf 4596271)) (.fork (leaf 1228113899115946189564484649072) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 35738356146207)) (leaf 120407194820635)) (.fork (leaf 117111747322053) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 53332555702301)) (leaf 4522389)) (.fork (leaf 48933703852101) (leaf 112706183602245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4391293)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 52232238784587) (leaf 136904835899561)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4292891)) (leaf 131407143362735)) (.fork (leaf 29138736029701) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4374837)) (leaf 4440573)) (.fork (leaf 4440475) (leaf 4243789))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 53331750412305)) (leaf 125909315919971)) (.fork (leaf 4555201) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 39058595863)) (leaf 48934106603603)) (.fork (leaf 123709622509781) (leaf 681))) (.fork (.fork (.fork (leaf 4358521) (leaf 46734412161093)) (leaf 70926889394241)) (.fork (leaf 58399683) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 438945358537)) (leaf 110512261111943)) (.fork (leaf 4407767) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 4571585) (leaf 62129454243913)) (leaf 4243739)) (.fork (leaf 1228113899115955198964373258352) (leaf 62127843434569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 29139004497941)) (leaf 139103053652125)) (.fork (.fork (leaf 135805190037703) (leaf 54499815)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 767577834835439091427274276902)) (leaf 653)) (.fork (leaf 53332555767837) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 688339999733990172990103502854)) (leaf 45501833335)) (.fork (leaf 57662313) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 86322064891931)) (leaf 136903762026697)) (.fork (leaf 64327403610181) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 135804653068487)) (leaf 4497955)) (.fork (.fork (leaf 42334217707533) (leaf 4473257)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4292893) (leaf 861672762837914890463374573596)) (leaf 123709890928845)) (.fork (leaf 4538777) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 4522453)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4456839) (leaf 4407751))) (.fork (.fork (.fork (leaf 4424185) (leaf 47380054034)) (leaf 4391281)) (.fork (leaf 52883652708) (leaf 62129722662957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 53332555735117)) (leaf 99517413531813)) (.fork (.fork (leaf 130307497500845) (leaf 4243805)) (leaf 4325717))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 53332287348821)) (leaf 4456953)) (.fork (leaf 52212482138) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 131403384938543)) (leaf 439079592649)) (.fork (leaf 1049843277800734667185862017064) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 66528037642313)) (leaf 4309293)) (.fork (leaf 1223161534459014884902752075886) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 466060649233)) (leaf 134705812644067)) (.fork (leaf 70927023349823) (leaf 55777923))) (.fork (.fork (.fork (leaf 55450203) (leaf 68727732084829)) (leaf 140204444672231)) (.fork (leaf 655) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 4211019)) (leaf 4473241)) (.fork (leaf 44535523123217) (leaf 4243813))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 4489631)) (leaf 96218610196615)) (.fork (leaf 56531679) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1084492905179650891422031331382)) (leaf 4227373)) (.fork (.fork (leaf 70926889525313) (leaf 1129071441495734758279226654792)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 601) (leaf 70926084087889)) (leaf 62128917192777)) (.fork (leaf 4211071) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 451026428647)) (leaf 35736342749201)) (.fork (leaf 4391295) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 117110136348821)) (leaf 455590388467)) (.fork (leaf 861672762837928402911926845516) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 673482904471784551806394269704)) (leaf 457066963705)) (.fork (.fork (leaf 54663675) (leaf 112705378295877)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 42817151055) (leaf 136904835915945)) (leaf 1153833264669796396540917596242)) (.fork (leaf 121509793800269) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 56154801)) (leaf 136904835801289)) (.fork (leaf 4522451) (leaf 133))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 69827109511223)) (leaf 56630151028807)) (.fork (leaf 4432411) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4555259)) (leaf 68726792233005)) (.fork (.fork (leaf 53565813) (leaf 70926889590881)) (leaf 56859399))) (.fork (.fork (.fork (leaf 54139323) (leaf 62126769446957)) (leaf 99513654485013)) (.fork (leaf 120406926319643) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53332690001999)) (leaf 58006419)) (.fork (leaf 1134023806189555049689116655690) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 69823216607263)) (leaf 87421577486363)) (.fork (leaf 140204713140347) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 95118293082253)) (leaf 46732801122309)) (.fork (leaf 822053845287203943693542834188) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4563499) (leaf 1109271653573455062323789299776)) (leaf 53332287332425)) (.fork (leaf 4473335) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 66524279136309)) (leaf 629)) (.fork (leaf 66526426865689) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 58384705)) (leaf 35737416605713)) (.fork (leaf 68727329169461) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4309323)) (leaf 615)) (.fork (.fork (leaf 69827243728991) (leaf 1105924)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4276485) (leaf 42334217674757)) (leaf 136905372803301)) (.fork (leaf 4588017) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 119311441764563)) (leaf 70926620958785)) (.fork (leaf 69826975162455) (leaf 58384695))) (.fork (.fork (.fork (leaf 4456857) (leaf 62125695688749)) (leaf 470758843163)) (.fork (leaf 55073325) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 48934106603545)) (leaf 68725718556749)) (.fork (.fork (leaf 4473317) (leaf 841863304062557166928214392852)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 139104664461493)) (leaf 4391261)) (.fork (leaf 69826572574823) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4489645)) (leaf 58384685)) (.fork (leaf 53332689936415) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 450892194535) (leaf 464584073995)) (leaf 435857973953)) (.fork (leaf 1059748007188411278803332268172) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 92919001391241)) (leaf 4407759)) (.fork (.fork (leaf 69826438291535) (leaf 53975463)) (leaf 58384727))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 127005338443943)) (leaf 55056939)) (.fork (leaf 70927023825015) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 57072417)) (leaf 35737953542169)) (.fork (leaf 4243795) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 43756789853) (leaf 693292363247137775041065943048)) (leaf 58384669)) (.fork (leaf 138003407855771) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 51132727140421)) (leaf 124808194449539)) (.fork (leaf 673482905652448238364382035976) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 4342101)) (leaf 1143928535577245169356555534414)) (.fork (leaf 132506789388457) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4243741)) (leaf 4342043)) (.fork (leaf 113809185431687) (leaf 466194883345))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4292941)) (leaf 4506063)) (.fork (leaf 132507057627309) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4555249)) (leaf 55401045)) (.fork (.fork (leaf 44964896879) (leaf 87421711769627)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4260199)) (leaf 66526426882133)) (.fork (leaf 53332690018337) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 58384753)) (leaf 4309253)) (.fork (leaf 70925010313297) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 35736342732825)) (leaf 53582199)) (.fork (leaf 4210975) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 53331750363153)) (leaf 66528440279095)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4407779)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 4506097) (leaf 649)) (leaf 802244386511814691661852196868)) (.fork (leaf 4506031) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 1143928535577249675704961974350)) (leaf 46843117578)) (.fork (leaf 50601672770) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4465183)) (leaf 24740957888517)) (.fork (leaf 871577492225609516479488393248) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 135805324288227)) (leaf 124801482793059)) (.fork (.fork (leaf 67626206978075) (leaf 871577492225609516479219892256)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 475054334761) (leaf 4292973)) (leaf 56892171)) (.fork (leaf 4309329) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 109411541508227)) (leaf 69827243532351)) (.fork (leaf 99515801968661) (leaf 470356140827))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4268551)) (leaf 4522465)) (.fork (leaf 4473315) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4473305)) (leaf 58384717)) (.fork (leaf 4227437) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4489723) (leaf 55040553)) (leaf 132506789159081)) (.fork (leaf 53332287348809) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4489713)) (leaf 822024830477183337389646970892)) (.fork (leaf 56187573) (leaf 39192829977))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 633)) (leaf 812149115899509319876720771140)) (.fork (leaf 4243763) (leaf 846815668756404478836625522758))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 127008962797667)) (leaf 35736342732817)) (.fork (.fork (leaf 55614063) (leaf 127005338427527)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 460020114175) (leaf 92919001325703)) (leaf 53942691)) (.fork (leaf 136904298930329) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 65427989127267)) (leaf 87420906365063)) (.fork (leaf 68725718556701) (leaf 4440517))) (.fork (.fork (.fork (leaf 54352341) (leaf 812149115899509319876720754696)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424105) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 85214097530899)) (leaf 4587977)) (.fork (leaf 1178595087991454503741959667804) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4243787) (leaf 4563499)) (leaf 18144022437905)) (.fork (leaf 105015642808479) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 53286355050)) (leaf 51944013910)) (.fork (leaf 911196409186092210184164016208) (leaf 55990941))) (.fork (.fork (.fork (leaf 58384741) (leaf 125909316690019)) (leaf 122606218076311)) (.fork (leaf 455456154355) (leaf 4292961))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 70926620958809)) (leaf 4325759)) (.fork (.fork (leaf 56548065) (leaf 4227381)) (leaf 4538835))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 96211495673871)) (leaf 58384743)) (.fork (leaf 95117218521101) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1163730740281207899548793618518)) (leaf 4530727)) (.fork (leaf 44) (leaf 4571545))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 66524279119897)) (leaf 4268551)) (.fork (leaf 57039645) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 1109252612881106658073752371264)) (leaf 53332690001951)) (.fork (leaf 4489679) (leaf 53746059))) (.fork (.fork (.fork (leaf 42145980485) (leaf 125908377215173)) (leaf 74225826193411)) (.fork (leaf 53959077) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 14844950634499)) (leaf 140200686117039)) (.fork (leaf 58022805) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 99517815234611)) (leaf 96218744414255)) (.fork (leaf 792339658304644129070137081888) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126a645c123119132262ba820e990f0f440184c8594621b8a641c37b10c9320628d81b698ff253c3054c7d85221e0263dc449019131e64de867c98ef12d40a34c7587c2012a639c9ef0d4931c61a1883098df139c0bf4c6d92321742635c25d0e9531a620b809098cf041c4544c658ab207da631ca3d0ddd31861c4886a98bf257430e4c5d85421e5a62dc521177d31660e08bbe98af255c5df4c558c2e2efa629c299177d31463c78bbe989f1b1c2e14c4d977e10b431c4c4b977e02ac31c4b6d96da2efa624c2d5177d311e5df87bd178131165df86eb1781310e5df8385178131065df876f0c7130fe5df843b0c7130f6363808c9877261c5df4c398c8e2efa61bc2d3177d30d63638a3498671c545e04c3187ce2f02617c04f178130b64fa8bc098571aa45e04c2986922f02613cbc100660afa564cac9178130965e086e5057d308e4df8bc0984320245e04c1f896e2f0260ec8e71781306e2c58bc098330f8c5e04c17977e1bc45e04c1590da2f02609cbc10a4e2efa608cbc1038a2efa607cbc10f322efa606cbbf08b22f02605cbc101b22efa604cbc1139a2efa603cbc10d0a2efa602cbc1063a2efa601cbc113fe2efa600cbc105260afa5ffcbc10f0e0afa5fecbc1055e2efa5fdc46717812fe60718bc097ef27645e04bf58d1e2f025f9c32b17812fc640d8bc097df1b1c1014bed937a19f40764beb8cf614642b8876304ea231c0ba886311ea111c0434be990060b3a5f3c01117cb0e7427d4bb9977215f41864be18fb22f045648ac517852d3e5e78bcd0a3e21a44e180cd0b1e27cc5a74be391be1a342978bdf0b2e114c5f18bb917022f5c19d8465061a0e442be829b02a206245f04be385fe0f541864be18cb62f625efcb810bc22f6a5eec5e117062f6e3e78bd995a60f6a5ebcbb514422bf457d828503521b4c5dd4bd593862f4e2c789f297a3257430e82b2979f19fc5e6c22717972f245e58a61142d2f2e58b8b19099e276c32a83450ea12f265318a16978f0bfc1ea8452978b18b454082b09787098c0354bbf93162efa5e0c64d177f1d942184b4f969e2a0454482b11692276a5a7c62d168e2d3c1588a8313b52ef62218af90ef12eee2218ba50ef12ee64d68bb792722ed6510836a97670dc42a04bb190b215025d7c1ad0a812eb649e85409757093c2a04ba98a820b0c0f04ba78a8222540f04ba58a820e9c0f04ba38b4a18e25d0c23b0c712e7e3948638973b0fdc31c4b9b80c218e25ccca0d0c712e5e10d87a8972b011c3d44b93905e1ea25c8c4e10f512e3e4c287a8971b19143d44b8b8f6e1ea25c4c47b0f512e1e07f87a8970b1bfc3d44b838f52039c2384b818f52277c2384b7f8f52207c2384b7d8a8207e40794b7b8a820edc0794b798a8200540794b778a8229040794b758f521ec41d14b738f5211dc1d14b718f5203e41d14b6f8f5222741d14b6d934618e25b5c3d70c712da631c803d057d2d9e31c8825057d2d9631c824d057d2d8e31c8735057d2d861d180b50f512d7e2ef80f296bb09a40794b5b877a03ca5acc01d01e52d5e23180f296ab03cc193889096a703cc265889096a303cc47e8890969f03cc2d38890969b03cc11e8890969703cc1fc8890969303cc0318890968f03cc5078890968b03cc3dc83a2968703cc23e83a2968303cc08083a2967f03cc45283a2967b1b9c31c4b3b86fa18e259cc8670c712cde1d1851d01e52cd61d181bb01e52cce1d1895301e52cc61d1860f01e52cbe08583a2965b22bc1d14b2b8aba0e8a594c01707452c9e52183a2964b1bcc1d14b23871a0e8a590c87107452c7e1d1815900012c761d1805b00012c6e1d18a0300012c661d186b700012c5e1d1835300012c5625781e09627085c0f04b118d360782587c33703c12c3604081e0961725ec0f04b0985920782583c7af03c12c1623a81e09607078452a854096030784383854095ff0e640f04afd83c20ad42a04afb83c2278c2a04af983c2208c2a04af7884e0afa57ac0a3057d2bce33182be95e30bb415f4aef8fb60afa576c08508e12bae4c0847095d30b342384ae78f6611c2572c47908e12b8e07d847095c3227c2384adf8a9a11c256ec1cf08e12b6e4b4847095b318ac2384ad788e224043d44ad588e216ac3d44ad388e210bc3d44ad183c2054c4484acf83c223c44484acd83c216644484acb83c208bc4484ac994660afa563c18f057d2b1649382be9587179c15f4ac1932e0afa55fc65f057d2af617482be95770afc03e8638957318f415f4ab7857e0b1431c4ab5857e1eb431c4ab3857e151431c4ab1857e294c31c4aaf857e1c1431c4aad857e03ac31c4aab838e2242554c96111212a9e3108890954b1e6c4484aa388ba2242550c0dd11212a7e4e88890953b1a244484a9b87e6224254cca0511212a5e35c8890952b0d544484a9391221d740794a91912202840794a8f9122266c0794a8d8cc22242545c8910ada03ca544c891005203ca543c891145203ca542c89106ea03ca541c89110be03ca540c8910a2a03ca53fc891099a000253ec89102c6000253dc89111fe000253cc2bf067e18e253bc17d057d29d648b82be94e7173c15f4a7184b60afa537c745057d29b620882be94d70f040004a6980420002533ca2300012996000857f0745298e00084050745298600080790745297e00089750745) (ReplayFast.packedGroup 6 0x374464c4b83963e2e0c5ec82cf072205043be86df093217c41fd868d08ca14bc19d8d0117b538163aa83fc9c07161c12c4bbb86fe2d4c5a689c30f0a1ba45e24bd7894e2b2c5678afb15fa2f5c5dd8671057a02fc61681e49a0b34142fa4e0198e6281c593859e9bff3104321808a9bfb2bc41e4810e97a72db4636887e99372f5c64d830c97932db4636896697ab2d545a98b4d06fe2f541588bc90f0a2f4c4ed4dfb80e2303c4264bbd97522e9c5dac285176a324c5de4df998be050c3e3884699f7040c67d4df799de22826fac4bf076137ce653888c9be320dc6924def90f2178a5e1cac918da2af461084971785379e6368c251bcd37b63b584889bd71fe4320813a9bd3322c5ce82a913f1379e4588c1f0b59379661f888d194e2f42698cd310429378e48a87b49bc30a143384ddf836a214c4b84ddd96da18a25f1c28d12921b7c0a08499059e17c45f183fa9bb731342418ba311b137661908a4f1709375e63088009bab067c4d44dd398da2db443f4d17873a222a5f4c33b1a3a08fc0cc82ef005a18244728be90efa2f8c68b4dd1974a2f1e2218bc70619373e1fe8dcd8eaa0cb2672cce51115372e1e3834c9b9306746ce4d8998da2db46c485029b8f31b45b684ff055214cc4fc8dc599c6002a6e1c4a1192218b26e0c2731b7f2f945254dbd8056190c5034d8b98da2db42418d8a9b7706746ce8a4b08b6296c2fd8d249b7316cc1604d7d836a35f2680c8df0b2e34042294db78f761b7c2e68db58efa05026d9c3c7018934065d48d009b6330e447a86649a03340457c8779061a324c6d7c3d5050a0bfa6d6cc3114ad36ae253843d0bfa21545de4da998ea08e26d3c813134136963b1811e9b470aa42f14da18602002457f4d9f916e14ba6cecb6d18da21fa6cdcd7308a6165c46f4d998c86360a5eccb8319ea2f626cbcc7b14ad365651c80d29b2714a40f54d9189ca1ed26bfcc8b1afd35be61f86230ade35bc0284d7f8d4235fa6c7cc8d0ed936362f887dd04a534a669488de9b17140c6c4ccc30c51361e45087bb0a6d361605f8443176a19c26c1cc530dba339a6c0c747189135fe3008ab2998b331421b4d7d861601726bdc585073a033a6bccbdd0a5d35de25387791aeb215421e4d738a160a1417f83d5061935762468d5d0bc1356664b85e1091a0e4434684650a5e0cec45b8d590eb135c625e8b69029533be2aa8cee993f075c64f4d1b9a36007a5dccbb90c31347668e82ac99eb33d432d4d6f998e0aea5ddc50b177535466a888d49aaf355c6b6c9c914720c326abc8b71aae1d626adcd5b140d35ae00184bf0e1535a616785870e85359e1ce85849acb19944468d63908a358625f80029a231b7c2618d109abf10dc1e384009abb0c3446f83d51a51356e22f8ce912e135665d38443061a237c2fe871d094e28e44e44d578e3a237a6aac863088d354e27e87dc9aa31de46a7c8550ee135360b383a49a9731e45ba4d49890217cc1114d47873a1a2a6a2c9d70675350e2538bbb887a17f442a8bba99cf31046734d4198ea1c9a699c97f1a6534fe1ce8998986b2cc461a4c97992e0c3269ecc97061934ee3c887fe9a730be43744d3782ea021c27e828d09321b7a680cd01061934d627e84989a67310462d886119cd34c63f8872e9a5f1b7c6884d2d854a274a695c71d0eb134a622985969997332c4b74d27989a2362692cc3f11192c4e11b8c7716262bac4aa4d23917e1004690c3c705d52f066348bc09a3f31f40994bbf93ae28425e0c4190e9a2f040aa8bbe9a3b292468dc2e119eb062467a8bb90535346636f877c9a0f341c2fa4d178dbe0fec68ac5f10931344e5ed887b0089344614680869a1f0f545db80be9a1b257c4074d0b8a521afa684c9e9188e1a62683c06f114205a43dd853708d13416234816900dd340e1e3818a9a032e9c2218bc791be2ed45e3859696eb2d145ba8b7b03cd33fe08a896499fb2f941224cfb92de33e63b380e90b62286a67bc7cf0a5d33d60a888de99e7062c1e3839299cf022c5038ce70e7d33c6645848899df18c464fc9e1048e1b3421a8c9e99db05d40438931088e33ae463886299d314a40f14ce78fe20c92672c39d11dd338e25f814e99c301445b481d499bf30fc0ee4cdd84f2336e45081ed0f76221a66ccb0108112ace4598ab305bd335e29e8b25057533565368c5f06ca334e0cd8a9f04ed33463b388a11436040c2d8896f01d12d3e53088a1020625bc07485b114361d9c2508b4f0bae1954667cb17099d33362c787850561332e08188a099931f9413085fb167631041bb8cbd03b9329e6538a5a997b0e9465e81d4998f32ec4774cc5878e0e7a661c3ab02ce240a660cc8b0c4627e265fc5fb111932f64af81f299770e7452d4cb98fe2271265bc1ff116a273c3978502996b0f1c21b4cb392be0eaa658c9c50fe22942657c5290aa532b61928cab8fe20852654c90312be0eac3144ca7873a0042652c3b1097e002a651ca5b073a292a5eaca81150618b44ed86e917a932864e1858e979f2f3428f84a11636074264fcc9f119a06f45e74c9f963607425edc5e117b53276221830d176a326e17f83d49933324c3bc4c97850a0bfc1ea84530b2e237a64ac4a70bfa110a649ca210da52ed65da81a8976f2edc05b4c9190d22f3a5e6c0cd17992f2e4758bca991f19ac1794c8d8fc2)) (q (ReplayFast.packedGroup 6 0x334a6fecc8b1bf936b66428a189b63318c6d84c7b98f636b277ccc7d0fdd3bde63d80049deb31fc06d4ef3991627e2778cc8b0e313bbe64586ac9ddb322c1f54eeb990a01b2774cc8506c131de63b84a29dcf31dc3f44ee598ee233a771cc63136d3b8663f82a29dbf317c4b64edd98be18ba76dcc5f11093b6663f84f29daf31fc2f24ed598fe2492769cc7f03193b46548883c9d9f317c4234c6998d21622766cc630ff13b2e64785049d9331ec26d4ec7989607fa762cc7b10513b0e63d81709d8331ec19a4ebf990a1b2a75ecc8510953aee631842a9d73318c0534eb7990a140a75acc8514313ace63e88be9d6331cc11a4eaf98e60172756cc630cc93aae639859e9d5329942424ea7991e2872752cad70e752d865b080d49d4731a40c04ea1991e18d274fcc8f01dd3a7663f861e9d3732145174e9998c604ea74bcc6306113a56642820c9d2732142b94e91990a0f3a747cc7b03c93a3664783629d17323c3674e8998e60292743cc7308513a16639899e9d0731cc1384e8198ee114273fcc8b021d39f664585609cf732143704e79990a00ba73bcc5f04ed39d663985ee9ce731cc3b04e7199161f22737cad5110139b662f89329cd72a444394e6998be066a6dbcb030fed2f5663b86149a8b31dc4aa4bdd98ee1e325eccc410115376e6398722976b322c0284d8b98be07526aecb0314492a966128aa4976f2ddc640891c9b972a442718433033a372441e8dcb072538b65b68e2c9a7b31b469e4e179592385a5ebcc7b17ad37766368ddc9aff0d5c6bf4d2598ce34925f0cc6d17c1342663d8d089aaf323c2364be398c6268261ecb3f18792fbe5ff8bee99b3309c66c4dfb991e37ea703cc631c0d348e63d88931826150a559cc8b156533565638cd4977731ec5658acf072a2fec2a14bbd96da38b25aacc8b069538d60ba8931118d399625f85f6969f31ec4b5849314ad2a96636806b04f616b2720cc69100d33ae59d8bd09caf317c172862e9c7333ec3a185871c7132fe61f8c6704c232fa72aca8b049601dc5f98e551cae37ac42b82e70faa33ac7208261154a2d3c3a18e651a3611941fd85f109321b7c14684eb010d39962c38e389c83390419d86f719f61a343a183fb1cca38d42f881d109321b7c146808716aa333c2eb8b1d177a0b3a5aac5d5154933ae6678d1d17e6092c6f58c7f14c601141308aa50bae2c6c0e88ceb16aa2ddc5bc8b7b1142276c4f9858f17760be42fa806f02d211a429b8b1d0f760b3c2e68b27164605043be86df093217c42d48a191a46137a675ce4f17e6092c6f58c7f13ce39741308aa5008a2d3c58d874315160cec58e82cf0b0e33ac5f184eb010d33ae2e689150f6a33ac5a78743059e161c0608863118e1d8c50889d70a5e355c5db81d114c62d3c3a182cf0b0e2a046ae8ccf0bae22846c584d30e5e152c3f881eb0956374c27f8bb5160231446ed4d8b8f7614dc234816900de17d417c837f1632276c4f9858f0f0a0ac43e185029abb0bfc6ae839108ca0fec2f884990dbe0a342758086976f02fc5db86711aba0e44232872b1b16137a675c73d079a0a3427580869c6b38d4675881910f62f645ee86f71a0235125decbbd11422f5417f82f91aba17d437b8db69b172db46c54e6797b20e4434684650a5e0cec6808bdc969f2d3c58d81d09ccb161c58e82ce97c739445f1821e9b17362c7168bb5075608940b389031095398e5258e61873a1dfa72fc3cd051939764658abd1bcd396e3e18d709cb3137c463872b0ec5395e5ff8a75001a2fba72ac10d023204ea552c24b17e61a442af89b7154a1ccc3488a6d157e211a729cc770251333e32a8ccf14c2285a6eac7a31042100c6ea4e51805a393e1778e4d8332392e11f8d1d9a3a03841c88e419aba0bfc5de848d1c821782677ccef114139261c8846499f7228467d8bce9c7b38f435788de9c7b264c71e4e478d8239160548e438ae22fa628c8df78cf638ee71d840f1bed2f7e0bd8e3f9c7e2f7c64b8be89c83325c19d4e3f9a022f7a71ec3bf0c4e058436080a90ae2146433d8e39114233bc1ef840e9c770f7c58e82ce9c732c741674e3794c2285a71acb1f059d38ce63482f5123538c664782b89c5f30b417385049c5b31b43144e2b98ee15da714c7e50bf637ce6338c3f18be37cc4424e279916317c31180af00a238643174e2598be0044477862f05ca0142711c649072d325e57e8afb192d38865318a610d860c041368a8c9c3f31a448d4bcd979a0ac2649cc6304e534f66128125157a090a648cc8f0a0a2b843674bc5923e34925e7cb1b03a22d4c5a684a1179e32445e24e0d87ea12225edcabd184a21741fa87c9048637366e6842097072c7c1678b8302822bec57e877d17b62f747068779192634f25edcbdb0dbd327e0818c9e9c3b323c6098c0d14392dd663c889716e9386e59d8b9d03aa0d2c70ccd0d03e5385e54782329bdb27ac6f64db78d1a01bc1fd81690be211a424c8db70a6d38565688acb15e614d42774e1393e6175a6ffcdff0e7e1fc432183251c0138464d787371571383e63485d29c1b37445ee4e0b90322842704c763118d343e687830c99d7161c50880c10ec633aa703c4b1181a19da6f8cc671be12f7e2f0848d0722038411f819905de00b430488e510061df416786df17be2f6e24c852f0be21a341fd4c97992e) (ReplayFast.packedGroup 6 0x30042df86fb1cdd417660185bf07de1aca82dcb010fe212ac69350598fe21e4c5b04ec7951e1fc445a8ec6a0af30040ef8e6ea0ab2c0409a8d26a0a72c041818d26a0a32c0405c8d26a09f2c043398d26a09b2a3c3e68ec6a0972a3c0898ec6a0932a3c2458ec6a08f318c3a784e3134138be6118e2e9c2b1dac53a8e14997b319c59d8c3f18be1a9c4628cbd0575377e61f8c6709d6377a6ebcb411bad411664681a496e331c45b881b2a08731c4470504198de03f281fcc6f0a9d35065688d409b532b446d4503d95963204292503b959632040e15039959632044ad5037959632041c34a7b98c229ec44d5035984a31b40355033984a31b41ff5031984a31b4121502f984a31b42d64c7998f22dec2a3502d98da2db4299502b98da2db44b3502999120eea813cc8316f21832812cc3f18ce223266fcc6719bd408e61f8c6712e1335e6338c3f19ad40866338c3f0575407e6338c3f0a7931d66408b7704bd2dce5b98c7516fa1e7280ecb7318ea2df4153501b98f229fc4f24c3d97fa1fc43a08c3ca0332ff44898c3c96df2ff42e58c3c986b29e41088c3497db29fc5f64c4f98de2dbc627501795761d540ca875ea02b2aec4d284f90ebd404e55d85bf0bda1d7a808cabb125e1d7a807cabb04de1d7a806cc170b6605341144bd995aa059c4888bd8a0172b5425f85c917b1402656a839d04ae2f62803cad50fe21cfc5ec500595aa05e45ec4bdf914207b45ef86490e05327e4508c9f03d9388e4508bdf1c4534e60e88d390c59370e6e181d09bab37540e8500383a20be41bf500183a2128428f4e3d85621e8430884ba97970ac43d087851795353e1868443017e1de46a78e3d025e148a71ec8111c7936561868d950ffd36be6d7830c99df0c341c1831899eb0f6c02287cf10f539261ed833b19ea39226dac3db008a33d437b4cf799ee0f6a67fccff07b5391619d84df1c8a275c0324d1b8676011468d846497d30cec2468e48977f2efc19d4e479c8e0ca419d4d5382ea094c7258d529c87390c13a81749a6b05d47258d349c9b393433382529b4b094c6d28be89c9f0b3c39e8e4f079a36d2728c2cf010e39444a481409c070b3c3da8e0319dd34661678d1902813ffe31681270dd13ff601b862c9ff7110c05f85fd0fd935466a884429aeb02fc3bc8d750fd937866f080be9a3b34742d484de9ff31cac26f4e5f8e7a021c7278e5e9fef1cf40438e3b145a111a7fac73d145a03026fbcdf706f21cf26aac0871aaa38ea5dcc8df0ffe2ee42cb4d2b9a56237a7f9c8df00aa026a7f8c045091a1bda6c8c045116e21ea71fce3f1b212ae63aa85bb15712fbe3aa848f17dd3fbe3aa832e9fdb1d5440b4feb8eaa10327f4c75508413f9e3aa8a0a982b16cc1da8c149fcb16cc08b8bee9fc716cc1244fe18b6627f27efc5b30c653f762d986bc9fb716cc0444fd98b660a225d5c167104e2eaa5c2c1670aa22e126c0c1671b012dae0b384a916d53f5e0b38a589fab12fc0f88b849fa712fc0988b6a9fa312fc43a4fcf897e01027e6c4bf069d3f2e25f844c9f930e741d78b8498930e740478c489d530e743298ea89f8f0e741b34fc5873a21ba7e1c0e512a2032a7e0c0e511563052546c0e510862a3270bc0e50646385a7dfc0e505c62fba7dec0e513b93eee07282409b6f26943ba8db695ff269444c8afe9d4b26944168ea49f7326944858ab899b3269426e8cd89f6f26941324fb5934a05aa7d9c9a50d253b462a5871b1da12d5e2a5852d16ad3ec62a5841d1d513ebe2a5894c9abb0f1c0128d5c9f5b0f1c2dc8baa9f570f1c1a68ed09f530f1c3cf8b569f4f0f1c3e28ea89f4b0f1c2844fa3878e07f27d0c3c703713e7e1e380f49f3b0f1c36d4f9b878e11127ccc675060e36da7cbc6750b8a3a92735c675071e39aa7cac67504da2a327c9c67513613e4633a83809f1f19d447d4f8d8cea19e27c5c67508153e2633a87a49f0f19d42744f858cea15a27c1c5bf07522bfa7c0c5bf002630527bfc5bf0bd62a327bec5bf04a233627bdc5bf11ee385a7bcc5bf11722fba7bbc5bf14753dd62df87aa9ee716fc15b4f718b7e1aaa7b7c5bf02bd3db62df89829ed71e8422584ba9c271e844e18bca999f276c3488e13199d3da63f8890917553d9e3f8800f17093d963f8898918913d8e3f8858116d53d863f882ab16ad3d7e3f888349ebb1fc42394f5b8fe207227acc7f10d3d3d5e1438db69eab26d46db4f53887e36da7a8ca5d1b6d3d3e4158cd89e9b243466c4f4b82e633627a4c70f19b13d1e07b8afe9e8b07a457f4f438a922bfa7a0c3391d493cfe4878ea49e7b14fc7524f3b947e305279cc33118293cde2038ab89e6b135c55c4f33877239aa798c15b1c2d3cbe2628e169e5b205470b4f2b8b3a385a794c5b71c2d3c9e4958a8c9e4b064c5464f2389ee2a32790c7d117dd3c7e2b18bee9e3b01dc5f74f1b82de2eaa78cc33317553c5e26c8baa9e2b228c5c24f1388263122788c8d716d53c3e1f68ed09e1b27ec7684f0b80a63b42784c1cd16ad3c1e3128b569e0b258c5ab4f03812a3aa2780c2db1d513bfe10089649dfb218c0604efb824e0dfa712cc8b1c4935be6338d6e99c3317c6458623015e33826decc731b79369e6318da6969f30b45a74dc198c6311c6e08dc89b3331cc56a8ba11b3137ae6318dea9c5f323c7174cd398be))) (q (q (ReplayFast.packedGroup 6 0x2bdc7a74e578e5a284c7d98e571ef5468663f8d0899d733ac70cce1916a9466e7d98f2c9caf303481a5101906e440472b919b204942de30d8a77181e303485b8f2ca33f307c817519d8f2a2fe47bd519b917615947798e191db9395e6748cbb062e004472b8ef2a3330b5c39280c317b9350e285820710ba350a8cbc20710ba368274bc81d1fb23a5a8cacd631a49464e57b90a8970736bc1b9856b170532de3e18b3d196d464613c8bd2a31f40ac3e98ef2a31b2f94845518b97364626628905aa30f3eac1c94fdf9fbe13228c2ccb32099460e4028e6ca2ff1a0c57b8a2722fd460616b8e80a2ff30a47a4517d95e6186c8b9cc2922e545ee01f917998b241428aaca7722a945de4d384151ea145d66168af308ae45ce36c8f48a2e32ebc75e4ca999523ada8b7c19d205545b66118e98a2d740bc8b4c93f1d9d459e53882811ced459655f916382863b3a8b0c8132115457e06b8af11e9132c66588d8aa2bb144c1e4912ca2b705947d986691d3639ec32586831b41456655e8c1f2069455e5ce90f2a2ab2fe43ca8f28a2a713046cb515197e244ca8a7d02d19464452731ce6318d145365f9914b94ea44726bdcd7b1a11452642e82072259451e75c8c471d3d451628983c9118241f28a1c7251cfd45065798cf0a27f115c6188f48a27b2ea45d38daf226e327289dcd391502432a89ccd851bc244de57c8c98a26b28dc71e8f6b15023ff2899ca7713963ca2898cabd119640ca897c56b06e644b664c8c94995b32b4758512b9a9a1e22894c50b0ad60dcc6a15127801a42ca892cbf32239448e8018d871a09448655f911f828639b288ec5351e394186601906097033b1c5288edaa14b2e04852511b95a633da88ccee3222f3f6440e51158506407a889cba10106402a6e8cdd10bc1444664b85e0a21f1ccc55f8f350fe639a2886c66d1db5442e27f902ca21317846948d73111e2e645dc909995824262883ca87151634e45e6510587a640c2881ce3f1b0d440641b8b691c5143fe5a98fac96c3300c1ce829d16c143f674f8ce516a943ee58d90011b86384c5a3898f179943e63468ad31c9233dc68085e0a1ef0c5464c50f58c462ed2879c6231de543c6130891f1ed6333a877cd551c121a345df83fb1c7234546974aff9a722f32876cca7204133b62ad82cb1d6234243fd8d4a9a6f40046e18b471799392e72581ef0dfa34da71dce3b001a14d46764beb97d638ea874c6a3034e247c872835f21d143ae6b48e032182285c58d90eb199633e2875d00114da35a48759001211e29b45ff8c251502107c5fb8dc321da1cb45098fb31ef640cc09281371f722c3457f50ed88662fdc20f85fb18ce29b45ff8c251d9e39dc49f85110ee61fcc8198165065a134440e8fbd17de2ae47bb8f7b1fb22b7458690170da2291481b88890e12434c709891f178a138c868839f18e236cc87690671b42184c7a050ed9f02306464f835f18d232347a050eb979a2d1c6e184871196050c819832d1c0a3b3a874cd2518860e7c873cdb31c8143962fd891f204a358c6495091a0064242871cfd91d3230541cd90daa1c3433c69250df9ada34aa86ece091b4a04f46aa50db87964102856cc312159436671a8d54a1af192c74850d596e635c2869cc1f1d3143465e284e3219f3e9c1cf50cd967a3b1a865d0031999432668a8efd1fea431c8598e34a18f345477e8ff5001a38d2862cffd199942fe80190bea187370c8008a81179942fe5e590bf1c2543065318a16a17f2a0469c4e479c16391c7048efd1c7142f646e9056a17728243508e70a173279c57b868309da3d246079034a16f186c66c50b59866415a859ca7517f63c72733c68d1cce325c6bc50b19aba100475e4dab8a1636aa857cad31b6942b677b8c7b08d6406a855cccb19f1429669590a4a153279c2858fbd192a37840138c291e9d429e5698cf6a14b2b4c67f50a38ff63aca850cfb707d1427e695909da0d635b284dcff5213328246f650979636400c5458a87212142567b58e3d168e3ff2849cad1159641d47fa50919c262f2c5a38d38a11f2a2c8478a87168e2f3458d9000a11f2c6c6e1508d963a35a2845cc371d59422658e8b1b1ecd2e0e5c18c9ca10f2a1c5e68a8b163a2c6c68c8d39210b173468350839516384c69c8b1d1a0a34647ff5081a0f22a2c5438a930e1a32ec6b08011108a3b745e88b33167219b47fe8f6117962cfc5a08c92a0ff2bf457d907d9bc236145c1cba519313bee71f8d871a0a2a2c5438ca11df633e46658de3170641be8378d38999f2c64667507b9ffa2f2a83cce230fce3754682907797063ffe2e68d86a0db127c2718edb17ce324a77dcca115162a1c77d906d1ffd41d60c38ab7124541ce141827920e340946518bd2a0df400c836cb47199941ae57e8afb0a16350a6adcc73187e356a65bca8f189632da6b2cc67187e3592673cad518e6339a654cc6d16da32a26f3c5d918be2b0c6f38dcf108d37966338de49bff2e8456a8dfe9adf322c6b74d89990a36226c1cc7315aa360a6ddcc671b7534ce56a8b991a65332662f8c67199141a66128c6d07a616b26f6cc8b15e637b26e3cc8b1b8d35f62758c731af933065cd8cc0a0cf300c2d9871f0d65349e58081671366349a832cc0301ca23cc35950638a9625645b05061878e11545b0505f980619d402b86b29cdf) (ReplayFast.packedGroup 6 0x2b665f88a7314263de463786571ef6320454286c31f1e36a40338fd91f1617ec52f8a81150e318c56c831b01ae390c752880521ba31cc4ca8e0714f631f4816800b0df2292c6b08f5d195639847e28cd71a9631a4684816d1de93a960338fd90d863e2c52f8ea5132a381c53d8f931f122fb46d08177020a0a5c77c4ea59f2217ec86e89ab1d492b667bc8c6f1ae6142c7238d9115b217ec27590250e1a0e7c6d98e411a5231146898ba10056401a56cd0ef24021bf47218d9b0bc233d45d08c5b1a5635b48de8de0a3ef3b3c73b88051b4a43748c8800b0726338c7d5814923ed491e50b8abf0cae29cc5ff8a5f247238e45438bbf17e22b2492385fb0866067456c8b2320e1491e70190eb24aa3b3c73b893f0fe6467c19684d115722fbc7bd8add161a491a92ccb0d24af405c1d990369d4b36843df8ea4a37b28ac66b922799d2401292ac72d24a63ecc8fd4ad98bf62afc32b8a7317fe2fc45648a8715b220143f990dd24aa29cc5f88a1300ce46f491352559cee48a442787771d320f2c3ea8f2117de3ee41d992251e5d2b6656c85fb157e195c5398bf1150a2b245438ecf0d861cb450980671f1e3e447bd8f791fb236a47718e9912fa3b6406b80c7132a08846d08ea521b92b662fd8abf0cae29cc52f8bf115022a1c9298ecf100a437491487770e7249228decfd923793a960ae8bdc9db32ffc4448fe11eee3db47da903716162c245868c151c22193c3e083051db2230c4a28ea49db3410476c8ad91d4d494e5f88a810d86019c7c58fd9249149366b48b1b2499493e9279024a4a34094927c313203d4906663901ea49b49345a38bcd2002425467c524da3ea42ac9088a17249a098485587e523ba2cf476d8011197617ec812524da3c249349208e0314da2fcc8ee8e390abe459450980671ef23f645f99243193e477c5df91910df248ec721839521de13ac9219073193d49366e18ccb19f133b61f88ceca497098471452499d323b8c4be8a7aa19f06d40158b849c8b13ac7d58e4521dd437687790dd09d6433c81252478036404a922cec3112e3b22921cc1b0a623b8a920ca6d247e370c6658cf8a47f050c4658de6a47b0e54743523b967a30ec4c68ec6a22f307c72e91171bd5446660f9119205d485688b90d2a3eb47d491c922d242a2c6c6b491dd2156484459e91e523c148d691a8edaa4732c6c910523796762f4291acdf500162f4a919cc95004e3782918cba10c862f62917cb2d1d5d48b66b48b1b241f483c7095215a3ea485458d9220a42b47d490b92149fb72b74586831b0da241047ed9010a4572c8c75d522994de2afc7678e770fe6213c913cbf717fe2b247bb8f7b24023844912cb0d206d488e68185e2a4432a046b490d096d72cf420d8ba316d6413290fc6a31c8148765fd9200a43709e43518bd3243336fc64952178bf6482465d8a4b1bb9485690a8d691c0642ac61b91df21de060c55f92171636121c6e18ccb19f1485e90b872d0bf63ecc90491fb1ac2327c42286a31925485e50b8a6d163645946e18ccb19f141666019058a36b2e748da5207827a09f47d350aba15647aa90acd691c7247748ef8bbf242a481c9065215923e17ec6928d610bf635a471c8b19162e21147828b3d186e285c536891f1a4a353490a8d73209a26348f98e42a42b2cf448f8d2519d20c5c6a68c3723be391c50b8a6d23ee4134845898d18fe390c5fd839524020d647428ae31d05484e66891eaa4233284907d0ab2001483648f920b8bf63492904c91f1a49481e71c8b19162e1c346b08f61186e2cf43e19048a1a333446e151f397f648161ca8f1ca3eb35a48fa9205199633e48f98dbb21a148165a391eb212a33e2901cc3904623ab2900c3951ef147fe5ce8b54a3ef213c17d83651b2236948ab8d3b1a55476e40291daa1a335a45378e3923be2efc8ee8e03083e434455f90eb1c0635a420f8abf142e47e48fd90e9193d43468778d6918ce2c6c4f88abf09c610cc2fd90d1061643748fb8805193e3b3c6e791faa3fb06c46bb51fb983241a28fccbf714de2afc19684d11c0a2fbc7bb8f7b1cee0e54584884f206d39061b48e409b77247c6dd51f793e234946b08845073e36cc386835f1c8231146218eb91ece267408e8ba1200d465648f84e30bf646545f14e45977e320c0a4858d1b4a391440282fb04aa2f528facd6923c6332c67c91f323ba2cec8f251f39c262c6c80051f19ae60af46cb8c2d1a1d47be1858fa6a3db2c6c84851eb979a2c6c80051e9a05e479e3889030a3cb1d3c71451e39ad247846508ccb19f22c6c80051e1a182333a8efccd1211d477634683fb1a2a37dc7fa8e091c722efc8478cf91ad2332a84acd69199541e683c8a3715162a1c84a51db85f639a2859c00d216547664028e68a3af144473451d58ffa2bd482b51d386363ca28e8c4d31dd1473e6218e40a39b142c6fe8ab3192a144c5d28d76a39737246df8db0a3933f8c76551c7906e40828e2cd0b1b61470e2208943236e3edc73f51c1934e39aa8dfc09d1d3146f64ca8e98a3772fbc79751b99d8e1c328dbc513079236828dac56f16a946ce28983f51cfd46c662c905aa35f46145de51ad95962b4413351ab9816049409b8e11161a36828d4cb7716f23ba28d3c8050e4a2f728d2ccc716a9468e53b8abd206a40cc6078c0d024a385c7958da11e9f)) (q (ReplayFast.packedGroup 6 0x1f0c8254d6f9b1a36545d08d6e96a317ec812518d89c637246df8be2a09730dc8c6904a96d7346486a92171bc52d2668c85cca4b7351c6b88cdf125a36f2900cca114f62a1c5408d87177e34145a98d38972f36cc63482fd1f3a36cc7d38c69172e2dc27c5d1dd1f162cec3f28261197e32ec0088d8a9ff72e8404187129aeb142c57e8afb1aea2e947fd4a7b94f62efc5458d871a0a41ba53dcb4d1a0e432a69fd07f1ad9428e59d8ef50e023b7a690c6431d61359e2fd924ea1132dec5bb8cab1ece020c6844f8b8d1a0fec68a8d190b9a2fcc52f91f51dfa382456c91dd1f162a1c5408a731b0e2efc6828b5316ee2de45bd8b7d1a7232848f08657157e422434683fb1a2a34642e68f8b1b0e47d477e8e09150e2efc5e78a811a0a2d4c69c8ca123c217ec32b8cf917522e9c5be8b7b16f22ddc5398bf314be47746b385fb17e6493c386839f197632e4690924719ba306c7c686031d323b8c63f8c6112fa428c7fc4d67a1de359c2fd8abf0cae29cc5f98efd1c1231fc1e289951ff234fc9238cdd1836437477e8e091c1609146d58d6d1a5636b46c84d679c8a3a647038c1b18c2336c66e9247197639846b38fc719ae39046348c4518862e4c7e48b8b14563b248228e3518fa480453d50899bc6307c92a90891d9e3a64771893f100a31fc630897d233e36347fc832d13723acc7c68fcb013d29ee39c8a7a9c8b180c3bb8e05245134fe65d8d3f204a2c9c5918eb29f1b2fbc6378d709f171a341fd8d151a3217345f98bff14be47d477e8e0915b23e2c34683fb1a2a34642e68bf323ea3bf47048e0b1dfe477461f8e5b1516361c682906f23c229b47c689211c8a17ec9278cbb14963772722cd2f1c8a2fcc92d8f1d072a38d491d86f91bb9496e59e8afd15f62a4c5b68bf31c12382c84f8d910f86496c27f82790a1a2d245dd8e35187641345b58baa9c8b441c0ce8bd300160e4c6c984330bf63f2c6b08fd1204a335c5918ff31f56391407887a71e3a31bc37e83951c6a2d446c88d2b190e325c2f08ad1159a382470583fb19ea0ddc5158c9b1ada34ec83f8365084a469c7448d8d02ee0c447fc4e4595fa2bec5f98e091c160fec84f8d911c8a33bc25c8bbb1aa238d45d1848322f13e365368abf07f6345468c85cd1b0e34148478cf915f62fcc5ff8efd1f1a29b455f908f19f22bec61f8d151a3217345f98bff1dfa2cf42fd91850bf6493c6748cbb14962cf45498c3f16da2f4c27f850d1f123c628c2cd2f230a1ccc12590dd1e3a39dc7678c09183631bc37e8395041218141e583650a221dcc3f98f3519b6337471a8e071576403c4c68c611f2e1c4c64682951f5e31a28c2ca6d157e423c67c8afd15f62b2c5668a931a2a34642e68bf31dfa3824705909f230a13fc13c850d19ba306c5a48bbb1a263a6471a8d910c0630ec5f78c6f169546165368bf3230a2eec71a8dd324761be27c6d107033a17ec6a78d2f1f1a1ccc86e8f1d1cee3b3c6048c1b0dfa082430283650a221dcc3f98f3519b6404c1ee8f3f191a31a46d983931ba53e362fd8433033a29b457e8afb15962b345f98e091c163bfc1fd909f1c8a2eec6898e351b22374c2ad800b0726364c6b0902516463fcc7d58cef097235445d191789f17378c6128c1f157a3e2c5a68b53179a361c68290cb1a724784536923e9f172efc5458afb1b0e341483791e10bb229b48448e991dc625f492e8e771d9e24fc28887730fe6467c4028165065a134440e8f8b1f1a3fac5f78ab91d4a29ec8218add2026438c522864f1f2d497655e86c30e5a3e2c7d9906914f5435655e916b8e66279c8b55089957a250c3018fb31c0a45aa6dec4eb1b7a35f48444b5196a205242ad90d4a4b72fcc5e991850df22eec91d8e349b0306745e98b61801617ec6b0924e9c8b382c1e289951ff2364410e8e449a9f17ec0ce924f1976292c5e94b49967a2d245b684250faa38d461d898d16d6412c8268d4f16c231546c04d13909e39dc74a8fbb01592eee1ca8bbb17db3efc03d4f8997463c4272dcbf31c121a341fd8bbf169a2d4c5bb8b7b179e2f3467c8d871a0a432c69c91e1249a29b42af8a1300ce3de42fd8fd918de490c66d8cdd248e32ec7308d67204a493c59190ef1c8248046228c431d9238d25a5cb3d0f863b1c824904b209a13c47e58fd10f862cf45a58e5b0e262d945d08ba316e63f245d5827d143e14ac27f85e2a0df41bc6504f938162469a77ac21d0b1a3eaa752ca6d1cee0f2c7bc4e458b1a461a8c2cb3d1c12382c4ca87d51b2238d43e18dd3187646128c3d1871ba52b668ef8bbf19a22f3a923ca4b17a5493655f8a6d0286157c7675163957e29b48b151f5a3ea493458d9246950b32ac7614bf194be263c60f8bf11502434c771897d0faa265453d905d0e714376399824b1e3a48e673b83cb1d31491e8ee8d69199633e48008ca1248e478491c8261167610cc65f8cbb0022362a8fbc1371c2141765398bff15062b247bb8f7b206e2c2c82e8f80a3df287c8f752479ad248e42198a1714e62ffc71c8a87177e2fc456491dd0cae2afc2fd9247183e306c6118e03193e0f748fb87331e523c747678e77100a1fcc86e8f35109e0d941ca86fd24b147de1ee819d0bf62afc32b843314e62a1c5df8e471ae647dc1ee819d08662a1c5df8a850d863e3c7c88da915b2374c8398e450725) (ReplayFast.packedGroup 6 0x307c94952979a5e0a0429a8fe513ee352484952958056489a949d1fb24914a466ef800b1c592eae7048e0b1dfe31bc00683ad1c6a33fc61d83f10212316c7618ff311b604e46ca8ce319822eaa5eccbf314ea3bf47048e0b1dfe345450992811ef238d46378535075a30ec6978cff18b63fcc677802b1aa2024c5cf8bd90c7e04e47644e2186e615ac6d04e9588fe24ec74a528f96ee24d47528d8990263622907c91f1bbe21146d85275a4ea285c9078d691c7247847c5927f1c06477c5df891f0bf640946b08845250643bc947853514ea1cb45098fb31ef2303493b8e20a51f49e46e18ccb19f14a36674928b88be3abc6be928980563c526efcd611bbe335c0158fd4a50f2f4c7e4c00b149635846ef8cd700563f22942c6c30e5a3ecc5528da0a5074a0c93c8dc3199633e2941ca13250236c4721528194ea00345fd8f78a3b32afc09591d8a4ff247c2fd90251976292c5de527d984a29d45ff8af30fb238442689032a4f7204c64b5279890e458a93bcabf1196121c81752759ad24842907cd69241e49cc8f0927519f235a466552759ad2477c5f98f8b14ea370c926855f247e284c0338e031ef23f6429a924321de327c27590729a9714d45f74ec99d863b242f48d4aa4e735a4908527189c601a421991e50bf632fc5b1839f1a063eac5d885e2a4d71ccc53b926aa4df4114634526d8e662fdc53b8657157e3c74935cf2910ee39da934ca710502334a933caf71e692aa67678aa9205d49965948c92a257009c89650438d46324a5bac48722413e7e5288cab0e023e7c7648b751d853e2e58d8f8aa4c736ac447915d0a0e498a8ebcabf1cfa2acc55b91d6a3eb33748fa4f1f9b56223c368915d24c7282455951f59026374c6618daca02716545aa4cb7986e32da8eec5fb1a4a1c3465c8b7d16ee35c43218ad71ecd3e2e7c591dd20262cec8f25013a02647d477e8e09169a2d4c34683fb1a2a34642e692011b0e341450b8b7d16ee3e2c56c91dd23c2498c8fa8efd1c121a341fd8d152026285c68c85cd240247845368b7d16f22ddc7c591dd123e17ec692870d073e32ec6b08cb9196a292c4228f1f0e662f4c24887d31ae2394c6378d8d1e3a476c5fd90431a5d3c7e77e8e09123e17ec6928d61108a32ec5258ce908be0e7c65a870d197229b455f8b7d16f21a341fd8d151e3e2f4c24887d3225629b45318a6115262df45bb8efd1c121a341fd8d751d4a480c71a8bfb1ef231bc6b8512b9426394c6c6880523b639a4697835d1b7a204c7524f1f9c12382c77f8ff3174e2ea46d5891f0bf63494674845f073e32d43868a6d157e2a4c5be8b790d1a0fec78f90ef225638247058ba7175236ac6b68d2b123e17ec6928d61108a1c346558a6d16f62ddc34683fb1426019c90e8fdd1c6a30e46b28ea522f2499463786fd1d92316c67f5265909e3a145718e82a2573b3c73b91db18ba0d946c690111b29498e6f190e324c635bc48f85fb22563492931ce091c163bfc7f98ba7175236ac8f08a6d157e2f3c67c8a930d1a0fec48f85fb1a4a1c346748d6108be0c5c4228f1f21de498c3968a131f6648748fd8e3519b630e43518c92a4c739dc8ed83651b1a455c6ca526184c60b7457f525f9f6e27ac55950e3890e107c57f50439b6238d26b7c73314da458c69c8bcd1ae22fdc6378f1c9aeb1f1c3a98f7ea023188c7294db9973a11845da4e6b98c227b4735847f1ff1359661c8c630462359278fce091c162e9c5d48dab1ada34ac65c8a6d14c629845498b7d16ee1a341fd8d711b7a31bc32182cb18fe204c67f8e351d4a30cc5fd8f7917de3c7c509863b22c6365c18d8f94a3b72afc8ed50df96fa2de462e88051b1a04f47d881a11dcd2d863e38d3f8ea62bfa809d013142d3e2e58d8a170d1a0fec68a8f8b202634645a68b531a7d43160868097218933d66118d139d3225f47714d3f8b9a341c85f4b6b94962f947308ebb1886487a752cba9174e36ac7058d911ada34aa809d1f51dfa382434683fb1a2a34642e692011f162b648ee8bbf07f6345468c85cd1b0e341484b901307f6345468c85cd1b0e341484b8acb159a3bf47048abf14da3a945b583fb1a2a34642e68d871a0a425c63f8f891b0e341448f909696d72dac5dd8e3503223fe469f8d1309da485c6f14d3f9a2a34642e68d871a0a425c5368bbb1c6a055c1188acf159a38247058d91213e18dc0bb8ef91a56034469f4b6b923e0fec68a8f889d4b0fec68a8d190b9a361c68290971dfa38247058d2f1d4a2dac1fd8d151a3217346c38c7f19e92dae5b58b611c592dae6f184ed16d6204c47a86871b2238d45fd8bd721bd2dae68a8d190b9a361c67a4ea59c12382c7528c7f102623d43438e3516d62fec5368abf15f62b2c5678bff181e302474782bd12ee18ec6dc909f1c0a2fbc6c88e771d9e07bc36887f320223ee25b5c18314da34547048e0b1dfe2dac84f8d911fe63824705909f17f62f5c5368abf15962b3c6778d75185a3a3c31d8e0517de39dc0f789ab0da235bc67f4ea5830617ec812870d19d2117c6de5013a3c22cec8f251e787a6479c8344b4b9aea33ba5ddcbfb17753e5e6b088451d713e262fd9025232a35848438845211546161e58f1ca2f331fc70483fb06de159c7fc8e3513da469e61c8eb899eb341467a8183211621146b08b5099eb46548834c97967a)))) (q (q (q (ReplayFast.packedGroup 6 0x34243fd8cab1e014a5e56c8d691dfa1a341fd8d151a321734900873323c24a5c8cb8ad91ad23bf434683fb1a2a34647c58a750e662d345df9083229a449c6978e3523b2363455f89e70e6638ac09e8bf31e3a31bc27585fb1ace0e7c6748f9b240e117c8398dd70bd23ac2715cde30bb245a48cf5197979a361c68290bf249a34e293fd27f1c123bf48cb922d244235a471590aaa1a3232c868527f9c123bf4910927323c235a48559197245a483c93f8e0313ce2afc61b90e50d46327c8fd848719a2370a752c2811ced49f6606902ea51f060c903839f2411460e55f812b2305465e7048efd24e6483c8cb91e1244235a494790aaa4eb17543f28edb002207cc65d85fb219e337a8cbce091dfa35a4399924d1b86332c67c520fa41e285a795ca871ef63cac26891972069483e90792750e9e46840088cbb197d483e907868d07f6345468c85cd151e49d493e92211b0e341485f868d07f634547c58a871c8e2efc68c82611dfe3fcc6778ba71b562b645fb8a7517fe298c75282610bf6409465d92a09d4b378c4c78ea502ca0cb42fd8fe91a9634bc5718d88a4fb483c7048efd244136268d08ca719bd41c613085fb20e13a9655e8c1f15922a948ac91fb1aa2186c5828f3120ce305286fc6871b322f8c78a8b2d0c0e3aba907d2750d1a0fec68a920f21be421c59c91e4a1bf483c86f8efd24ea3a947048bbf0e9e468465784d323513a9686f8efd1c122efc5a68bcd0d1a0fec68a8d190b9a361c6828d391c163bfc7f98cef174e36ac93a920f15b23e2c7528d8924ea483c3a791a103e632cc5de4d899bc649846c49131065a3fa44658e09177e382c77f8ff30d1a49f46ca87e502ca1d3c70483fb23421c040088cb517ca40446c685790186456c7358c7f17c540465be8b7920214a7e6279006a41f437c77e8e090d1a0fec68a8d190b9a2b647c59275241e1a341fd8d1524ea421c130929ea41f2efc5a68bcd1b0e341469c90bf04c2483c9508cbb197d483e6f18e5d065a352c6978f8b1c12382c77f8bbf174e36ac72e832d1fd2059457185fb19be32ec90752a1949638b294fcb391c514a768498fbf0e2d4a6e57b8fb8a4fb2af457985f924fa0c1473f52999e8e1a0c7a74fb193da1fec7d852919b164a260088caf1976337c0da92889a972fcc53a8d4a95c72af47f98c870ade36545799197141239c28bccc6110fa3fe43fd8fa69acb32ec907c011234136261b9856b1aa13a8e57985f91cfd2e4e5c9904497573ecc7914e2b967247928e2c7e51b154a3e59c924aa3431f9476e5255834e494286fcd6924ea42ac59c924aa4eb285c93a90df1dfa382434683fb1a2a34642e6920123c24a5c55f8a871dfa38245df868d07f6345468c85cd1b0e341456c8bf71f1629dc5479255050214d47bc8a131cee438c3a98de323423a9292acabf150e3bf47048bbf0d1a0fec68a8d190b9a361c6828b7d16f62de45bb8ad917ee3e2c53b8a8f1a5e060c92a90e30ea6378c752928f1026471450991d91cd2363462e813d1dce357c75a52558d1a0fec68a8d2f03062afc5438efd1c122efc5be8b7b16f22ddc5fb8f8b14ee17ec6928ddf073e236c65a9255142647647678d8d18ba38aa86fd22124e946868d48cc31779471694092551c6a47142564e2b827a3b9a92ad2811ef238d463788f51a114a165fb8a77150e284c942861b1ef54a5e704868d07f6345468c85cd2402478455f8d871a0a2fdc7c58a77151e2a1c85f8657252e3e2c5408e090d1a0fec68a8d190b9a48048f08d871a0a2a3c85f8abf0cae2a1c5df8dc30bf62df45bd8b7916ee2b6467c8bf714be29dc27592550bf61a341fd8d151a3217346c38d05217e3e2c9278d671bbe337424887d3073e236c60d8cb51c56284c03392811ef23f6471a8c6f23423a62715d1d91c56363292acde3183e4954767893f21be318488c5297a1de459e29a916717b33f940334e2b827a38aa72dc18310262f8a927d24f1976491a8ddcbf714ee46ec73b8a131ef21f2c7bd51bb97ee29dc0fd8a47237549d650b92751dfa382434683fb1a2a34642e6920123c2396c34683fb1a2a421c5458d190b9a361c6828d3917b2384c61b908f19f23e2c53a8abf252e0a0429a8bab1066284c7348d49212624fc3b990e513ee31843518fe519b630146068ea2a52f2a2c77e868d07f6345468c85cd1b0e341469c908717b2384c7c592971a5d396e93a8efd1c121a341fd8d151a3217347c58bbf169a2f346c38d051a72396c77e8e09177e2ddc34683fb1a2a34642e6920123c23e2c53a8ad9157e362477e868d07f63e2c5098067250238d47048bbf0d1a0fec68a8d190b9a48047ee91e11f16483c87785350502247c704868d0bf648246b28d611d4a21148bc8e8515c63a0a6c4d2791bf249a46f18ea51b1234ba72dcefd1c122efc5a68bcd0b9a361c6828d39217e3bf470485cd2402478453a8ad9247e396c6f14bbb977638d25d5c53515a22b2c53a8f711a92248a94bc18315962b3c53a8d15252e38d40068bfb17de18ec6918c7f1f114a5e0c188f51f112f665f98efd0d1a0fec68a909f20d62bf457d8a8b15263e2c53a8bd9252e1a341fd8e091a2a346456c8bab0bb24a446f14bab8d1a0fec7c58a7523b2363455f8bf31c12345468c8a5f15b2382c73b8935034636445d58f7909a21ddc39c92911bc6) (ReplayFast.packedGroup 6 0x247c2fd92091ac221149538f9b175248045df868d07f6345450b8f8b15b235a494b90830bf648246b08845123e352477e8a7515962b3c7c48db117d94a9e69782810a6a424c953846f13ee42747f292a517f6480c71a4cef95b2378c27f8bd30016358490652978d1a0fec68a8f9b175248045df8a1717e6318c5438d190b9a29ec8f08a8b15b235a477e8f8b14ea382c77f8ff315a22b345329297157e41ac84f8cef0d1a0fec68a8f9b175248045df8a1717e62b646b48f8b14ea352427f9287253933be6f191670bb234bc92e85fb09d62f548ec8cef1cee3b3c6c68d910346317447488791b2a3b942b781a119d2337a900ca171c123bf47cd927324024a148f092711c123bf49399201250a478424f8d6923be3e2c5488cd117e636747018abd199633e4800929321de17542fd92891db936767048efd24e64a148f0907124014a1655f8e091dfa35a48ef8f8b14ea480494284e31b3a380c867841f17d6460c7528da51f2e43ba867ce091dfa48045a391eb212a33e26ced2011b764a167048efd24022d1c94291eb212a33e2840c56f19ae33a418b91b4a5572f947864cd199a2384a900ce091dfa49cc90091e11c123bf49108d691f9242aa941cb3923c9398e731919099472f9482150ad88ae42b293ecb390e9e2e027e4cb39249548067048efd142e35a47c592011aaa2afc7e48e0321a249f42438dc3199633e293ec53514ea3a943968a131f6649f47bc516797e617648b34fc99c1248046aa8efd142e48846b491df1f1617ec7e4922d1bba328c9044fc9957e298c5308bf31a96459c2af8f24a403382477e8a171ad23e2c900922d03063f246ef8e03108a4a0a900cd6924023e6c50b8f8b14ea48fc70184ff250d48066e18ccb19f13f267e48ddc9f373e6c50b4cfd97c633f475a4ab9988e324a5eacc71027a2f546c64f9b9f361a341fd8d151a32173455c8efd1c12480495591e115b2420455e90711bc542067cd868d07f6345468c85cd15723bf47049201255647845a98bbf1b0e34145438a9121023e2c6a48f9b0d1a0fec68a8d190b9a2ae477e8e0924024aac8f08b53177e2b445658e0b1dfe29d45f982611b3a1a341fd8d15157234642e68efd1c12480495591e104c217ec8d0801103e632ec8678cde9b3b34bc29a91251f7e41ac84f87171fe6385484987571b2a084c55d8af51b1a428467f5081a10247b290cc19d24323672840c74f0bf642046f850a19c4e423c67c8ccb211a3fd477e8e091c163bfc7f9802b06ee34bc6ca8e152142426a955cabf1f364aac55c4d5198ae401a677c9351a9f13b473b52ab8d1a0fec68a8d190b9a2d4c77e8e09177e361c6828a8715b22a447c592ab1f16352434683fb1a2a34642e68b531dfa38245df8d871a0a2a1c53a8a911b7647b45f98d4f25394aae6f192ab0bf62bf457d8efd1c12382c77f8a7514be34545f98c1f0bb2459c69784eb22d641ac7f98cef1aa249748ec8e771d9e36340d1893f1b2a44642b78b9b16aa3184903822ca55747b4954c43309c617ec48f9209073e3e9c6388d4915a22b3477e8a751a2a2f546c6813d1a5e0a0429a909313ee3f945fe90e497ab04ac40291d917aa3e44361525d983e019c7ec8d1324ba3b8a953c93509da424c73b8fbb0e2d4a7669782810a6a4a725f6cc7f1c6a431c5fd8bed1a454a4e52f8e1321f6307c949519ba33640ba5f3ce5b17ce468255ccab904c246840088cbb197d4a4e6a585c10c060cb49495071833a41c2952cd2b1b2133466689000a5472fcc78e4ab99f36478c55f8d6915b2477c7c58a7515724a142718dbb1c06107c5f591d91d4a36947cb90ee95733e6c6b48b4723d6332c67c4f978bf64a3a5f5cbf714ea284c9408f791c8614d461c90ef17d6247c2fd8f9724a14a166b48ccb19f240045fb8ac9157e477c7c58a7517fe2d1c7358e1322ce43bc6c08e03183e4a14767893f0fe6467c19684d115722fbc0888f7aa2cf29d48b34e6ba00247ac32b8e129f373e6c50b4d8995ee2c242114ea594ea3a92571cabd23f54a862b38d969baf04f413e8ee6a4ff48ec0cb81831b613e6e7cd927f0e9e32fc65d8011234144ae89c8c21206a2a948954f019456251c7b35197979a341c69c51bb957e458c8dd8afea41f12b46858eb8a4ff1a341fd8d151a32173493f920123c22afc56c8d691f1629d4907846f0e6635248cb8f8b1a921a341fd927f1f362b646b4920f030617ec6928d61108a36c486451979a5e0a0429a926921263c745df8bf7169a2f346c38d051a7141a666d8cf89f3749fc56c868d07f6345490792971f361a341fd8d1524fe2b646b48f8b241e2d3468c85cd1b0e341485f914d1a5e279c8348e2b232d41a634683fb1a2a34642e68d87179e483c7c5927f15b235a494b8b4d19f2341485f914d1a5e17544f3906924fe1a341fd8d151a3217346c38bcf241e3e2c53a8ad91ad24a5c5a68b7716f633e468290bf229a34bc6a485fb0fca17546b3870d073e32ac78050699bc6307c55e906919b6495465d801123413e6e5df9087210649d634683fb1a2a35a47c5914d1a5e2ce493a4e2b9ace32ec5258e2ca2872bcc5609142a4df166c62a8ec09e033e946d98bf304960fec78e90c918de34247808c7f0bd2166c60d8e0719b6337463091ef24dd465e6f1898f1cba2bfa780cee31d32344c6308c7f1ff2)) (q (ReplayFast.packedGroup 6 0x2de45bb8d0919561cbc75a4ed9957a44aa797cb7d16ee2cec4064cad9f3634042f08b7b16f22ddc6568ad319ee25fc6848cab0e5e36b2656cd330baa3e6c68085e11fe232b44bf8ad319ed491e6508d01163e2d4c5a6913a9a67382c5d48ba71b5635b285ecaef185642f2656ce0b0742223c6398d01163e38e477e8ba9174e2dec5bb8d09195a236c09e830b0ff634b47ea8e011a66321c36e913d1ada44e469d88c12182363468e86d701a237ea860c66f0d762aca8a1c8d1228532b65bd8b77195a34228efcac10db242ea723cc530e42444c704c70b1d3d388e6508b4919f240026cfcbe91a521782679ccf32059333e6e19001194233748388cce95132a04544900123d632847e48cce9a572cec59c8ff5215748846b490aaa14b3b1c37c8ddc9c17382c8528f9b1a56367a6eaca3720ef1f9c68290771c463752705ce0b1c123bf4723908da11a477a66eca63142d35e66948b1f963e35e47cd4ca997422cf465c8712a127285c8498ca91a2a370c67c8b491a2a478466e8dc31c6e43045478d1519f229b45f98f2719963f946b48efd1a5e0e5471a923b0df238b266ed2391a2a34642e68dc319f229b45f98bff157e3e6c6658d8719b633746b48d050506491c6978d39197639845e69025222a2b2432b8b23190e31a46468f2f0cae29b452f8abf18de1bf492992291d9e39dc3b985110c0a3cfa797cf791e422fbc5098f2f1d9e39dc56987f306ca366c7dc5239983634642e68dc319f229b45f98bff157e332c6c38d691a0a34bc69c8bcd1592195c7228e99132a1f546898f791e422fbc50983b31e5e3b3c81b87f3161a3ee2689cbf31836195c7228e99132a344c7718ac914da2afc91c872d1426019c76c8f7a9b372c3480a52538e66494c2858d9b184641aa91cca6d17e648e2921cf950d85424e50b8ca923c234547cd8bf314da49343998a1300ce142c6cd8f791fb231bc84991e117e6157c92680671fb2490c5368a131ef231bc68a8d190b9a1ccc6cd850b15023e6c84f8bf324863de463785e11eda34547cd8b4d17d236546378c2315a641aa6cacdeb1b2a09e42fd8bf31f363b8c6f58d1318c23aac6aa8e091ff22b4c13c8d9f20820b9c6958d6d1bc20bf47314d95993e35a469786fd084a41aa84fd0ab23d635a467c8d2f19ba1bf4755909f20d5424e7018d2f0dfa41ac61184251bd5427e6118deaa0d717846cf8cf7174234ac6b68de1244f314c515922719ad3aae7cd8d9f084a374c6958d6d00161be46f08d611e02335a654d1791a2a370c67c8b491ace32ec5258ddca49f41047f583b2a0e7401c29d5179942e47842af8a811a2a3e6c6cf8bf314da493468c87331426019c2858d9b1ef23f642f08c6f248645e48f08bf30abe49340338fd92486345468c85cd15023e6c8398efd249e38245368bf3249a284c7bc8c6f0e66366c2f080671fb23db4285855f18e6367c5a68be915a6410467b8d2b1ada32a46f58e07184621f46f08ff90dba314c3fd86b52462037c755524fa3d6493c67c51799bc6380c8558c9f1dfa30fc5a68c4b167a0a0c7048be909d64954386839f19d248ec71a81ef19ee2e840158d2b1ec640146b6836d18a645e46f08c231dc5493e66d8cdd0506493a892d009019d41ce6b48c9f09d641ca954cc4117423f4a5a4cccb1a32378a7f9cb491fe532a663f81191fe21f0c6544ff39a72361c6824f9b96363e6a77fcc391ec9474665791d09f170c7c5f14da380d2368a56cca7717ee447289fcaf7227d47f628592331bc22e948fe4b4b9bc230b464a923308ae3d3a532cc311e9d29ee59d8bd0a32f2ce46f25105983244128e0c64b238148065618a7517ee107c9004bbf99863ba2554cac3090e2aa2900d26b1e3933ce67985e29f371a341fd8d151f362ea49008bbf142e34642e68d871a0a465c5438a7b14ca4784938909717e609845a58abd15b235a477e8f8b14ea382c77f8ff315a22b2c95491251f362ea49008bbf0d1a0fec68a8d190b9a2a1c53d85fb232e29948f08261093e4a2476e51259a5e14d48928fe520d6427c4fb8e1521261d5c6ca821315762bd46c690a119fd4aa66a48f8a969748047cd868d07f634545d48bbf150e34642e68a7b14ca478456c8de3232e212424f82611dba07cc6598bc894cb2afc8cb8f9b175248045df868d07f6345450b8d190b9a361c6828ad91ad23bf47c58a7515a22a2c5668a65086601a45a58de32552425c5f991670bb249746978ecf23b22f5449f8d8d2232270443c8ee518c239947854b4ba32e3e6c5d49201177e1a341fd8d15142e34642e68d871a0a2b646b48efd1f1629d47058eff1fe621249438d2f1bba0a0400586f9149635845f28cd7190e3c045a5909709c6247c6498be3187231fc5dd4b4b8a6a29d45f991251ef22d2c1ac84251d0949d61548bb510c21dec7b351e79832479a94bc7e50bf64a2476d5197a4021a341fd8d151f362ea45df8d190b9a2a2c5439197252e49d49419082a4eb1a341fd8d151f163e6c9008ad917522efc50b8d6904c22fcc77e8a751c163bfc7f98ad11596352493a906b213e389c3f2826116723b6c2fd92889c4f34bc29a8fe513ee385484987571b2a084c55d8af51b1a33fc1bb8e26a52f3e2c7cd92010d1a0fec68a8ba9177e285c68c8ad91ad217345438a7b23c24a5c8418cef157e3bf453a8e0b1a92) (ReplayFast.packedGroup 6 0x3ba47288e4d0b5e02bc6fa85d51db9357e6788c890e4a39340578ee91abe394a850d0a11fe13896705913d0d4234ea797ce0b227a34ec7278af3158234cc4478a091ce130066008cc3898644e28c7ce0b1f3644f48418d3b1a66223c59d918f1986382c6808d870b9a3cbc7288f9b0bc22b4c67b8ba1167644f48418d3b1a322df45bc8b770ed61fac2c98e4d052a1a040578caf196a362c5938ee69987330c7058d011ada17845d48ba722ba47447f84cc394122aca860c60117ab0c546fd524b911e2bc48ef4f2f9c16463c7cd8d010bc22b4c67b8ba1227a420c69d8d870b9a346468a8bbb18fe35b469983a117522e9c3218f2f019e492c89c8bd51fe213d48608d1ca497131c6299008a31f382c7cd8d010bc22b4c67b8ba1227a420c69d8d870b9a35b45d48ba7190e1a844f591391ca2314c321918ea4cf30cc577888320af04fc82b50c181a237ec6bdc6d91af532c637e90bc97ab382c59d913d210634ec6c385cd1a662df45bb8a1717aa42f437e83ad196239425eace0b174e2ea46808f9b1ada457468c8d33111e17845be8b7916ee33dc5ea86a11742164c86092630d0239347288cb51bad420e6c385cd16fa2ddc8418e0b1f3634042f092671fe2361c2e68d191a2a0fec6b68a9317522e9c9258d870b9a346468a83fb1526330c5cc90f89987346468a83fb19862d5418b8ce9197d492e89c90f91c162ea46b68ba71a6645fc64a8c991a320af450b91531a6a492c5dd8c7f07422e6462d83151bf6321c1ec8e5112fe17548048e24a107393c59d8b9d0b260a546578cfea4670eb45fd84c11866365a8c7d1251e5d330e5498cc2a4cf382c50b8d870b9a34645dd8d6d1a66499c59d8cff1bea16bc8d452679c9e499c39090b31a69499e50b8a7517fe2de45bb9267220647447748b690b5e134c6718d93231d499e5d48ba72272308493381b1193248ca933cabd184a34cc4f38ba9174e34f48188c99026e499c64a4cc38a2e43e28e8cb7916ee474467f4bbb977634047cd85e115a633dc1bb8b991b2a098465d8e24a53f3d6494f51f59a6a34ba8a9cbfb001a454a925cd3317522e9c4a0917f225932b68a68d2ea2a730b445e915297772eec656924b1a6a34cc8598a16977734047cd8bbb15a6178467b8ba116762df45bb8593052a32bc67f524b9a023e6c5dd8ad30bc233dc5d08b3b16fa2ddc9258e0b23ea382c6808f9b227a34ec6b685e1179e33e45d48ba722ba45247f88cc3169147d671c91f517763e6c68085e115a633dc89e8d3b1b3234bc3b58e0b1f36340489e8d3b23ea2eec56985e119ee32b48418a17216634ca841caf318a634cc4478bcf19f238e48418e390fca360c4f58cbc9b071f94699888f1c723bf45be8b7921822acc6a98c891ca606846748cbea1073fc48418e7d158a330c5a4524b8b260a546748cbe9b3317546cc5083990e27ac6ff8d2e997b32f46974bbb95a62eea850ce0b174e2ea46b6915d158234cc4478d191c9e34d42fc913f236644b25ddce0b1a023e6c89e8d3b1ada17845dd8c87214234047cd8bbb190e47d42f08cf718a632b43f28cd704c21c346748cbb1eb200448418c4f24964012850cff121421a9c8108cbb00224682925cb691b15420e5bc8b771d6a16bc6fa85d5234145265d48ba722912eee7058d011f3644f469d8a09158235b4699888f0bc233ec5d48ba71776382c7cd8d010bc244f469d8a09158234cc4478b7916ee420c70591f51f3634042f08cf718a644f469d8cad1c722adc55d8af31fea492c6568d35142e2fec7cd8d010bc233dc8fa8d330baa360c6378f1ca49732fc92591bca10739c44838ff11dd616bc6b08cbe97772acc8ae8ff1198633c45798af11c9e32546f1885d1931330e5bc8b771c5a330c75f524b8e1a3d6462751f59c1634047cd913d1a7632b46b68d3307422c7c2f08bcf19f233ec71c8ba9174e2de45bb8b53169a44e48fa8b3b249547d63508ed915e62bc47278ff5192a173469a8c991b0e30b418a86011a0a37ec7538e2f217e22f42498c21183a3fc472f91f51bc53006705913d1a762b046b68d33111e2ea45d38c0115de42f446e8bbb158234cc4478c270db239c41828f3514d2285a5ddcc951932498630083f51ce12f56699888f17522e9c2fc917f1afe44b276cc6a11a66223c5d48ba714122b048ef8e711af732543008c98996317543f28cb11ae133fe76f8b2117a132b65698e0b195a34047cd8d6d227a17845d48ba719ee316c67f8ff11af6428469d8b991db2382c7cd8d010bc233dc89e8d6d195a33fc7f88d7b21422f5469d4ed99db244e428b90fc9db3382c6b68d3307422ea45d38c8f1db2394472783d90cba45fc64a8c99062a25046fd4ed99a022c7c67d8b53169a17346f18ed91b0e341493050a19c7242842fc85071cbd3c2e3a78edc9af72dec5bb8083174235ec79750f7a1ee32525eacf9b1a02178467b8b9906ee2f5288cd02d0786407a5eaccbf1ac233a4005831724bb40b43e98eeca2cf145c74f506b830a4562850cba9174e45748504cff96f22ddc67f8f9b1a02178467b906b18de316c6fa8a170fca34cc5bd8b7916ee3ad476f872f14f232ac78e8bfd1d8133fe2d78eb4a1432b045048d33111e38e45598e7f13d62bcc72f4eab95e2325276ccd3313ce2ea45d38ed89b2b09842fd8cdea13f1d3c8d0506b96f6))) (q (q (ReplayFast.packedGroup 6 0x2bbc89c8cf718a6190c8de4ea59a76429c66f870d19723a928d4ce0b20ee34047cd8d6d163e17845d48ba716a62d348d48ff1157e463c8ae86d11e3e27ac728912f1c1634047cd85e11fe22e9c5d48d6d22ba3c7c699888f15be3a8a897ce4f225e34cc4478ab715be39fa897d12f12421d4c3e38ffd1796247c8ee512f9a661ccc73b518f9c1644f48c78d3a9d4b2a4c5be8b771ae2190c87c518f9c1634cc4f38f9b1a0217848d48ff1231e3414752910309da2afc5d38d6d175244bc5b088ef2066429c0928c99192a42e48ff8e4e9d4b2d845258e2ca3532afc70591a91a661ccc752913d20f634ec50b8eeb1ca232ec6b34eeb94da0d9473b51a9848a46a26bdcba9174e35ea83dce0b1d4a463c6828d011f3635b469989e717522e9c853907b1a023e6c8538b61149623bc6e987d31ddd41ee881912b16c20914477907b16f22ddc2618eeaa0f7394483d8e4f1e5f2e745aa507b850234cc3998a711ced2d866808f9b214e32ec66b4ea5a31e341475285af09a635846c985fb24122d8483b8b53169a41ea5b0ce2d22053a965bc8b771dd141ee2ec8487083e41ea8c7ce0b1a023e6c89e8b1f0bc22de45bb8b53169a285c8c78d3b214e3a9457f90bf123e40846b085af16c23fc47978eb49d4b382c752913d231e34ec68c9089142e2eec55f8a6d1a661ccc6808b1f16fa2ddc5a98b4d1ade3b3c3408c5d129632d48088e4c96c3340458f8b53169a2d82844cd0121123e6c2f08a17224e3fc449a8a6d1a661ccc55f8e76a113382c6808f9b227a463c69d90a719ae382c67483170e1a34047cd913d231e34ec7528b9d214e285c68c8d33163e2ed48598d3508c24222752ce0b1a023e6c89e918f1a76429c50b8a6d1a3234cc3998b1f0bc2393c2fd8abf1d4a17ec6808e4f1f36285c58f85e116a62d3457f90bf123e34946b08845251a449c87b528d969a340458f8b5315fe42fc48f8a171a3234cc7568c39216634d2752cbbb1d4a460c49a8e511c9a3fc4275813d224e4a3466f518f9c16285c6808f9b1ada2c7c2f08b7916ee2d4c5a6918f1a322df45bc8b7723ea3e6c6808b1f0bc22d4c5a690f7142e2d346808b1f16a62bfc85f8f2f123e2de45bb8eb519fa16bc5958d61204947d68fa8365034602c47288e4d09d617ec6eb81a10ed209fc6748cb924b547d65638a1714da34cc3998e76a31f393c2fd81a315e62eec8c78aff1fe242fc893891f1a4a35842d78ebea1ef2d847f84aff9a022c7c5a98b4d0abe195c57f51d1a16634d28b9caf122e532c68e88cb0a37f308c49091bea2930f648a4865d21ed42d613c902ca3a32a4c43090f8a41f2dec5bb8c39241e49ba658cb992015499e5bd8b7717fa2fec7608d34980334cc68085e118aa314c69a8cf717f607bc78e5073a0e63a7a695cc53173243f278fce0b1ada2ea45d38f1ea2932ea45d38941144e44b2797ca6d1a3234cc40982311ca247cc69a4bbb957e29b469987331ced34fe55f8a6d1a661ccc6808b1f16a62d344278df91a7e39da893cd191a66449c6998d01163e2d4c5a6914d216642fc1188d34a24f39441f891271a6943de69983a117522e9c6488dfb185243da712ce0b1a023e6c89e8e251a76429c5dd4eff98b63bfa853c5e106ee429a5ddce0b1a023e6c89e8e251a7617845dd8b9915a633da5ddce0b227a389469d8d9519d20c5c5aa4e259c1638945dd8c7f1a023e6c6b68d33074217845d48ba71e5e3fc48a48e0b1a563e6c68085e11e5e3fc46458bbb1ada38e45d48ba71802382c6958f9b1a0217847978ff1142e2eec6b68d331c722ea45d39267196244e439091d11a6a3fd2600cc011f3634042f08f2f23a23fc2600cc011cbd452667b914915762bc464a8c99218244e4261872118a628ac8e890b5197d45267058d2b15823e6c68085e11e5e3fc47128d6d1a66223c67d8a091ce245248e88cbf1c9e35846f1800b1c5942d694f870c9a57382c7cd8d010bc23cbc7f88e25142e2eec6b68d33111e33ec5d48ba715e62b045048e7119e245243b58d2b15e634cc71c8ba9174e0eb485e90b52272130c39091f49a5733dc76c9139098628ac7288cd71bc635840058e2c9e5f382c50b8d6d1e5e2bcc8c74f2f9c162e9c5d48d6d04c238943f285fb24c63cbc7058e25174e2ea46808d6d22ba357c33785fb0fca098458f8b7d16f22d4c9448d8b1a56393409e8d67198a3b9a797cf2f002232ec8124d5f9a66223c5048ab29e5f38e472f8b3b1b1538967128b3b04c238a28e8cb3b23a138967058d011f3627ac6458a17177635b469985e11c722ea45d38e2522723cbc70589eb142e35b471c8d5f1c162e9c5d48d011ada45745dd89eb1916389489c90831f3634042f08e511c9e130c2cd8af32141420e8418d051a66279c58f8cfb16a62d3434390bf20d638ac6f14d5f9cbe2bcc8c74f2f9fe2130c3908e5f1a5e42cc69a518f974e2ea48ae8ac117fe34cc4478a750bf23a8c8d9830519323cd46138c94a107382c5dd8d011f3635b489e85e117522e9c6c385cd210634ec8c78e4f15e63cbc4f58e511c4a44e4261859b21413cbe7058d011f3644f48418d3b1b0e17348c78e4f15e62b0468c8d6d1a66223c2f08ba9174e2df45bc8b771e5e45747f88d5f1c163e6c68085e1227a420c69d8ba7175235b48ae8ff1231e361c2e68e4f1a322de45bb876b11a2) (ReplayFast.packedGroup 6 0x406a5dccbb90bc134a669485e09ff33fe47214f8d94da3e32795cac51e5545ae55e916a9ab7319c6ad517b89a645ea695c5171a552e0659c8b8099f727ac67d4eff98823bfa8b3cc5322cd49f661b927c969b2d347b451998cde46628d9cac1236542ee56090ba9bf32afc6fc50c18d424302775cac71dd547ee2ec91faa3a72fe48e951d994e247628c1ca71230542de57b90b6a2bf0f248af5105957a4412532c45714c94a8e53692a2a33b29dc8ce50c39636430a672cb1d0d0e33945cc82a91dde16544778f671a2e2ca2672cb1d0d0e33947788d2b1bb12ca62bd8d569de308b40ed8ef1175a355a672c9d50af63bc46728d569a4b1d4c79451cfa39e3ae289dd13b1941433661b841b21992f1e71e8bc70bc12cce59985651a4a0e7c6b088451652324c59f8c371f51477e57891dea1ab363c7184f9b963a3e6a5bbca4b1a2e3a7a5bec5ff203d2f3e61081b11a7941de7b58dd5168e41da8bdc8ad22f63ada88ec58d06a23af2871c2a9163d44e61788e9299f71fac2e38e88a21b2cec8865247833a2cec33692349c4b30848184d33863e3af25a9c9f1204146a62608e929ffb068c73e5109975e3eaa675cb9d19d545c64778ce31a2e16bc8b88d56a1fb31445cd90fc9b3f2d346cf4be9969a2fa488490f89a372d3454582dd1a35382e5a6868d1a3644447f84e49969a392269dcd3b1c15427684e8e0a96af2d345ab4f05969a3c127d4cb4d1f5141de83b8ffc9e0f2d347834f17969a3c5a78dcb4d1e353c665a68f189f5b2d347d64b1f969a3da2784cb4d1e113d865a68f609c7b2d345f44dd59baa38f26b6cd6d1c1534062808b4d963a2d346808b1f235217346c38d0516a634cc712924723c2285c67d91391bc6438c88e91fb217e2b0c5368733179e33e45be8b771cee43546068c191e3a336c6378a47034e35c414a8ce92411435671291a90b9a361c682924723c233ec89c8de316a62d346808b1f21c6285c53690d51a6547ee5368c1f21a9447671291a90b9a361c682924723c233ec89c8de315862d4c5a68d01163e438c50b8a6d1a6644747058bcf19f246a42e68d3313ce33ec89c8de31c4a361c682924723c22b0c5a98b4d1a022c7c87191fb19b6285c5dd85fb227a1ccc71c86a3251e382c6808d6d174e2d4c8d485cd1b0e34145a68e25248e478458f8cfb2272378c8718ba91a66279c561912b0bf648246b08845073e32d45e78cf923f6336c351891f142e2eec71c901116c21a1c5f1528f9a763bac0d180b11cbe3fd49478e4ca23b42fc60f916aa273382c89c8b4d1a022c7c8d485cd1b0e34145a9911d217e34fc712924723c2285c5368d33254631bc57f913d0e6638e45be8b7916ee2afc8dd8bbb1d9e35c48538c5d129617ec14a86811a7633a465a8eeb204a34bc5938ee71c9934fe71291a90b9a361c682924723c22bfc50b8a6d1a664a8c5f98bff0e66340458f8e3916a62d3455f924d1d9e34e43f98bcd159249ac7948f351cbe2b745868d3f1dd60e5492b511d8bf648246b0800b1c592d865b0812b05f6397a5b0ce4d1a5e0a047fa50a79f3634048538b61173a23bc5aa51399a022c7c6ef800b1c59404613e901098032e84752c643200d46a670590771c4a46a450b8ea514ea47846808d191f3635b469985e117522e9c5a98b4d216634d46009139223a382c83b8ba9174e34047cd8d6d180244e468c8d331d4a38948d48a17216634d48f08d15049617845a98b4d180a0fc447a85e91fe244d468e90c517e633d2602ce0b20ee38948d48a1709d62ea45d38d6d180244e468c8d331d4a29d48f092471a0a345434b8b53169a30147058ba9174e34047cd8d6d180244e468c8d331d4a285c8598d351a2a0fec89e85e116f62ddc63783ad1a1233dc46d802b18b6402c6588abb1db234ea602cf1d17fa30146068bf317ee44d46668ffd1c1e340458f8dde9c1f211475c8c610d4627b45ef8d1d0f16383a88ece510a6a453488e913518262ff4606891f2292475467b8c5b22ba499a8a4ce0b1a0235b42f0823122923fc2707c7e31c1d444e62d9112980341dc6808d191a663a9471291a9142e42cc69a8a7523c23e6c58f8b7b16ee2d4c5a68c011af641dc53a8d3316f62ddc5a98b4d229a447489a8bfd123e055c8ae8ec09af739442cd8d7b118a166c2758b7b16ee30e4907926f1656498c46d4d7ba26a2fcc78e8c6f1a12377c46d52639ac2408a8aec8db095a35846858eb916564822752ce0b142e340468c8d151f3635b489e8d3301e217845d48ba71c9e3a94728915d1a7627ac9318ff11af644e485e8cc31526210468e81771d0d330e63786fd19ee2e848de50bd98fe2a4e7058ba9174e35b450b8ea51ca244f48ae8d3b1af644e468c8d1507f62a4c87c8a2b18a6335c6afcd611c1135ee70589eb1ada34cc1d08ba9174e35ec6af8ed9156e2bc464a8c9921820c541e58e1d1e3945766808f9b214e335c6808e4f173a3e6c8538ce9062e2d526ebc5c707b23a228c0c0c3230146f662991bc9d4b382c2fd8d011c9e346468a83fb1f3644f42758ea51c1617ec6808e4f1a323e6c6b68d33111e17845d48ba716fa2de456092510e1a0e7c6748cb508be375c726872522ba382c65c8d011f3635b46998b1f0bc22ea45d38b7d16ee35c4637864319ee3d9c85e8cc31af945767f8915d0cde357c73f86a11576)) (q (ReplayFast.packedGroup 6 0x30d46b48261193e45a47d380390c263ef46388f409e3f2c7455e925707f634547fa90eb1c52478a8c7cd7324c647e469d8c25157a17ec6638ec119ae0e7c65d8d6d1a863c846be8b2907ea04946268d03160a30fc5488a1724ae0fec68a8aef17b639c460789911f1639bc55686fd1e22330c7fb4d7d9a0610cc5488a171ada142c6d58c9500d22bc42f18aad1f1628247384f8b97fe298c71b909d0cb226447ca8a731c213c867608cd71ac21c2c6b98d6d1e421b546449263198e3b0466b839f1a0635cc8fc8d3b160a32ec0088c3f086631345948f11024a330c61a82611db93c866d58bad2236314c7505169999633e455e8a91220a40cc64f90e721f5330e58e8a791ae635b493191f91a76350c55e925707f6345459d8cc31a5e383a661cf9b1ae635b46a18a91142e298c6948e37213a330c8b4836524be3c8c5fb8f20a2d32c746b98d7924ae0fec68a8d190b9a361c68291e12196285c5fb8d6d1a863b0466b8d61108a2af48b48b1d1f36285c5318d731af2495c1fd8d151a3217346c38d05200634a4131898f1fe243c47c58f6aa2d340cc5f7832c9f17138c7c54b05963a35b46a185fb157a30942198a91142e2ffc531925707f6345471b909d0a162aec5b28b6914de178c6448e710cb226442ed8f951f7a29cc70881372066107c5828e2923c632545d18ff494df2c745b4925707f634546b680691b5638a45d18ff51c1f43ac8f151f99d82335c1cf8d030bf610cc6b6906d16ca2e6c6d18daaa0db3b0466b8ce9062e2d52663cb1d24ae0fec68a8d73190e331c67c8ccb1ad23fd469789eb1a762e7466b8ce9062e2d52663cc8724ae0fec68a8d73198e3fd469789eb1a762e745aa831719d2335a663cb1d24c6321c663906d163a35a49318a911ae635e469b9001157a285c875841f23f2383c5718c1f193e43a4709506da3c636541308cbb00224682663cb1d1ae635e48008ca1157a495c1fd8d151fee331c2198d9504c22cec65d80111db5331e8f090eb23ee331c66b5215932a4854835510d86d20d7c2718b3b0e9e41b48864e0f942e29cc55e841f1c1e29bc8178a1322d1439e1af90431886487a836d06d0e02310c8734a9389c6396a907cf9b1522107c13190fb23c23fc42718be699cb3bc46b98d6d1af2384c3438ce521fb43f46d55239898637fa931cb1d24ae0fec68a90c319f22d2458e9263162e2c646b98f051ac2430c67c8a1724ae0fec68a8d190b9a361c6828d790bf6365488a8cdf241234fc66d84eb217e29b491f9238a4c72c7458b8b191ae63c146b0925707f634546bc90ab1a3217346c38d05142e298c6b68e37213a142c931881d1fb217ec7608e572412378469790bf184210945f990d31bd6263c6805263963a35cc92b83fb1a2a34642e690c319f235e48558ff5162e2c647828ce323ee441466d83691ac2361c6829209197e42fc69f85d922b149be5d0808318b644947fd50bd9ae635b428590bd24de37847788d3b07ea2bbc93150bd9f3635cc6948d6d0a1633dc2d090bd24ae0fec68a8d731ada3bc436e920f1a7542f66f0894117a9498e2898e70a4df02744a08c2b1d952f5604e8bd4a41f34bc28391cca4831f4c1e192411dd93a965d08c531d493b066b98a2b223535ee5ce8ce316a93716154910b1b8a3bb2933cb3f16863d927c3cf87183a427401c844f1d4e301c6148e331b4145767e58712a3ab2e8462d9004a3572c740f98d0d14a235cc6b68d79173a49d488d91ab1b55452672b9020a357315c9184e579ae600ac88d522986ee446a537cbf7083e29bc6b68f77243a48a47bd8e57161244a481b4e5794261b0c55e8c25213a40d481991ab1cad383e1968e0509a248a450b51f79ae635b48fe8d431a762e747788b54960b2af46128a99152e3df460891f716092df662b8483174631345159189209e1c345be92a89db30cb47f48d6d1a862af45788a091ce132c616e91309a13417c7c04b7b94122aca862cb9d11de35cc5da86d5223631047884d27967a106c69387890e2544d66b98d790ea61f1c69b521989c64862602c7f31fb63cd2899cbf704c644ca92bcd73213a367a853c849205546ee6fa8afe96f32c745a44aff8baa4682857d0af1f35392664d8ad31c9134fe8f08b1b22752d8669d8bb9193638f2683cd072275404637a81a1203a31da88dd11b1f3544ae5818dab1ad92ea65318a6115fa0b741318f22974f2e6c682900317960b648c49012a34b469466b528f9aca335a6afca8f227642fc8f0831f1abe471a71ccea10e16358466b522b986e48ac845513d99f2336c8e3812d1ac21c2c6ab4bbb9a0a400c7b58bcb23c22ce47144ef19f3635cc694851715a633da834d06920012c166078b052061446e694911a96532e946bb8d6c9ed337e48f04e43998e337a8bfcafb22fe35cc6cf512d95f62bf489651c58baa4712764c8db058e3b2259bcacd15963a4a53ecd0f20fe367a5fcc79517f2365a601cf9b16fe33dc7248c9b1a51456e545915aa1bb29b486e505d97ee4172851c49f214541b63a7906c97b731b46458bdaa15b2bec8564e6384f2398a5f3c74f17cd32de6428cb69fb7213c43b8fda9cab318c72a4e2984c238a270dcc5f1916386a706cac1191638328f3cabd23cd418e6019062a0cf29f4833505f94fa417a82ccb4320b1407659b901c96e72cdc5b9501b959e) (q (ReplayFast.packedGroup 6 0xd7c50b8a911af233e469b8bf714e6495c1fd8d151fea3bf452f8d291ada142c6688e6b180234bc72292491f36285c52f8d7315aa47e450b8bf714e6495c1fd8d731ada142c386839f19d236cc18b8e41188a494c63780831ef23f9471a8a131e620a7c77591db192a34ec6608d8ca4a73e6c5d08ad5142e297c92990071dd644228fcd11517160ddc9298eeb1a75492667b86fd1ef2284c39c8eeb249234ec61191f8a1c3247c870510986ee34ea600c3691ae6395c928870d073e36cc720911b188a300260dd25707f634547fa8b3b1c5129be50b8a911ae635e467c8d3714e6495c1fd8d151fea3bf45378d2f1836138c92b83fb1a2a34bc7fa8efd086635cc2fd891f24120e7c6748fa7062e31c48cd91e122122e846898039142e2afc2fd92091ac2211448f8c6324ae0fec1b28a091e7e487471a8c3919253cfe4f58d6d06b226443588f3f1ce63a248e6844f037e0e5476a4d139a760ddc5aa4c1b9ae635e4668911b18362a446b98d7919f234dc86d91e11a26332469d51099ae6446a8cdcb3b23c9473e60d8a17152235cc6bc8d3717ee35b42858e6b1a263a6469d842523f347e46f050db967638a2689cac1142e2fdc5398d731af20d947358d1317b239da664cba1142e2fdc6b98d6d1af2142c8368cc91bc247842128e6b1c8a3a62537cd731ada29bc72b90db163a473c53786431742285c5488d731af233e469b8bf714e6495c1fd8d6d0a1617ec2759289237a337c8cd8de10e1a33a48f08d5123aa39ac64a8e3523be0a7c7bd8990a1b734ec2fd84eb19be1c346748d51062e3c7c6d54a6f9ae6446a61ac4eb19bd466e2ea8a7aa39f395c6b9911b0306473c3218ba109c6401c62390e4a39f1c349054e0f9fea411c707505d92fe401a76cd263198e395c2fd84eb19be33a418b870d1ae63b6482e8d51223541768fb8a911ae635b42858dab192a3c7c69d8af11e424174752911aa0bb2af46b6850b1bc241747124ed9963a498c6638e570bf613ac66f8ce9062e2af45488d731af2495c1fd8d151a5235b42858ff51ad249cc6658cf91a6e483c76c8e570bf613ac66f8d61108a0e7c6d98d731ada35e42858c1f184230646688de1193e138c343835f239d3b6676c8b1d1ae62ca40928a17152235e492b83fb1a2a3fd46b48ccb19f234dc5fb8a731a5249cc9078e570bf613ac66f870d157a35b48cd8c81186a47f46a1918b1a7530d658e925707f634547fa8abd1cae17ec2758cdf1976004487591a123c53b666d58c951afa40d476c8d3b05523bba834cb1d24ae0fec68a8d190b9a35cc6bc8c1f183241a47094d519746190c6a84f1f973a0aa45da4d7d9ae635b46a18d3b05523bba582cf9b1ae62ca492b83fb1a523a7460b8c2d185638d467b897f173e401a663cb1d24c62a4450b925707f634546b98d6d1af2142c6638b051bc247f46be8f1f1ac232ec4228c3524c6331c5828d6d14de498c5488cc70a1635b45828de123fa35f46b08845179e20747f183151bf631fc86d891f09c62f8a86dccc70a1635b45828de1179e05948fe881d1fc6285c71b92631522298c84e8f951f0e3f6486d835f2211436e58e8a1724ae0fec68a8d190b9a35cc6bc90da94df35dc0349108986b3fd47fb8c351ad2332c67c8d3714de2ca45e78165103a3f647f18f87062a2fc46fd8cd118fe411a537c50b1ada378461091fd157a2a446d5905d24e243ec81a4f1f960a35b48fe8f1f0a1635b45828de123fa331c93191091f36308461f8abd184a2a4450b8a631ae634a46b68e37213a31ac034850d14de40c46d58d7702ca0cb4268881d189a3e547f48feb1fc63c445398bf71976335c7bc8ad31a120c5467b8c2d1bf60ddc82083cb16f634ea86dccdb193e33e46b490011a5e2fc4709505d8a1635b46f08c95185230848fe8c251a113a767c08ea7138e417a884ca910a1635b46f091fd1afa35841c5884519d20e7c2fd84332212247c2718be321ca3e9c7d58c4718721fd474e84b9006a36ac5d19050a213142c6b68de123fa2c746d98c210bf62af461284331522495c1fd8d151a3217346b6850b22122c7461084331522285c531925707f6345468c85cd1ae635e471b909d024a2f3c18a85a102ca134440e8f951f323f8c5fb8c831d4e3e1c7d58c2d07ba336c64f8cf91ad2400487d8d2f1c26485482e5109965235dc64a8c291a12441481a90fb19f2336c1ee910918d135f666b8f9b18422af46128a171ae634a46b6850b15a633dc1bb8d3b1afa2b4c6108c25142e04945e78bdb065a134440e8d09156e3fa47f58fe3182630b47bc8b7b21b643026becb29192a30a48ef8af11a123e2c09b90309e432af46128a17026e06bc7c58e709a13285c5ff8a631c6e42740b284d1103a3e547f18bf71f0e3422582cf9b198e498c2fd8c3f157a30942198a17163235cc6948d6d1d82335c1cf8d611a9a36cc68191f91a76350c5828f211afa31345948c51024a0fd48c78cf715ae46f45ae8b630a1a3c7c0418b7d1fe23c4c6288ba519ae35843858845073e3e9448f84e317c643a402c8d8f1d413c4e80c8f1320c20f746348fab191a320c7cc8db702ca2ea48194b5d963a35cc93191f91a76309455e85fb198e3b0466b839f197635b46a18f211afa2ca41fa8125189a340c5828d61108a36cc61f843324ae0fec68a85e31e222d741af8cc31fea) (ReplayFast.packedGroup 6 0x3aae8828eab184237846298dcd18a62e843e18b3d2312413c386915d1716335a6e6cdab192a2bc473886591f2a37348008cf919b63b040968e389d5735b46a18abd0a1640c469e88cb16523aac7904f379ae6446a6e6cca11cba44c47098487063e412c3a791e0a3331b7488d52439ae6218488d52918f862cf46b992910f862af459e8b47151e285c6b98d6d1af2142c92191992002370c65088cb141237346f084c31e6e0cb47028c971c2649348f08d9922354a4669d8b9d16aa165465c87130c86446a64bc4c30306325a79bce5d1c26060c64b5199a486466458e8cf91ae62af46128a1717fe298c92b83fb1a2a34642e68d871a0a35e471b909d026e0f4c4658cdb1f2a41bc1b48f3714da4a448f05199941235b455e850b1b9a378466b91990e19490e7cd8d731a5235b42858abb15e22bbc64a912519ed46666b98ea5223537366b68d4318421a848188dcd1ce144963218c57224a1c4a93ecb1d254235cc6b6912924ae0fec68a8ff5167a3bf45478d790a16328493e8a8f2332490c6b69129142e298c71b909d249a2eac835519989da285c5368a8f24862cf4625925707f635cc6b6850b1c26466489086d1135634ec6c68b9d19ca378469085ff223631044308f6320c1348692b83fb1356363409e827d1ae6060c6908d6d225213b48988fb30286232c23f86d71e6645246308c871d5229ba690ce59140234840c18fb09a43117c690911aa33313b450b8a6d151e490c6b69129157a2cf46258a631c6e42747bf84d10bf6395c9049033197624fc5378e6ca4fb47843f285d5238a294400881f3195e2f946a38d0d24fa00446a38701196a495c1fd8d151fea17543f28d731ada44a455e8efd142e298c71b909d183e06148358165065a20747d98f8f1f223e547f48fe31b52232c8cc8b1d03e63434528925707f634547fa8d731ada35e45ce91ab24ea321c85e8d76a33334ec8cc8d8d027a437c77e925707f638dc7c78da91f2246646c68d6d213a321c85e8d771b4221e45788ee51ce2320c40585111e863cca86fcddb0c86446a93ed27d1c26320420d898d1b56325471a8c3121be378461088bd1e9a34ec5ce92749e9b2bc435091c91e993d0e43e8e58a0c3165487a52a1963a2a3c9218d731ada44a455e925707f634547fa8efd168e285c5318d791c6e427469792a11ada44a416e9131065a3fa46b98d6d2252142c8308f431ed234ec32e8e949ed30cb47f48d731ada44a428591491bc23d0c7b48d3aa5433fcc7bf8a8d09a201ec83592a11f4629b44278d4ea42b2fcc90a4f2b942e29b40a1884f1cd13e8e65091e10fca49f2830cd731ada142c4f583d91a763a566f08f69973a41b27a1c50716f53b6684e903921ae36828a4c81d1fc6059484e8c211bf63b2c61483151b4149f66508e1324fa4782950d25707f635b42858c810836263464a8e3518620e545fd92a0a48735b48948a1714c638dc84e872d24863ecc6584cc79f36495c1fd8d151fea3bf45a38a171ae634a46bc8ccb242233e46e18cc71a5e45248f08a6d1db21f0c4c68f431fe13b665a385fb24ae0fec68a8ff5229248fc9048d61186e2cf48244f439c6a37e490e8a12a36f35cc6b6909d0a1646dc69d8b9d20da378451389411e8548fe58e8a171ae635e490891e114da332c67c8dc324ae0fec84e8cd1247e424a8bccc37237248228a4d25707f634547fa8b3d1c51331e92b83fb1a2a3fd459e8cc70fca17546c5801119764522663cf9b24ae0fec68a8ff5198e190c5d08b3d168e35cc6948d7922f2334461b8ed91ae635e45a38ccb19f2370c90891e1142e29b47b48d731af248448f08ccb19f244d45a3925707f634547fa917919a2060c66386431b862cf477e8c4b1c0a0bc42fd8e572412356c3868cbb140223d46548a6f1cb238d46408e949db33fc43e1915d2091331e6b9911a94df35cc36890c51a7545e658e8a171ae635e490891e114da332c67c8dc324ae0fec84e923f22f14a4658e84eb1ae635e43f29290a4c72c746b98d7924ae0fec68a8d1924c629bc7cd8b1d24c610cc6b9925707f634546948d6d0a162af42fd8cc71cae13ac66f870d073e358467488451db2418472b85fb09d6337c65d801119d20c5c1cf8fa31a0636cc38684331ae60d7c1ee8c69240e47bc88d8f2b163a35cc88d835f157a10cc92b83fb1a2a35b42858c8b1a861a846f0812d1d4a40a47fa85e321d62d8c8e291e29e5734ec5cc8b54a0c341842718fa71b4e446c7f891291e562c7492b83fb1a2a190c08e8e0e9e573cac58e83171ae635b46bc8b99200a315c93a8daa9e5734ec3508de11d4a1a1c70750619db2498c6638e570bf613ac66f8d610e1616bc1cf870d187e2c646b98d6d0a1641848348f2b163a498c6638e570bf613ac66f8cbb002233a418b839f1a062af4219925707f634546b68b6f1632395c2fd84eb19be0e7c8308d4d0e1a30fc6b9912b189a2e6c88d8c57200e25fc80c8f6496df35dc0348d7d1e3e0aa47fa85e321d62d8c8e291e29e5734ec3508de11e5644ac6268c511eca2dbc2cd8e9e9e57495c1fd8d151ae63cac7fa8ea522353cae58e8f9b0a1635cc6b68b29192a35dc5488a171af234a46b492731996334467c8bf31a6e483c5398f2b1902035c7f884c309723ad2537ce031692378c7118a6f193e43a47cd8a6f1ae6327c60d91e107ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a7c0038d9317792f6e0928bda9f37285c7cd8c6f18a2331c6b98d29075a33dc5cf92631d8241ca58ecb1d2511424e58e9092a1572c748555297963a4a5a711cb1d1c452d2658e8b489e032c747805273963a49ca943cb1d250d377e58e8ddea5172c749455221963a4882916cb1d2459425658e909498f32c745a28c789b6b36d47cd4e4f963a393a7f8cff11f35346658e8d189e2b2c7478a4dd9963a37627b3cb1d1ecd3f5658e8fd4970b2c745c251b799ee3e6a728cb1d1ca13fde58e8ad1159641d47274d69963a35a2701cb1d1c05498e663925707f61a1c0ab8e3a9c8b2e8c82d4c47988e416a663cc67198d36060ce902a9a4f332c67c8d36998f2c747cd8cc7168e349c6b9925707f6345468c85cd1b0e34146948d791b023fc47229263012e24848658ff6a4c72c747cd8e451ae634a46c08ff124c6331c5a38d271af2495c1fd8d151a3217346c38d0520062f2c7b587531fef41c48f04e459f362c74722800b1ac23fdc6b98d291b023fc49318cc7168e285c5318d7924ae0fec68a8d190b9a361c68290031ada142c66b8d6716a2321c7608de1236e2a4450b8a631c6e42745f9809d18463a6422089430eee3e547da8a731ef6035c6d08d7b17a946de6688bcb21e235a45398abf1a5e19744278e770d861cb40338e051f6a3f748db8e8915d637ea722cd27198e06745e94ff79f362c746b98d291b023fc49318d27198e0674548925707f634546bc8ff51ad2332c6688cf91a6e333c7fb8d61001640b27fbca1724ae0fec68a809717e635b42858cd71ace3b047fb8de1132a39148b64d81963a498c6938cc7033a10cc5488b47142e495c1fd8d151ae635e46e9800b0df2292c1c98fcb1ac23f447e38ef51b02349c663819d1ba6002c6b08d930866495c1fd8d151ae635b47fa85fb204a2c8c8c384b91b562e8c241905118ae446a6c0cd69199633446c08cf90bf6335c8128d37199e3b045918e6b230e12e45c98e63193e48540a48b731ae635b425c8dab1af22d1c6938a91199e39ac50b8bf324ae33d42418e591f1a355430191cea42b3fdc72291ce99eb285c6b6850b097205246d58b731746120c8c48f8d1bc2180c67a52639a4e36ec6634d7b9ae635b428589410a26378469d8ef11af5331e58e925707f634546638d691fea3bf450b8a631ae635e468c85cd1b0e34148018d6d0a1617ec9318d6119c6407c65f9209204a359c6438ec11a5e378490a8b1d1a4e31b450b8d7324ae0fec68a8d190b9a361c6828d79213a19747958bf32126308c650913b1fe62a3c6f5844112861ddc7ec8fb51eee1f7c76c8a271282368276cc10d184638bc7658c291db13cae58e865d142e298c6b98d7924ae0fec68a8d190b9a361c68290031c2643c47f98abf109e3cac361872d00ce38147da8fdd236e37ec5758e88a42b485458e8d731a4e31b450b925707f6345468c85cd1b0e34146bc909d17e6424c2128c23194244ec7f98a8f178a37ac37c89430eee48ec7da8f751eee38d41ca8c2d1c5e40ec6cb5215a17e384c8788bc51fe629b437c923b1c6a487450991db19aa36348ab8d3aa4c7002c7168d26a0772c2481d4bc59c5a349a663ccc71ac2002c5de8d26998f2c746b98d79199633e46e18a892186331c2fd8a171ada142c5e2901f24c648b47608bf3249a37840338c23084a4852931cb1d1a4e35cc6658cf921863f2466385fb1af24844636925707f6345484e8bc51ace48b48498ff6a42b3f646f54d27963a3e6c92b83fb1a2a35cc6948d6d1a4e380c55e921524c643ac89491fd1a863fc47608cd71a7633a418b91f71fee130c6be90fca4c72c746b98d791a4e49cc93191e09bef30ec0848b80a4c7498c2fd8261232d48fe82c8f64a42b3e6c58e8d731af2498c5a38d271ad2332c67c8dc31c062af450b92731a5235b490a8b1d24c6349c6b98d7924e6495c1fd923f1bee41b40848b5b1c6a445c58e8a1717f60e546b98d7924c62d1c6938d69199633e46e18e0314da2f6493c51179c524782836cb1d247e37dc9318b471a4e35a47018abd0bf635cc6bc8ccb19f2370c800927324ae0fec6b6906d142e2fcc72e9117065a1f547028e35249a30ec8f087e504c22e02836d22d1f4645e48758b6923fa350c8368d3aa42b3fc489482dd21d647849419215245948fe58e9263168e349c6b485fb167a1f0c8bc923f254309848cb4d27963a3e6c931925707f6345468c8d731a5235b477e8ff5198e378c6938b1d157a495c1fd8d151fea2d1c6b98d6d1af2142c89492a124fa3fcc16e9131065a3fa4892925707f6345495090811fe9449669d912515e2395c5048e710d42378466b870d1d4a446a892cd6d167a142c64a841b1cae2e8c6b991252235349e7f88d271f3635cc6948ff11cae4a42693cd2f1a4e47f458e850b1ae635b46938de107b22cf43e18f3717423aac69d8cb71ada142c610906d1bc132de625925707f6345468c85cd196e33e41bb90c524de32ec71a91150926336c8a49104996f0f6455e8b471ae635e48008dc3119640c48a48c7f084a32dc7094d279ae63aac69d8f37174241b2755cb1d1e6e1f0c55e8b3d151e285c5318d7324ae0fec68a8d190b9a35b46bc8e37213a142c4f58d4314123aac79b8a091ada350c4f58ba1157a285c92b83fb0a160cb42688fe91ce22adc5788c9518ae349c041921d1c69) (ReplayFast.packedGroup 6 0x36ac64a8af719b207644bb8bc52002370c87d8ca124e247825e2cd7324ae0fec68a8d190b9a361c6828d7919f2332c66d8ec11ad204b45e2870b1ac23fcc69f91c7217d2f1677e925707f634546638ea11aae31542618e35142e3b646974ff3942a001c7d781a71fe53b661ca90ac9fe70f74634513b9fae240a795c50b1ae635b46108de11af2400487d8ca1063e478474f90471f1b342c00352159de22e6c8d250b7957a35b4663850b206a40cc85b8125165232528d1ccc7213a272c13191a2960b1c040088db317ca439a831cd6d198e1dac4f58d4316f53e3e3a787e516723b6a67acef319c616bc75b4df186ee2d52905c3d9198e35cc905912b1be235cc69491b724ae0fec68a8d191af233d47c78c7f0cba1094249802309aa3fc47de8bcf22da418c7f3520b9a762bcc93080991fc6482c8604fe79bc633426f8cd7315aa446a8bdcd9322f5498656092609f1f35cc6b68d291f1e19747f8912b15a646dc5cf920b1a76008c249842518fe0f64647925707f6345468c85cd1af20ddc8b690631c2633448008d691bc633e477e8bcf23fa38d40b28f871af6336c3869114a41735cc694865d1fe244ac1ec8c73198e2bcc560920b184230746f84f8fa25635cc8608d3b19eb33d466383d90e62398c7c74cf59ae633d456a911a99eb2e6c1ec8c731ae62ca469491b7062a315c1bb8dfb19ae25043868ff120b622b4241929e98230a2c2308eec9cc72bd47314f8f9ae634a48db8b9b06ee335c674831716a9482e6b98bdb1a76482c6b98b29239e34a46638f8f236e45b46b98d29198e2ca47c791b718ae0ddc50b8b9b24ae0fec7018efd18223dd47b78f7119ea24147f38b051c6a48547c68cd6a39f323c6b68bcf23fa45227c6cc8120b61c3267accc70a6a29d45948cf518263de2608cb29062a495c1fd873119ea37ec6168e35173635cc5948d29128230427c7cc2b1cc61cc467a516d97360ddc66b8d6119d2002c18b902d0fa63bb2582ccc70a6a29d462b8b9b1ae634a471b8b05173645b2582cff10872375c6a084ef0bba3204889904e98233fc48b6cd7b0b2a2d5267acecb161e3a3290acbfb169d482e6b98bdb1a7635cc694865d1fe2008c249842518fe2e6c6bc925707f6418c6688d691dfa38d44568d7b0e5e35cc694865d1fe231fc75b5063987e35cc5cd8d7920c63bf448f91952156422c4228d6124152e4e61b90aaa0c7313492b83fb1c6a396462c88ad1af630e48289053032e31245a1906300923aea7e9cb3516623f4a6bdcc59115a416a5edcd731652331c6948d6d0a162bcc1fa8bdb1af637843008e7101323f8c7cd8ff1172648546b98b29198e2bcc5ed8d7919ea2ca42858d6d1af637846638af307ea180473880991fc6264432c916d15920c5470e8b291822395c58284eb0e1a2d428b6cb290a1635b46bd8de11f36331c57983f50c0239c432c8e37213a33747ca89a7062a45b267acefd1c06377c0058e2ca42b43046f8ccc715e635cc59483f50c0239c42ed865924ae0fec68a8d191af233dc6f88cc715e635cc59483f50c0239c42ed8fbb1322196492b83fb1a2a35e490a8d2f1ad249cc64f81a719ea331c50b8a7519ba3dc47c78af324ae0fec71b909d04c24a048f08e35034639dc8ec8c59115a334c6a08f951c5a2a6437c8e4504cd33d68128d61001638b26f8ce031bc6388c6978c9f17aa109424991e119a238d441b9203108a35840d38df0a42b331c6b9925707f634a42498e3518b222b473191b7173e416c37c8e2c9cc730ac0e98e6e97ab331c66e8a170a6a2f5267bccc71ae635e477e8d551ad2285c9398e03193e298c29a8bd5034e478471682610016470e6b090249727331c57983f50c0239c404c8fe31f0e19628b6cc73165218046638af31ce202647f18fe11fb23fa46fd8ea71c3a3d4c6168415154e2a8c7718ed29f37331c5798b2907ea142c6b68d7b1bc2180473886591c6e42747cd8b290a1635b46bd8de1198e272c53b8a8115922bcc1fa86011ce202647f186591322285c5fb8f8b1ef60c54860830f026e3e627cdccdd1f2a269c32583151f31304660883151d4d35ee5948cc715e62f6c6bd8b291f3631448cc916d17260fd46638af31ae634a46bc8e37213a31fc26191391fe23bf42fc91b3238635a450b865919a2298c5358deb19ee3a625c9cfb51d3d45b68cc8c51198e2bcc6b98b291a5235e47da8e9f098644e47f88efd0bf246cc6b48a171322334453a8bf31ef135ee8d48a16a51338dc84e810d19ed46a66288ec123523a7c63f92891652331c579925707f63454697876b0a6a383404c8fdd1d094a267018cd71ac2002c71651a98e1635847608cd699ef025c7ca4fb58e1635848cc8cd6a273331c579925707f635cc6948c7f0986166c35a8ff11c6a396428985f9236613040828fe9227146666b991989f373b047cd8c511ae62ca46638af317b6495c1fd8d151af23ed462886871d3e1c2c6b08cd69f6b3ed46638af31ae62ca492b83fb1a2a34a46658b491ad23bf4697876b1c1a3fa41788cf718fe0c7c02c81571fe2396471a8513020a46a27daccf92002328466e8a171f6a380c697876b1c1a196404c85db1fba2f548f091c71ac21c2c74f8c7f25112f567dd8cc714ea38dc84e92691dd63e5454a8fbe9f6b2ef40058d6119ad4a2692b83fb1a2a3a146974cf798a2)) (q (ReplayFast.packedGroup 6 0x2a6c60b8c2b20b646dc2ca8df0953735cc8318d3b22562e6c6408a1717fe2a6c092881d1fc63ef40b28c211aca309460a8e9d20be321c4e38e8b18fe2a646b98c5722352a6682d872f0b2a3bb46448f5719063afa71cc50b1ada37846108d65157a331c71b909d1c722f3c81a88cb1f063dfc57b8c2915323df2831cd65157a35b46638e37213a142c57990630bb63fa47de91311bc238e45e788cb1f0630a47a5861b19ba3dfa898d0630bb63ef46b28e37213a285c531913120c6176c50b8e6d17fe298c7608fbd220a331c5798d651ada38dc84e850b1f022c6458b8ec1152239745e2831f1e76001c685922b16ad2f166b98d7924ae0fec68a8d190b9a361c6829003217e3dac8f08b391c513e067bf8bf715323e046078bc51efa23443b58c9518a243b25e2cd731af2495c1fd8d151a3217346c38d052006285c5318e37213a3dfc4c790f11532331c53a8ec11ee235b42858c0f1efa32546288bc51abe3cac67c8ccb19b635a40d38d2f204614d4880870c9f03263c32c8d730bb63ef4882905f1aca2af4612925707f6345468c85cd1b0e34146b68d79213a40c469e8f8118d635dc7c18c172556357a898d131216e3dfa880c42309063912736cabd1aca2ffc6638af3184a29d47088a631c6e42740d18e6d083e121c7bf4e6d9f7a3eec55e8e6d0b0640ca831cd731ada418c6638af3157a495c1fd8d151a5235e42859101190e1a846f08ad3141246dc73f8c5303462f14697927323c209849474f23a4ae0fec6b68cc70a16305c62a8c511c6a325422b8f7ca1db495c1fd8d151ae635e45e28d2f1aaa49cc6c691e105ee09848768edc978b130c7da8e9ea203331c5798abd141239c26b2cabd1ae635b466389911aca34ec5798d432202321c5048e70a20313446b98d6d1aca34ec6a1899120c644045e28abd1af2495c1fd8d151a3217346c38d05200634a47918a911cba232c6589131090e40c47f8906924ae0fec68a8d731af20c7c79d80071a1648ac8558d2f24ae0fec68a8d190b9a361c6828d3f13e22ccc8e38ca71db941a65e58f6b20d247841b482610fca2ce46f94f2389a235cc6b68d651a76350c663925707f6345468c85cd1b0e34145e28cdd157a35e471b909d142e2a347918bff14ea4a6c4c88d731aca34ec831925707f634545e28d791a6e33e46658d691a5e34642e68cc71ada350c8a18efd1b1a13448828cdb0d463e5a94dd091183e4a6c8184f3b863e35cc74f8c53223535968808ef11ac944065e28cdd09a22af46638e37213a38e44658a17151a3c8c5ff8a75253535966b28d7324ae0fec68a8bc519ba134455e8c251a5235e46638e37213a440460f8e5d142e34dc5468f271e463c947ca8bff14ea2fcc67c90671a96332c66b8f3b1ad2358460b8d2f0e164a6c8cf8e39030a3f02880cbc519ba2af46128d6d198e38dc84e850b220229c45d3812511962ca450b8f23192a2ffc57b81371f712e9e5d38d731a523f9494c8ff109a22af471c8a8322353f0674f84c31fe14a6e55e8c25198e4274092813725363d1a5d3d1011ae634a47f292991fe22f1450984d1157a35e492b83fb1a2a34642e68d871a0a35b4663909119a2232c93b92691ad238e48348d2f174e130c7da8dab025a355a880cd731a523f9494c8ff124ae0fec68a8d190b9a361c5e284d1157a35e488088cb1c7244f45dd51019ae6495c1fd8d151a3217346c38d051af241bc848910123c14a665e28cdd09a22af46b68cc71c6e42748948cb1206a40cc5468c0f024a4a627f2cd65178a13446b9925707f6345468c85cd1b0e34146948d6d1af23f947e08bc51aca3f946b9925707f6345468c85cd1b0e16442688abd1af2321402688cb1c722eec541911a9f833fc48948cb120de34dc84891e119f22c5c58c8cdb19ae358487492831e0938e66b6850b1bc247f47124fe59ae6495c1fd8d151a3217346c38d0519ba34a46bc8cc71c6e4274538848709da285c69b8f2721223fc467c8cdb19ae247c3518d61108a480c6498e5b1c762ff47f24d659aca35cc6b684d1220a47f46948ad3236e314c01c91e71fe2306457183d3178a1644419925707f6345468c85cd1b0e34146bc8e3924ee2a0c8484e39809a2a7471c8c8d178135962688ae31ae62f1492b83fb1a2a34642e68d871a0a35e472e85d920de478466b82611ac92f166b98d6d178a47f46a18d3b1de2446c5cc91a495070c7c695513d863e35cc695911a978b2a3c4c884d1157a35cc92b83fb1a2a34642e68d871a0a34a46b68d790a1644148d18ff1216e263c20f8bc5206234f46358b291aee325489e8bc5152a2a645418c251ada331c28592ab1bc230a47a790651f822ffc50b513da18634fc85f913d1ae6477c8808d3aa27b378418f925707f6345468c85cd1d8244f2955c4b9152a2a6420f8a8124ae0fec68a8d190b9a4aac67c8ccb19b635a47608efd025a331c57b925707f634547f98ea11aae305c62a84c319b238d450b8d2f03b225dc76c52ab9ae635e480090fb19420c7c8f084e3093e4aac8234bc5952a2a6420f898f151e2a046b98d6d1af2331c2858c0f184237845e2850b1ae635b46108de1083e263c5408abd24ae0fec68a8d190b9a361c6828d79198e2ca462892151a762bcc8a1906307ea39c46438d5f1e5633e46658d691dfa34bc6c6913902923a7c89d8ebc978b) (ReplayFast.packedGroup 6 0x3e447c283f51ee23dbc5608e37134e192c73c8f53153e2bb45758e81040a35046a48aaf04cd3ede7db8cc70bf22bcc5608f7d141239fc2ed8c13185e285c6638a750a6a3efa617ccc70bf22bcc5608f7d185e282473f8fe905e202647f08659186230a47b78e3724c639ec7c88cdd23020b5c19e8e7925123b5a931cd411a92498a7dbcac1198e2bcc7be8c2f213a17e45048e7f1fd20bc47db85db0a1635b46148de11862305c6098b011fb2337471b8f7f142e3cb471b8cdd213a3dfc6638a770a6a3efa796cec11e5935565d09113201638d43218d549cf739ec5518e92a4c73dc47b6826720ea29d481f4f2d9ae634a48db8c851ee23dbc92b83fb198e38dc5478a771e5a025c9318d4122520fec63f8e93114e3fe435a892921b144a674f870b000e14ec6c98cab1ebe44a46b9925707f6345468c8d79198e444c63a842318de3b0c61c8ddd1fcd44a671a8fb51aa9498e6b98d29236e3dc47b68d7924ae0fec68a8d19198e099c2778ba118de40fc805800b0e163a7c9318cd11c5a378a7fccff91cb2166c6aa4fd99ae635b46638abd1fb244a48d1832d1a86456c7ec8d6519ba331c71b909d1ef63ef4056915b1c723bc46b98d6d1fb244a46b28f711ede34a46638e37213a0b745328fd905ba232c056915b1c723bc46b691292256435c3258b9b18fe16847ab8c8d1aae1c2c6718b5494cb3e0c57b8a651e9e305c61791b717323a4416b8d411a5638dc6b28f6f1a822e648ad8e391de23f647b8925707f6331c21c9193200e31bc644875714ea285a8c9cef10b2a2d52695ce7b18fe34ac63790729a57352483a4e91a2b635b47ec91291d2231fc6954f7b9efe29dc1318f7b17ee285a6a1cfe91a76282475151a39ada3f648948d6519ba38dc84e8cb123463dfa695cd2b1c713226752808321b1456e71c8ef11ada3f648948d6519ba331c71b909d0a163204341883b139632547c18f7f1736462c092864b19620b748ad85950a76059463f8d57191a3e646448eec9c7335b47ec91291aca33746638e37213a142c6f08e391f7a350c7bf88cb23261a0c7c1864b20c5464e7ec8d6d2252142c6f08cdd1c72232c7de8d652326192c831c5a1062a3d5a8c9cd6d198e427459491931f05350e7ec8d65198e29dc4e582631ef62fdc50b4fd999ba35cc6948d6d1fe23f646b68d4320c53f6669d8fd91aca35cc6948ff116ea38ec7a54fd9a3fa3f6271dca170e42130c6638a7724ae0fec5fb8e3b1ef12dd66b98d291fe2359466e925707f6345468c85cd1b0e35b46bc8cc71c6e42747bf8b7523fa350c69d913d142e35cc5388a83223529c671b8cdd1aca42747bf925707f6232c6638a710286379c778922d1dfa335c6b0870b1b9e3a7c3908e97243a38d289ed13d142e30ac74b8bbb1cba352c1964c2b9ae635b48fe8d431a763bc42858c2b1ae635b48fe8d431a763bc45808dab22e20aa47774c2b992a314474f870b19c630aa5baccdd1ae634a47f88fd924ae38dc66e8d65213a3dfc5ba8d7320c634ec89e8e971ae6418c7a58d3a9b9f3dcc7ba925707f635b4663850b18aa314471a8c95001a2fec8564e9787f6345463f84c30e4221046978d551c6a39649168bf510fa307c72e88b11d2d3d2e6b98d2b22352dd650b8d7320c634ec6b28cc716ea0cb47a58ef124ae0fec6b68cc70a163ef46e78c9515ee29947918e350e423a7c3858d6119ad3d2e6a58efd227a48b25baccc71c6e33746b2909d1efe2dd46b990631a76495c1fd8d151a3217346c38d791cba44f45dd4dcf9de22e6c8d24b7591962af45388281090e2dd46e790329fb3142c6b68de11aca331c84e8e3902ca0cb440e8fbd1f0a3f647f08fe31e962bdc7c181250b420c547ab8d73198e2bdc6948d65213a2ac47f890631a7638dc74e8d65213a3e0c18a85a1024a482c6108abd082a2a9c5558aa3040a2b948e78ea71c3a30b47718ed29d3b3dfc50b850b1ae635b46638af7192a34a457a91b718ae2adc6b28bf71d3a04447bc4e9d97ee2a3c6b28d7324ae0fec6948d79198e3a747bd8483115a2fbc8638e3b1ad249cc8558ccb19f2483a7a5ce391f7a142c6b98d6d1bc234a47f890631a7635946638f4b1aee2a046b28f7715f22a6481e8a171aca4a046634a99a416232c7de832d1ae634a47f890631aca3dc47b78cc71c6e168418a8f570e922a8c6a08a99142e29d47f78e0504ce45940394d77965235dc8548b4b1902285c6fb83d91cc645248db8c7f17320aa467a4df79902495c1fd8df724ae0fec68a8efd1a5e38d41f891309bef37dc6b98d791ad2332c67c9001152242ac939832d1c0a490c1548eef062e33a46578bd1249a2d4c7094bd1a3c22ce42ea8bd09bef355471a8d731af22a448559273065a381493c91e10fca09846fb4f4b9c72142c6b98d6d1bc234a47f88d65198e38dc84e8f7f1e9644ac54d8c57236e285c53b8bf7075a3de254dca9b1ae6418c69d912b198e29dc7de8e9d090635cc8318d3b225604946b28c2b0b2a446c8958b9b1ee23dbc6638e3706ee168418a90071eae31bc2118757045635027a5cd6d198e42745948f830c3642a2898d2432262338c2d78eb6a2630aa47774a999a92331a745c4eb1c862d5282fcf731eea365c287901b1ded30ae5cd8df118553a765cd905b0b2a37c4615cd7322352a6e6b990631a7644ac5cd8d291902))) (q (q (ReplayFast.packedGroup 6 0x3dc47b78ac1198e2bcc71b8b011b563df460b8c311616282473880991fba3dcc3b58f531f7613bc6a085c71ce53df66638af31efa39bc1d68a169efb331c5798ded1efa2f6c22b8d731ada2c046d58e230a1638446f08d291f6e3fc48db8c531d7e320492b83fb198e1dac86c910b149632cc68b89031c622ebc6d64ebf9d7e3fa404c8f531fba3dc47b78cc715e638dc6a485dd1a82171c7394ebf8a1635cc6b68e111bc234a48db8c53198e2bcc6f68f7d08ae32045808dab1c463edc7f8925707f6436475f910a9ee7495c1fd90d91d823a7c7b980069d7f292c6598d17120638c45d78ebe97b737b45608cc715e628247384e119bda331c57990bb1ae634a47db8ff11c4637b45608cc715e63f6492b83fb1ada142c7088d731a523edc7f88e2315823f646b6850b17b6320404c8fe31bda331c61484571d9602647f18d731a523edc7f88e231bda2b047ec925707f6307467b8c7f1bf638b40058d791c6a09ac0688e589d973b2c63f8cf697b732545ed8c0f183a32046638af324ae0fec6b98d291c5a002c37c8d791b9e416c6bd8c571c6a46dc1688e6e9c23384464a8bdb181e303460e8e2d00161be46bc8dcf1af638d482f800d142d38466148f7c9b9f35cc5cf911a99ef35cc6948fb71fe2388c7168cb312063ada6bcc5db0cb235cc6bc8ddf19ed388e7ec8e0324ae0fec68a8e231a5e142c6b98d6d1b9e37843508d79169233e48008cc7142e29d45ff8efd1a32378c6f68d291f6e3fc45608af31c22395c2758d731af2308c60e8cd1193e1a8c0d390231ac221146d34e1197b632546138e1117aa196404c8fe324ae0fec6638c291efa320422b861b1c6a2f3461d8e5709d635cc88d897f18b63e1c7648c9f1ac22dea5eacac115e60c147384b7b834e408a711c50b1ae635b46e78de10d4235e47ec925707f634545a48cf92002388c6f68ac1198e2bcc84e876b24162dec7c186590bb630a45ea8f7d23c2186c5e68b391c51373e7ec8e031dfa285c92b83fb1a2a37b46b68cc71b9e497c7ec8e0324ae0fec68a912b20ea44ac7ec925707f6345470191a91f6a34ba92fcdab24be1c2c6b08ec119ad497e92f8d731a523edc7f884c323323a7a92fcd2f0ed63b047508e9f11a631fc72c89eb02ee282492f805f1d113826701925707f6345483ac9eb20e944ae6b98fd9142e380c77e8dcf1a523edc7f8925707f6345468891a91a5e130c8cc8e9e9a23495c1fd8d15190e27ac6888e9e9bdb35cc6948fb71fe23f6492b83fb1a2a35b42858ded225618046f08c511c12321c4f592811c0634bc2618fb51d3d38262858d6d1bda18046f0912b235237b42858d731ada18046f08d291f6e3fc47ec925707f634547ba8d5520ea380a940cc5124ae0fec6638d551d3e43649408a16a35331cc7ec91a9142d41d67da8d2e9eeb3b048958c511fb23a7c26191a9142d35560038d931c5937b66f6909d1ae63e0c6948fb71fe22b4c6aa91b69ee7364c8854d558a1635b436c8de118a6495c1fd8cc71d82355450b800d21b23a7c3858d6119ad35562858d6d0db237846aa8ec11ee63dd492b83fb198e41d470490ad17f6285a83acb091ee23dbc6638af31c6e36243ab88d11a8135566638a75142d382670490d989861c8486c4e0998a635547044deda13a3e0c5848ac1198e1dac4f58a091bda02647ee90749f77331c29a8a169ea7331c53a8a16a0eb3dc47b78cc71c6e35247f490751a82171c7394fe9998e14d450b4fb7a13a3edc28983c91f053ede66385f915822bcc66e8d6d1c6e42742858fb70d06272c64a8f831efe46cc1fa89a70c96176c7f48f5305e23eec4f58bdb2096482c7ec861318ce3f0a7ddcac1198e17e47db909d0d063e0c71b8cdd13963dfc1fa8af32366192c7f489a71ea60bc42858d6d192a3eec0868e9b1f3638dc66e909d198e272c7bf810d158217e43418f8315e646cc32c8f6d1816302434e8e110fe647027cdcae11f353eee5608cc70bf238dc66e909d1f6e272c7bf8af30d063e0c8d985db1f763db47d18cdd1c6e42746ba911e9f472a442858d6d192a31342608c811fb2495c1fd8d151f463bf46978e3518b22e027d1cac1198e17e484e8d730d063e0c71b8cdd13963dfc57991b31eda176c7dd8a91190235e46b490ab199633e480091351f45412e08689951d352e066b98d7924ae0fec68a8d190b9a361c6829003170234fc8f08c3b1ed6388c47a81831b62412c0cb8b67243648fa5c0c5d516322c5c6b98d7924ae0fec68a8d190b9a361c682900317022f2c7b081971b612e062ea8c3b0fca2e0289ad135223d3db66638a75142d3ede66385f915e642747db8f8323663fa417885db0a1635b464a8f711ede3db45608cdd1c6e2b4c7c28f7f14ee46746638e3719ba42747c28f7f159217e45798fb71f0646cc5608f8b1c6e337484e8f851efe331c53b85f915e63edc7c191b30cb20fd47b88f6f1f22385c57587bf026e3e6270bcd411a92099a7c8ce3719ba42747c28f7f012e331c2fc8af31f6e3e0c8d98fe90cb23e4456083f50bb6142c6b68c951ede3f6470b8d410f7e3a042c18f53062a184c5708bdb18ce3f0a70bccc715e617e47b88e3719ba42747c28f7f14ee35241334f8b9f16285a8ced19d1c2e39e46068bf70f7e3e6c6a089eb207e13ba7c2ccc70bf22bcc84e8fb71f0646cc7f482f10cb2) (ReplayFast.packedGroup 6 0x2f3c64c4c958b461d5a5dfca7d23122f1a6c0cd190b992f5e5d28c9c9adb2f5c6b6512da25a35b28a2d1451ad936166c28d6ca0fb41f46b6507fa0fe35b28a8c09722a12e8e6288ba30906413a74dcc21158640d286bc64b21ae20ec74d517ba2f63602853d0a709722efa759cb3d1ec5399e6f08733142e2c6c8008dc31942399c7094a898306410a667ca89199d41264c690489ac7358c5954b9b8106401a7ffd20d250635847824aa1954240d292bc1571d3d2a8655090309ccf49348f04c7988363912762c59b1d3d2d0e3288e44a29f09e48a74b6b8d4643928c8c6a304f22dac8c852658e9e30dc59c8e2d0016292c6fa8be524ca3b6a6bfcde113ce39726acce3d1ab237446bf8c989c4737844f38abd183e263c7948b0920693f3e8478e491c7a29f46948bb90a2e36bc5cc8c9905523bb418b8ce919ad31265f980d7012e29cc7944eb7825a3a8263ed1670d0e055c6274b35966a2cc47b14b4f9a2a0fec8098b4f14fa38c67248c5316da310471686f9149632cc68b8e311d3e0bf44698b87247e44dc59f9189162e0b6463e8f0894fb29f46b64b4f969e34541fd8eb7001638b263ecd81033a0e4c2198ef49d6f39240158d6119ad37164308b54969f34541fd8e4920262d3c6e28c57173e0b6482d872f1d6d37168098d1507f644dc1128dc4969f404c68a83fb169e31f469a8d1507f6404c6248e49173e315c6208fcf1c4635847248b9f18ae2e945a183771d8a25e43ad905118f2320450b8e6717f6341492b8ffe9ccf323c73385fb16a248245938b2317363acc173858d217d388e594900b1b26313c241905516323f4a624c00b1c592d3e89b82251b8942165458a87191e35b47338bd709260b9c728908521213c1658b8b191e09495e92b82bd1ca22d3c7274b439c922e7c62b8b6d1882120c8d2905520a61be47e98b3f1686312263ecd1507f6392462d8c7d202608948858cb312063af263ed137173e22b476290509fa72db46c08fd31f513b166c98e2c968b2d1459f8ec49b8b2ef465989031d79404e68a83fb1ada495c63f83511082125413584f51a6a2f5c7248d9f1a1e404c580924b226e2d846e29257074235b45eb8d9f1a1e30b4905924b16c22e6463e82bd0496399c71f8e0306ee388c5848c951cce303461191f119a2285c1ca9242992b32545fa91f11d1e29fc80d853921460ddc5cc8c2d07420f647468c8d05523bb411692411ab9428e7288de31c6e48446658cf9142e00346f58e991cbe2a346e1865700d2428a64ace6719a2285c6f18bfb1ca20e548f84e23985a495c1d08e671922307461192411c260aa48008eed19f208b466d80b31ab9404e69a8d1507f631fc6b68bd71c7a2f1c6e88b9b06ee404a6e2cb9906ee3712851d0a323c1490e7288de2a41730840138c90a0272e7c62b9013253e16545aa5013973e46948094b9ba4ae0e8489b8b0116c235b45eb8d9f1ab2343c8608c9897af2f5c5fd8a169ddf495c6cf8bc72496343a7eccc3b18722f2a6d5cc6f010634d42498d22a34b315c241905a96532e7c10c9051200a120c5944ef18a0e144c55951379ada44b46cf8bc7226e36ba724ce49223547ce68c8d1507f6495c0788c7f063e055c3438e0b1a6a39441ca884f1d092b8e6f089e715c52cae58c8b1721162f8c2718b2b1ec21c3481251d19bc2378c5a491d11c9d485e59e87c322f135ce58d8a1720022d1c6e1908f14da1ccc71e83fb1ae63fc455f924d24f2334c7099217198e380a90bcc371a2a285c5368d2f05023fd48f99216998f17ec9048d61001638b290bc7c3167a3b1c0cb92171dfa38d4118922a9ae72c6c50b8b471b8629b43998df8a42f485c7014de19bc235cc6638d3b1de235b48d28dab1fb233a418b82a91ddd46966f08d73198e34ec7788b9b23493f666f08d73198e34ec7788cd69bc335cc6b68cc71a76142c6f08fd91b560aa46b98cc71a76482c66b8ce9062e3bba905cd732451475604191d4965322b4627525da016401c005859524b93f666b98cc71a763f645948e0322da446a594cb292416495c1fd8d151a5e35cc6638d3b24862e6c2fd8e8aa34b35cc66391a51a75331e6b68cc70a162bcc7118991192a2ca46aa8d73192a2ca47118991198e2bcc92b83fb1a2a34a462890ed1c1a17e43b58ff11eea34bc46284c31f6a3a7a7bacd731a52331c64a8b2915e6388c4c890ed1c1a17e47f88fd91eea380a6aacde10d424982876cc9518a235cc5948fd91a52321c87685131fe235546888e0319ae35840058e2ca1db27ac6438c9518a235cc59483f51c4626445608cc715e634a48a18e7f1d46068c8768ff09aab3f646aa8e08992b388c4c88ac1198e35cc6948d6d0a16325470886d90d4237b2708cde11c223f647b8925707f63bf46b68dab1c4626445608cc715e63f6484e925707f634547c18d2f2332130c6b98ec11ada36ac47484c31fae240c75e4ec1a236314c74f509d9b1a23443928cf1213a001c7048d9322153dc67018ec11ee138467f885f9141237f284ecd73213a34427c1ccc71c4626445608af30ed627ac5048cf0a13b314c88d4ded9c4626445608cc715e628247384e239c4637b46438f709bdb142c6b98d6d1bda42747c18e111bc234a47db8ff11eea388a7b8ccd71ac2002c7164f759aaa3dd26f6ce230a1635cc6b68e111bc234a47db8ff11bda)) (q (ReplayFast.packedGroup 6 0x378c8388fc9220d2ab6585927320d549c69388ffe9fbf3f7c84b501b973e39227efcb41124239da6a0cb1b17323d9a78dc2a91e3537565f98bf71ba93256271891f1e053bde13091a0a46700ac66b4b2f9976351c2758b2e95eb21848024b1197b639f45888cf098673eec7b98bfb14ea29846198a4d15ea130491987571dee325449d8d411fbe406a817cfbb181e30346cb4e038dba3a926b4cebf185a124c1ec8e8ca40348046f04b7b902636f277ecefd244149ce5c187d91a7548865858b1b244231ac9398b7b1ad2380c55e902f155a2c6c910927306be42ac59c8e28955b327c5568b3921192ab68558a91155a32ec13087e500223b72556d20d21f6332c67c5221a4e62dec6b48e0324422d8c556908d96362b8c8f28cd11afe43ec6658cf8955b285c6b48c9f24e62dec7019221155a2d8c8468b071cba2c6c3f290d11a4e263c668874f160a3b6a583cb0b1bc22af47018bff184a2a9481a902f1a4e2c1c5fb8a7322662f842b58e211e6a3d14807906715b63052701cc191c06327a910cd6916f6488487192731726138c7ff4b938bf649cc3f28b93241a43841cf8b9524452e4e5c98ca31fe249cc5f385fb0fca48347ff919521c20e7c1a88d031f3a3eac5b8803b0bc5438e58d8ae319a235fc87d8ccb19f1328e2fd922116f62b8c6518bb924e61f948718b0b163649cc13087e51ad22dec5e78ccb1d9233e465f820b0e1a0e7c6b08e1b1c523d64681870b16d22ce42f190ab08c22a446ec90fb18fa46f2871cdcf160232fc386839f1a06438c2f14ca396164414103885d1b9f373c6945221942e35a45c98b7b24e6423472e8b1b16162af464f88cb21a2332c67c8b07206a43a487d4e5d96162c6c5bd8d69193e49cc6658cf91cba2c2c58d8d69199633e45bd8abd205e327c540922121d243ea72ecd3723d639746688f8f8e9e3e3c61b8ca300212c1e6f08137157a2ffc6128d2714e63cd45fb8c9f024a1b245838f291b423d148338f39206e044478e50379636305c3768c81160e2aec81b8c2d20fa32fc386839f1ac2416c7808fad0e163ada5c9cb0b1bc2285c6b48bff16f63094939908d157a479c64f8e0323d2049409b8d2717ee29cc899826317c23cd47949035161a38847a2900f20ce2b6c79c4e039636307c66890e91ffd47a658591e896f72dec70152358e9e48d25bdcb1b24e641c47e490aaa4e749cc6b48b7b1726327c5718cc71c05349e58d88cb1a4d44ae585902f206630847648ff106e615ac83e4b9396362dec9068d61108a247c8748b93208549ce58d92731ad22dec8958e03241a35840058e2ca2572c6c8f0841f090e34dc6658cf8a4bf37c488d4b7b9ad2332c67c8e67163637845a08b0b142e35a4668927323c2332c67c8e11200243646378bf30bf629b45a38433179a301479490ed157e320455d8add1d9e24fc8cf8e03033a493c5bd91bd1b6a38b437c90a723122c7a5bdcd0f1d923c445bd91b6a49f3dbc6f08abf24da2fcc5368bff1846437474c82e7249e3f6a5bdcdd300161be41c98d931ac2407c8128b8916463eac25c9051163d30165a08de117ee29cc78e8bff15921d4c7948abf1cee30147674f939ea6345472683fb1c7a2b345688f929d93343c6944e759fba14d473a4f8796362a1c545906e97ab3afc32e83d91bf5482e5cc837719ae33a418b8b5498533afc614920a965f337c5978ddaa0470ddc18b8ce90bf6337a673cebf1bf63a9c63f8c1719cd358e48f8d6316a146fe7b78bf3237d34966f08a6d13962fdc6924e9b961613b474d4e5796822b1c0d18cd2a0932cf461d9048995b37846568ff49d672e7475951f197f647c282fcad91bc148c662986dd2461373e7f48daea1332f6c84c4d79971a2e3c5c59189165201fc7704cf79f760a7c63d4ecb9bc228244f58f3c9fc73afc6d78c8706ee37ec5dc86010db23fa65eb8c989b5b2e7477652139592484a82bc461173a3bb2683cb1b1a0d441e58d8e3d1b0e34148834aef9bc22bbc37e905698a3314474f50d9963637849088cd12546478275fc3a11bc12f6e4478de09cdf25cc6f04e738c6e37827ddc2bd1bc13d4e3d38de09ee711bc6f04fdd81e23782585c9e71bc13df634b8de09edf092c6f04b418e66378259fcb3f16823ae27dbd06718293f5e58d9001194233fc8f04ec19b262ef28cccb3b238930d62fd8c34962b05940908e79162a40ca7c1d23b0df142765c58ca89ee33dc458d8ded19ae28ac4a38dd89ee30e4c7164ded9ac2002c7165225994a46828cbc5fb232d405e58690169fb72b2455f87331cee3b3c79487f31e6a3f6c9124e119636157c32b8d36a40b2fec53692049c13422c5f184e321853ff65638af31ff934467c79047218535ae6b59020a3af223c399836523ad2dae8618c3716d53ed60038d0b09c62f8a7bac623202143b658d8bff1bc21ccc8f59001159229cc65091e11cd62afc79a87f31d9d2fe62198dc9001637d478550c79dfa345471a90c71fea30b45fc4d55973e0b6482d50a3801638b27b2c1771d113c466948ff096b30fec68a8b4896b731346298c4116fe46f45158cd70e1a0e7c6b08cbb1ebe416c53f8fa50e163a7c75085fb00fe1f5c94f8d8f098604742758bb716b62d647888f6506da0d047d34a7f868e39125faccf921d2336a70cce192341325664a8422a48737844f38daf1a1e) (q (ReplayFast.packedGroup 6 0x31fc70351c3942e2fdc53684eb241a138c3868d61180a3c744228c6f1b4e42bc5d0802b1572401a935ca1714da2fdc7948ac917fe2afc9358ecf0fe63cd45868add1576201428887731cee30146378c81150e367c71e8e0b1c9248445e38dcf18ae493c18a8bcf238608243028f3ca387470c5478b19187e13ac48f8cd11ca2397c6f190a31c8a3f4c82a51c3a38629e494a923294f32a048558e511c9a378c6658cd119f248346e1870d1ac2052480385af1d6a31fc7f151c38bf6470c8514fd38df23f4a80bcbf71e3a2b2455f8bff21562d2437e8ffd083e3f6c7948ecf1dd60ecc3f990171e69484672491bd14f929a650b8f1714d629a42758e510b9a42ac68a83fb1b0e3414801826114c643c48f092111f0e378c71e8abd183e35fc8378e23131e2a946e74f17942e13ac72885cd1b0e3414801891f04c2298c86c8f1709d642ac68a83fb142e39442e68d871a0a247c8018b21164e298c53c8a751e3a2fcc5fb8bfd21e242448ec8e571c9a2d848528f7494f313ac8558d1507f6285c1308e510b9a361c682900314c6397c5fe8f1d14f229b453990f123c241bc7398f7114fa308c72a8d35187626348268cb31c593c5e6f18c0d14da29cc8788aa9a3c235fc8374c0d942e400c48f8a631e3a30345f98bf721e22aa4848504fa09e3c5a852cd931c592ff650b84eb1ca217348558d871a0a400c48f8bfd17f62fcc5fb8d3517962cf44c690a4a42730946f19212a3df13ac8f74db98ef636e263bca7d204f490c0138bd69f433e8471e90272433081c42e8dcea04f2af48ac91e12546409c6068bf7161642428acd0031ed635fc8ac898f20dd409e5368f1c9f43425c7c38d79a54647827e2cde31c7e2d247278e5119b6020c2278d691a693106881910517bd35761128d5c995b32b49104b8f89d63584422908a971b2e345c78b8b18822db471686f9149632cc6c98fc51a2e240c7508e9f0fae35e45c58b8f1c5a292c68b8e9f1d421f5c5b68b8d16320e4c7d08c410df22cd40058e6516fe0c7c0ab929f204e310461b90cd247e04b458f50279ec210cc6e58baf204e2c7c90c9189164e006441c8c770daa3d8a90cce2d033a48647608a4b188601d4730921f1b1e001c7504d799af22c7c75b8baf247e16f494f8c3d1dc21f0c7744fdb9fb637827fed2051bc12f6e5ed8ffca3af475c6f04fbba4423eec8634fdd9fba3d928a0cbdb228139be73790d69b573eec6d54c4998923782585cb0b154138965858e24a30b46146f05151a2a23782778cbdb1de148f67ee8d1518fe21043908d1d1a6a05dc91e526197b649826accbdb1ab1441658591049cb3396477e4cfb9fba33ea8b9d1731bc134de58d8d36979f2c2c5e74b379cde2cda658cb0b196144ce8998de0a27f44fc6f0524ba49637828a9cfbb22a53a8e5ed8ea295b32b646f04b1d96362c72667cb1b199d41ae585906aa1272c6c84950c19d7e4302891cb1b2245375e7ee8dd6a3bf2f6c8ef529796364a5a554cb0b16822aa2775cb411dd547ee8fd8de099a32c6c668521196364842780cb1b1e01450e5ed9142a3cf2c2c8f351d3a3a63782935d26b1bc12fc67b78bf09cd72c6c735528796364a1a6efcb1b1bbd49de5859276a4f32d0493c524d96824932934cb4124d1476e5a091daa3b32d048ec528b96364a2a85fcb1b217d4a8e9518de0a1a349b46f0506f963641ba8b1cb4122c5460e5a09182a1bb43746f0516ba2d637828cfcb0b233d452e8a58de0a35b3dcc8d64e5da29a37828d9cbdb236545f68be8de0a21f443c6f05165968245928afd15f1bc144865a09120a2ab45546f05175a2ea37828accb0b22b13c7678e8de0960f42cc6f04f299e523782725ce4b2441354e6a98efc9c6b38d477e4d3d961634f2552cb0b154938ce7fa92209cbf397c9104e559caa37826e1cb1b1b853c5658d8f149ecf2c6c7b34f3d9e7a37827a8cf511bc1426e5ed909b24413df67be8e32a11b363477e50ab9a5e488269ccb1b1a71400658d9000a0072c6c8014e739636432a848cb1b212142ee5ed90ba9c5f3afc71750d39ede434a6f5cf6f1bd53fde7b98ff69e933d246f04f359e6a3782864d221219237826fccb411bf1334e5a08cd299233afc6484e1d9d7e38725e1cb0b178537f65ed8dfc9c1b2f6c7064e159ee6385263dcfbb18f52f067be8bc09df339cc77c4d1f9ce6347a5f0cb0b17c140d65859034a0672c2c8194ecf96823b3a766cf6f1d9940c658590309ab73dcc3ab4e1f9efa387a6fdcebf1bf53a9e75f8ea69b2f3eec6cb4e079ede381a74ccf6f1d313a4e7378e929d1f3eec7474d239f76348a746cebf1d193a267ee8e889d0f3f747434e859fba3a12741cfdd1d053a067a98e809cff2f6c73f4e7d97b639f273cce6f1cf139de5a08e769fbf3dcc2114ab397b62aca738cbdb1ce133c65ed8cf09cd32d047344d459ea6351266acb4119a92e1e4f585c70fd62f6c7a98cf115e22f1c5668ad11a8949c69388ba11c9149c69108ff5203617ec93885070cde397c72684eb226e21e413e813d202233a4812527197b6393c5608c8b203649c45ed92210bf6393c2e68d871a0a2b0450b901b157629b47248b8d170e28246fe8cf11cfe2f1c4f591451fbe397c48f86871ab549c69388bc7141237f2938c5cd1b0e341457d908f225a3e1c6e88cf923c2332c9389097155a) (ReplayFast.packedGroup 6 0x29b4734851119e22aec7248ffd1c5a002c5678acd18e634d45a78c5b20fe2e347ca900aa25b346484d85cd234a361c8968d0509fe2d4491285fb241a2c8c5938a7d2122308c2128e8915d63a346038e1f19b631a40598bad175e3b9477e85c702ee34746c64be9a3c23e1c6828d870b9a34649128b4f14f93c9e5b08acd1596382c7498e2d00161be46b092259e02335a749ce9314f92fe6716800b1ac232fa6c4c9eb0a0e3dcc5788dcf0b423bc27b9cac1236639f47e4c3c91b9d2ade71e89eb23be373c6ac92612182180418a8ab70796387478e8a16969f34545a78d1d004603440bb8ef89d27141c749507196322c5c8388fc9197e35347844e938cba45147494e0d95e62b047068e7d1b9e3dcc6c4526596322c5c71692650df22fe47b0525da002285c650925d1cba384c912908f1e4e29f492e8be916ee3b0418b8b54a44b2d8491291e124ca2fe48615225942e335482f8d369e4f400450b925d1cba384c6508f27050247843a792251c593c9e92e83d92002285c72e8e130a6a2ef45258be520be3a145e68c7f2455497692e90c3033a40b437c8a1723d62fdc5398f2714fa423c1ec91852002328450b917b17f62fcc5358a6717ee384c5e68ec124ca38b418b91e11496476c5708be5245631fc1188e871aa631c4311827d22ae40428bdd0011942285c8478b6d21f245ec7098e2d0df2292c5f28a8d18fe124c32e8e09232248ac705874f20b2430c8f591e11dfe372c53991db0292354a546ce2d0df2423c87c8b99151a371c89b518596c2477c6ac8bc7230a406c546525d9e4e29f450b8a8f1a6e49745478d372002328450b8e131d8238b49328317149647845f28a6d19aa3ff4570922b23b62d841188d531a6a455c719525d97e6308c2128dea9e4f40046508f2724ba3c9c5a38c631cce38b459c800b1bea33fa92ece131c5a499452591e117ca2b8418f922a9e4f285c80090c323d629cc5fb8f1d18de1bf47248c531a2e384c7938b6116ee2e6492e4d179c92314c601819d205a292c68b8fc7200232845fc8dcb23c22b8418f8e310972464486a4a8da11e43e46cf8daf142e2e9462b8c99062a37ec4a08e0b1aaa35ec8d28a8ca2f7423c87c8b99142e308c2128e991bd6384469b8dc314e6025c78e8e0b072a428c6fa8ce3162a3bcc71982a91a6a45ec89b4f27942e39745f9908f1c7a27ac793908f142e38f481c8b0115e244dc27f910b001637d47e69137158240046508a0919e22e1c1b291e1162a3f5c8d087e51c662d8c5928def1c9940e65e38dcf20360fd47788e0b1c5a1be46bd918905b2120c5464f2794fa109486091df1b9d2a368f58e3314e634d41ca8f1c962b400465091e116763f5a913cbfb08ae31ea5bbc5171c9147ce6b0870b23e539e618f920d0e1a3584780870b23e73a7c59bcc531c91443e5368bff03462bcc8874c4d8a2e2e745aa4dad973a30fc7588cd70e1a33a465d83171b5a392436a8f1b237a31348c588391ec5482e5458d9f170632c2570cae116c2482c7244c7d800e08646298517173231f48024ae1942e382c5978c8b15c249cc59b91f3145639228f9cabf0da230145369121237e440c68290911a6e33e46658de3142e39246298cd71ac21c2c74f91f30d0e27ac7284b37965e3e54716800b1ac2335a7caca2b1c912ad60ab8e3495c32afc50b8e0b0da229b48908c051a6e33e46658b2f1c92314c5048ab31bfa3a8c73f8c87008627ac5709271156a3e545668acb166e39e463f84ed16ee489a7cacabf142e382c5369121180a34dc67c8ccb165e298c5308e3d1f2a2c5450b8a6d1c1644845318c0514c22a342ab8e3d1b9e3dfc7938b2f191e40e45fd8f570e123c727abcbfb14da2ffc55f8e77124213b40a28f5705ea3edc3c180ca962b373c7b8922709da2c525bbcb771c5946fe53689211ced489e6f18e511c9e190c9134b2f9c1629f45978a7d1c1646fc427893513563dd449a884f142e125c41f828f1282289c6e78e3d159e2a2c64d8e8f206a34647288e4f24be34d27bacf751c163a6c50b8a6d1fee382c50b8a6d1bf241545ce8e9b206a346472690f5062e33a461a4ff79ca237e481a4f759cbe38cc82a8e4d027a09f47ba8ce9186946fe50b8a7d1c1629b489091bf092e20fc4a08a27206a373c68c8e3d159e2b2c64d8ff71ca241547478d3524be393c8d68abb1c92476462d8e4d20ba165487951bf942e29b47059121180a29f474d916d220640d48df8d0521222b5c6a04b2f96c21b448a28a090d422aca92fd055173a0b2c92f8b2f11dd3a3e5fd8c2d1d1d3fde68c8d15142e29b455f8ffd1a6a39a48ed8c5d1c9a3fdc58c8b1707b23f748ab86231d1234742ca822d18e248ec65a8f6106223b927fbce4f0a6a3fda6a0ceb11c0e1c3468c8a7d142e39246a08bd51ca2420472791531a6a3f4e62d905c97ab0f6432e8bd515d63a2282ac8611c9145b67248bb386ee2e6466b870d1ac233a40058317205a3bb45d9916d163d40d62e68d871a0a285c8df8c051a6e424467c8ccb1bc640d4703c91f20423ac61bb8e48a06b35840058bbca2431f1c8905277a12e367c53e8abf184231dc93b9035083e4242668c02b1c912a065478a811a2a285c68c8a6d09d617ec55f8c5f1692378c67c8dc30866470c66890d91cd631bc7678805211a04f4928839f19d23e9c22f8c611d62))))) (q (q (q (ReplayFast.packedGroup 6 0x4a8c637924f1d921b742618e00a0a31c2c62986dd09863a7a57fca1723d62fdc539908f1afe34541fd90011942382c57091e115fe32bc82892a124194146709809718923ca45e38c812036315c82852a19afe47ac68a83fb2002328450b92a109d632ec00891a0a54347845708b8f1c2639ac93592a29b172b848f04d7fa00232846bf8d8b1c664a8485584eb2506384c86891e123422c7627585fb16394a0e8008ca1171e3fc469291e1250644848f552a1a002328450b8e5d1c264a846b9928323c14a8650b905f23d5362e6bf8d192002362c7f892a11c2643ec8008d7f1b164a84709919915022d1c73350fba156265487d8de31b362cec71452a19fe2285c8008ca1233647846028d3714da37e26b9cc731ae637826c5c5fb211e35fc71e83fb2002328450b8d8b21564a848618fe3142e17ec6c590ab2542430c68c8c631cba467c6f190db1b353f8e709919b09c647848728ffd187238d2950cb47242e4a847334d8b8bf646646c58b47242e399a6c5d00121862a04709881323292a068f59001194246648f0908f1afe38f41fd8a1723f62a026bfd0011afe362c7f18d8b1a32318c5968c631b1640046508a17233233c473391e1168e384495191eb24d60fec5404b2da15633c46f18d9b167638a27f1ce13123e3f8c409927b232a430a7f1ca17200232848cd91e114da247c84790ab1ffa17ec90692170e1a358486191eb108a138c5fb920317c62ae478e8e3518fe0c7c1a88c6f07f63b2468e8d9f1c9203445d08fe3200d366e50b8e5d17e6318c5ff90011942478473390d914da49347088ffd1dd62d1c37e8d371e523f6c8768d9b03e9362e6bf90011942285c7198d8b0bf638cc6bf900119422cb42fd8a17200209848d08011197648247098b1d19592cb68f08281034642ac5dc84eb0ade337c6b08ce9108a117c8688e1310263abc5968da69b17362c8f08261158640046508d8b23c209849068cbb00224682561ce13195a46840088cbb1b2a321c2b78bb922832b0450491409b1738cc50b9001157e43447098b8f2156417c9348d36971f48346b08845123e204c5c784e31b4d2e3e9068b8f2185434650b924d21a234da6bfd001194235fc6c58e33158634948f091211b1640046508d7f1c6634948f087e5158613ac2fd91eb16722c7476d512189d640048a88e13241a32ec00891a09a4b285c53a8d25126a4482561ca171c6629d48008ca1215632b421c8e131586483467483171ac221143868f5f1eb2353465d891f142e14d421c8a750bf64a0c3f28fff23d6138c8f29195192a2ae44e590e516d231fc6388fdf187239d45798bb7189e321c5dc90071c920fec7dd8ec923164592561d1e1180a44868908d36a2cb3c6c7764d8b9afe362c5a391eb142e40046508c0523c22cec7144d8b9afe430c59e8d8b1b8640046508fff23c21f1c8b24d8b9cce09843f28cbf197600446c5519984c217ec58e91989aff34646bf8de315863df48598b6b2155459650b8a6d22c92dae8618dc31c160fec2fd8e67241230dc5c78c7f140223d43438e591c6a3b246168b6b21ca327c63087e3183a1e2c7468ae5178142ce8008ca11efa47846e190b32186382c1fd8a17200232848f08ffd1c6a30ec59e898d218617ec73391b9241142ce7198abf24d13df68618261167217ec3f28d8b002232ec8124ac3a0022b0c7be8a17168e47ac5fb8a731e3a31bc8598b4723d6382c85791c31e222e7c5cc8ba1193a2ee48be8e32a387285c2fd849f04c20fec8e1802b163a337c53d870d1fa643228e1ccad167637ca859cec9216646f48574f7d9c2609849068cbb00224682561cb4723d640046508a1723c22b0c50b8b4723d62fdc5398e0b07f63c74637919518fe3df4719920d238633a48558ffd0dfa38d47888db502ae064462d8ba1200a3b248698e589587384c73590d921da31bc55d8add1b6a493c8de8ec8a1672da471450d381a23f8a7bed05f160e42ac47a8e349aff35fc7be8d7f200232848698c7f1afe382c1fd90fb09c631fc5a391eb142e466c8728e3318723eec8598ec8a1a7478467890d3142e2d1c8f58a731c160fec5618e3322d6470c61090ab1d923ff455a4f7da32a33c26bfd0c31b8640046508a1719e24a0c93c91e099e340047098cf11afe370a869c41f090e34da561cc7f142e382c1fd8b0f1c6a003491390011942455469b91eb250647845618ffd2156373c343849d225543ee8008e13183e285c5f98deb21f6434a587cff11c1631fc47a8157032242ac7648e5918520f640688dcf036237ea813d0271d9131ee7f88c7b1b2e373c6038b0f00723df28cfd0011c262d1c8f58a91142e2fc455e90fb07a6467a859cb4723d6285c8998e0b07f6055c71a90b31bc133c68008e13142e2d1c8f58bf714e62a4460f90fb157a388c5528dce9cd31a8c3438eb89dcb3b945b94d899c7a2d846c48e0aa2eb2bcc8ba8dcf0c0242ea675cb7719d52a2e7f8921917713c9e8b68f269cc3214429d8e9f1d421f5c6c74a7f94fe401a5f4cb99062e2d525fccdfb21821b646e74f279c5a002c6b086f916c23c9c9128ab714f92cfe59f922b1ec13c9e7938acf159a2fe45b08e2d00161be46b08be91c5a292c730800b1cca358437c8a8b150e27ac92e8cf9158e0d9450b8a6d1cd231743b9893f0a2233c47248abb225a2b1c4f58365142e) (ReplayFast.packedGroup 6 0x49748008ca124d6491c72f8f0b1c2247843f285d51dde3b72785d26b1afe49749238e5f200232847098dbf15c247843f28d7f1c5a002c6fa8f0a9ddf37d48514dbf830635fc4098bbd1b7e3822923cd7f2002328450b92471afe3bbc652900124d6328477791e116761f9476f901b200248d47098b3b18de32e45af8c6f083632a47244b5fa3d6025c70584830e253b7e5288ede994b44dc27f8ca4a48f491c6bf8c5f162a37d48515247a3c229b49518ae11c262cfc8f58c37167a1f0c8d74ca59afe40ac6528b14a46b2cec3f28d7f0e9e48d484f924709fe294486190cd226d3bbe6bf908f200238445708e131c5a1be47778d7f1c5a292c5f28ec109a6285c18f922b1d7a38248618b5f0306345c75d8c391c953bbe7248ba1234a3bba935d001194249ac8f08a1714ea395c8878ac91a6d49ae800926b1c2649946bf526ba002328470891e120a335fc50b925d211e38f458387e520a2382c8518df51dbe46845b48b390baa2c8c86190ab033a45bc69a86f9072635ec7d58cf1897244da7e4c5131f91454e5738ea69aff35fc68a83fb22a640047098ca1142e33c49358d9b1ded49ae8f0924d1c2249ac69b4cf1a11e35fc68a83fb1c7a454c6788aff1cde39446f18a172002384c5f990d91e3a3c5c539919723d5366e0088cbb197d39be6bf8d1507f639bc705908f1c7a366c7648ab71c922ee46bf8d1507f62bfc6994d9b9afe34541fd8e6f1c16423c80091531c26285c72e8e3d19e232846cd8d7f1a2a0fec7378e0b211e285c71e8c8519c235fc68a83fb1cde382c57f8d3299c32ee44f5923d145647cc6ca4c859afe345472483fa9b3747846cd8ffd1c22378c7248d351dd6393c5dc8b771c8d39be7379001194235fc68a83fb190a2b848f08aff19c2397c6eb8011197632fa6ebcb3b04c2427a6f5ca1717e63a646f580971a6d33866bf8d1507f639248008ca1190a2b848f0826122a6384c84789951b122e647588d9519d232ec18b801119c2393425285c71bae3a0c63792109cdf423c6bf8d1507f638f480091531c26454469b810d1cde3b246508c8515c247848f58b39189630fc7248a2b20a2335c5dc870d19d22e6418b8f630daa3bb284fc7e51db5454e6bf8d1507f6423c87c8e3d22a63b246298ad7213e382c5f18aff2002328469291e10e9e41445dc8b9916ee33ac6458fcf18fa30e461b8b031f5e342c94f90c321ce3982645c74f1afe34541fd908f21f238f48a98ec918a62b5c57f8c8b17322ddc67591671f9e31f40ab8b031a164a7c8218e60a0a317e45608a0920a22bcc2fc91b2a2a735fc68a83fb213e382c5f190011942285c8a98d35187245fc6438ae123c21d3c8e38fff1ac2138c4228c92a2ff35fc50b8be31a2a0fec84f8e0b22a634d461c908f1c7a45fc6e78315128237ec63f86d71a3a27b475d88451ac2483284fcaff2002328484f91e11afe34541fd908f1c7a2f8c87c90471f6a34cc5dc8af303462f6c5888dcf0db239e4764504795fe423c6bf8d1507f638f45638bb91a673ac46aa4fb59afe34541fd908f1c7a2bfc6438fb5177243e46aacb9919ae33a465d83171dda3c6c62b8b28967f2fdc78e4fb59afe34541fd908f1c7a2c5c724891f1f69427e6bf8d1507f62f8c8478e3d213e2ee47248af30e9e2c5c7da8b3f11a2393417b8edd14a200446fa8be50b5e2b045048e711aaa38f458091df1a6644da6aacdcf178e180462b8d551d92430c18f90469a6723a46998ec8967f35fc68a83fb17c6423c71e909f22822ee27dacc870d423b24629831f1d3e001c29d8fb51a162cfa84fcad3213e37d42d781f31a1a1c047ce80111afe34541fd874f15fe39246018b991de644743a78b991c322e2484f81f31a1a3bcc5288d55055244da88ed0c309c6127c88e90f316e222ec7545167a2ce1c2c0038df51a1634425f1cd7f15fe2f8c72f90011942247c9068d61108a2ae48f08cbb0022468255ccd1507f6285c7fe8ae1240634d25f1d08f1afe34541fd8e3d1b3e40046508a170bf648348cd891f1ac233a48f0884514da2b8490b8e79218647ac76484e317ee2f8c55c8f1d18fe404c6378d1d1c922e8486990049ccb3ad42d784d31f963f447328ed11ae21f4c7724aff9afe34541fd8aff1c912b768008ca123c2285c7098e6725462d1c56e90eca0a337f46e74e6fa2fe02746e789411cdd2bfe57f8d7f1a2a0fec828908f1c7a2e3c7648c531f1a175459c92969d5b30dc3438eac9f1b2d1c8008ca123c2399c5708183186e204c7568f8d1d3d2e3e5478d37168e423c68a83fb1c7a40046508b8f151e34dc8478d1507f638f450491df1b9e2f1c6ac89a7062a18048608c571ea2320c8bb8de0990731fc64184b30e9234747058e4d0ff60b646ff827d1d6a16bc7e88e65203a3b9a5c7cbb917322e3c580913705522ed418b88ef1a1632bc6a391c523c2399c57081831cb6204c9174b8f9c7a373c5e389a70b420c545c78c57173235542ca8dc4971f382c32589411ea1471659c91c4a0a335fc68a8cd107f52bfe8478d7f1a2a0fec71e90011942430c57f8df520a247846968ae1171e3802828c5d5093e3b7257fc845218647ac56a908f1afe34541fd8e3d2002328450b8aff1526384c8288ec91cd635fc68a83fb19a24a846ca4e6ba3c239ac92792a29c0340047098a1723d62b5465091e11cd6)) (q (ReplayFast.packedGroup 6 0x159c6914cf3a00228ac7938d19169238cc2e691e719b644546748317189a2ec65b0927313d628242838ab29f971c848f94fd18bf610cc7e88fcb09fe27045d88b7319e62d8c5b288ec9e132c5c58c8f08a09f36048014aa5983e263c5524d819b023412954cba125522e248274ca19c7e448a800ccf918bd36066c08d8698bf285c62f90011942384c8f08c051a6e29b46fc4e139c261d3c8d08d7f03e632cc7164c5f9afe317c0f98cb31c59317e62f8e130e9e468262fcd7f1c26317c8008ca1142e423c8f08b3f218649ec1fd8e3d24ba382c5b08bbd1d8236fc525831721562f949158c7f046234d480d8dd1244e37a472f501b9afe2ef437c913720360b6482d8c571c9149ee8008ca123c22cfc8618d7f1c26317c68a927b1a2a400465091e1167e370c934910f24fe384c0c18a171b624322934d0ab157e49a293dce3324f62cfc8618d151c662cf450b8e131ffa38d491d9049131a065c7e5922b1ff608c4857527ba156060c93d8ff117722e746e391af08362c7c6bf86f91c5946be6bf8e13167a30dc8d75227801a489a93fce13200232848f08b3f2186285c93f8b071c69443e6bf835b196638b259fca17168e47ac59f905f160e443a59fca1714da35fc7098b4723d62cfc63784e318be37246e58a4b1b262f948058e131afe37240058ce31b96285c5368c5f24ba476c1fd908d1a2a05247198ff122ae2ee2805d10f03de402c5808cf107f634548558183152637047f88db517722e6457a500b9c2635fc6e48a4b17ca002c50b8a6d168e47ac59f8c6f09c6317c7fe81ef2016285c6bf8e131ffa37245258be50df2423c5708bc71c922a4c80d91a51cbd402e1fd8d152156060c5498dc11fe236d45dc8b9910c2402a887ce131afe372c88791cb160233c41fd510f9c2635fc6e48a4b17ca1be484791cb07f62b845e38a93203635ec8874cf199e22b82887cd352155472e7098d7f1a2a38d485581832395384e62f8a1717fe40046508e1317e6443c8f58a731c2240047098c5f1afe285c5e48e0117723b24716800b1bea338c7338cff16d249342ea8cad16aa34545bb83fa9c23478470892a3157e43447948c051cee3b3c8768add100a2c3480a869503ea16d47fe8fda9c03423c71e83fb1a2a443c86190011c26285c9268e010baa32b25e4d10f2186127c6bf90011c26285c5e490011c26308c04e8dea979349342ea8b231792399c656819d1a2a0fec92e8e0b1cbe491c58386f9072633fc69a8fab16d235ec6784e019792399e59d8cfe979335fc0f98cb3033a2f22926d10f218635fc8d081f3196606745e4510fa00232848878a8f1a6e285c800924d1c25443e8f08b391afe38b40058df519fd317e62f910f168e399c6bf8e0107f6345450b90011942317c8f0910f151e34dc66a90ab030646348df8b0315f22b1c5848bbd14962f947048ead102645ca563caf1142e29b45ff8ac7184e3cd468a924f186e2cf493f8ec71c6a32046188f48a49f38cc182924e960746fc8c68e0107f634548008ca118be47848878b03237e38041fd8d15142e40046508c5f23c2443c5478d3719aa42ac0c18d7f177a292c5f28e091d5a204c7f88ec90c02373a581cb031c020fec68a8a172002328462f91e1221e2a3c69b8cd52156060c93d88131c6638248a18bdb108a42346438d2d027a3aba581cff11b9e2c0c75d90cd163d3aee5638e3307ea2bcc927c1a31cfd46fe8878a8f1a6e40046508c5f23c22b1c50b8a6d0da2334a8c6cd7f0df238b2887d1eb159240046508c5f23c238041fd8d15142e443c8618a172002328462f91e114da38041fd8d151afe463450b91eb17ee430c8008ca118be47845638a6d1c020fec68a8d7f18c6384495191bf15ba43b47758f291d9e493c55d8af121563204402908d033a40ac37c8ebb23122c7c64e89c11e222c6c26190b11d7a15ec2d7890324623f52858cb1b09863af48588903039648c45c24ebb9d9236147f891a5236d463670984e31b92372c5258be5231a42ac7fe91db06ca38d48468c3906223aec72c8c7f13d63f72887d10f1c6546368618d7f1b92292c5f290011942317c8f08a1723d630147008183152646347f88c7f0d0e28047648e590d4203445fc4c5f9afe317c66751739fe23b248b98dce9c0335fc8008e011c2649948008ca123c22b1c50b8a6d1afe40047008e1324d6497473b86d10162382c8b18dbf1b8642ac6e581491c993806935908f1afe40046508a1718c62fcc700916f1afe380462f8b1503e632cc716516fa3c229b49518add1cce458c7248b4722de34dc5d090ed0df23ca49278af119022efa8dfcac70da246fa700d0011942380457091e122a2414459c8d7f0fca497472f85d51db607cc6598e2ca2a338047058a1717e649ac6bf908f218647ac0ce8bc914e64544794831b18921be47199271190234d48d88bc69c03318c6bf925d211e38f48008ca11c0232647778d7e993335fc935925d1932429c59c909f0baa414472f50a79afe285c5f990c323d629cc7948c81214d32669238cb30df235fc8478d9f142e2fcc9358daf2002328489b8c991602406c6bd8e2f16720b64623904c9c5f430c8f58a731e5232045df86a10c0238bc69a92211bc23fd40ce914d24da2f4c69791e12376002a700d1e11cce43447248b471cbe428c6968e00a48f38b46bf526b9afe) (ReplayFast.packedGroup 6 0x39246c48cab190e28ac015837714fa42ac5b0811b184234d45798e71185a454a655ca1714ea3d746558b6115e64a2c6398f5d251632ac5b08e4914fe2f0c6558b61142e39246018d89247242ac69a800d227e3ad47658bc698e729f4350811b18e639c45238ae71c3a3c7253fca171b121f64103885d1c16373c91c8e3d21562b2c69a800d14fe335a91ccc53247129fe6298ba10e1a47cc53f8c7f178e2b3c691528b99562d845798e491b1228249458af3142e29d40068d5b1b3e38f48ba913f1a1e2f1c6e88b5aa51734d48558c351ac21c2c5cf8a7d18a63a7c2618e0b0fb23a8a5cfc11b21752d6e5cf8b5aa27f081c89f4d5b95962b446ad4cab942e39246c48b990bf632ac69a800d1e2e337c67483171be132ae5cc8d89215630d467483171be13d768008e4915822d847ae83771996362455e8de3186a39427aecb9919d20c5c6f84a6394c6285a7c9ca63142d29865308a169787382c5e18adf1d452bf69218b7715e22f5a753cd1d1a6a30b47534afb95f62bf46e78f93027a334427585fb19be1c346748f5d1956117c9458ced18fe35b469a4cdda33247825e1caf30bf239f274dd001199617346f18e9b196241ac8f38bc320de424466d8cdd1c6e478458b8b191f1e44346804b9b98b62e6a639caf3158a046c73e4be999d22fa26c4ca171b1231cc5b08e1518062bbc609914a9c2b40046c48c7316c2385471e89eb14ea14d43b58e0d1d0a3c9c7248a2b15d23f247058eb51c8e2f1c1038b49160e34d2574d00118a6362470a8e3d13d629d429a876b1c1a2bcc7938ab31cfa0d5c5748ac51b9e39d45a4913f18fe444a810d1f32041444e69a8e9f22261c2a639ce491d622fa46748cd69d0b285c7428e0b1c9231cc6998d8921322d82742cd890a6a29f41ec865d08723a125bbcac11842046c81881af1ce136268008c7319963c9c7248d8917320ddc5bb8a7d07b231dc14191150e1a0e7c6748cbb1b660c5c94f8e491b120ddc63b911519d20c5c797529f9c66393c68a8de3157a308494f8c5b2482347479e83171732125c7768e0b16523c6a79ece25017606bc79e85c721ea393294fcd1518e64a7c69a8c57169a35a43628d1d991a034463488e31a3931de7248d8906ee31dc67483171e5e400463b8ce9062e32ec3868f2716ee29f460e8e491b120ddc5cc8ccb1c66393c2e68de319b6113c8f38d691c1634d47768d7b1e3531de8008f2716ee29f460e83d91b12332c63b900116ee29f491e8e0b0cba3c9c60e83d91c9236241bb8b9918e6332c614923d1c162ddc53e8ba51c7e479c24b924317be41ac6cf8d05241a425a71fd0011c92315c7938b7714fa30746c48377173231cc6658b491c7e3f1466d9009089e414c6b486511a6930a689b82a91dda16546148e3f1f8a336c803844f182e3a3263bce4f0b9a378c6c38cdb1a0a113c571910507a600e463b8e1f1782367c6038a9d150e3a347038425212130a68f38c29092e2f7c5e3906b1a0a381c84b523d9c9236246398d32983b40046108c1d1c7e336a5bbce491b120ddc6398d5516ed36268008e491e4e332c5b089eb1412362491e900116c228244f58e8f231641cc68c85cd1b0e34146538b611b123a3c8398d190b9a361c6828c8f1b5631bc50b85fb1cf23e8459d8de4994f29f45e7811b1b9e44145598e3d19b60d947c382831952478291ece331c9e17346f1918b247a361c68289eb179e046c6e78ab31c7a0d947c391e1197e329c77b523da47a29f2654cb3b1bcb09846f24eb59456314c5d08ba5174646947308d6122293b2e5678acb1a46335c63f91f29b5739245d09210a0e72d847248ba11b1227ac68a90731a2a2d84747918b1b12282456089eb1c9230845e7811b2062373c5598c6b017638f43f58acf159639346d58c911a6a3b2c62d855b174209ac1f28eb50b5e1cbc200915d195632a45988b451f5209f477a4ecb9a3a05dc0688ecaa0e729f46298a2b20e6391c6378d351aba05dc0d58e86992330b42498c909d1f40046c48b611e4e2d247478e3d156e34d492590011e4e2d245b08d891a2a3a3c55b8d351c922e846298a2b20e631bc6ae89eb02ee06ac743524b94fa492c24990c11b9d357668e884123e63a7c80f853b03b60f0c45d91a5226e234c6ae50739456314c68a9073200e404c386853b1a3a407c750817718ca32347654ab79c922adc53e8a2b1c8d3a3e8008f27220634148018b491b122d844f58e49159e2a1c5658a17247a29f46d58e8f1a6a156c62d8a85200239247938b49159e2b2c50b8b6113d6362491e8a7d1d1e34d462d855b1b562bec57e8dcf1df6345471f8bf3084a308c67d8ecd1c9a318413e8f9f1876441c86d814923c20d947ee8e891a3a31c41358e649f3f156c7cf8cff23c20d947ee8d1d07ca49146988ee8950b425c7ec920d04622a143864e8f89263a3a91eca171456335c91e91f29b1340045b08e491e4e332c7058d8917622b345658b491bc63a4c7278a2b189a335a8c5cabd13d628246794cff967633fa69ec85d1a7933ce1038af11ce12dde7248b77173233cc8c58b7719ad45960928dcea3171c346748cbb23160c5c8b24cf39c1633cc5158cd7200232046298f2718e6382c665870d1ac21c2c6268e4f1bc62ec45cc8e9f253e01fc8034c4d99d20c5c3868c531c162e8462690071b1231bc0418acf1a6a))) (q (q (ReplayFast.packedGroup 6 0x33468d28ef11e21362668a8c6d1a3217347648d871a0a332c816819d1e0a424c85fcd612419424e68a8b431a3217346839093217d332e00586f91ac2489268acd15168737b41fd4c5998b22d0a818d2191a7a40c46e781af19e537b68008ded199636246688e511bc63ac45b085cd1b0e34145b6916d142e17ec5628b8914fa2bf408d8d9f220a3e1c66d8ca923c247ec93b920d242e2cda562d0010bf637b46658d8919a239446f18eb116c22b142e690ab1a2a45b45bb90010bf6285c7588b611b12334472885cd1b0e34146f68ccb1bc62db48b68cd71cf23584674870b17463c6475b8cdb220a486471e8ca91f0e425a5bbca7d18421a8408d8e2516ee44146358abb19b6392466b870d073e2e6c6d98ea6966f43a46a68f089d6f2cdc75b4eb1a2da3ac4797831719d2335a668ccd1186a33443868ce9062e2e0c5b08bc7200248dc674845f0e1a2db46f6916d16f648dc674831717062d845b68d15204237b477d8f871a0a13ac6205021a3c213ac8108afb22d92dee68c8b49142e17346c38d051f0e2dec84b4bc79c7a2f1c8f98a7d0d4249848ef8dcea3e733448f98b6c95fb29f43508afca12f47848fd9096988333a418b8b8316c22b041cf8db322da2db46688ded204229f43508c2102362ddc8188c41157631ac1418e490c8634746735237997600448b686a7246d2db66f68b6d220634146c58e3d1b12466c7288d191f06382c8b68c3509d61c34674845f062e2e0c5b08ac1178e3f243378e4d027a376c3218e48978f45b45788bc71aa239227e4cfc91ee62b7c73f4b6d9b12466c7288f8316da382c8f38be91a0a2f7c88a8ce9062e2e0c5b0916d24e641ac7c98a611a9a0e7c1418d191bda2b84275919923c2482c5668ad120f21a8c9038e4d0cde1c947a98d4518ba31c47814f539ea62f72905d06b24162af471e8be11efe3c9483b8fed0d4636a49038e4d0cde1c946fe8dcf024a3d547a98b129eab1efc7aa4be99c16482c6c4919b1ca245b45f48ce9062e49cc5c18b611b1638f45f0906f15c233725f4cd89233639447c18c349b1736248cd8e5122da46646c54b83a36a45b2939d1b524e5466e8008e0b1bda332c6f1919b1b3e2e0c71e8be914fa17348f38cdb1b0e3414905916d15c236b45b08be120de32848f0910d1ffd2f8655e8be104c6303c819915f22c9466e8008be914fa17346c38d051bda332c6f18e0b22da362c8cd8dad155a425a5f4d0010b9a361c6828e0b1bda332c6f1916d092e2fa478b8e9a9f0740047058ded22da332c6c48c871d6233445c48b611ca229f42e68de317d22bf46c38d9f1a0a3c5e84b919b1b152db66a4916c9b173e1c6c54ded9bda2db466b8b89945639225b6ce4914fa45b46c48b6d06ee33445c48b612156477c716800b0df235849068f171f0631e469a9085178d3c5e53e8b6d1b12334472885cd1c5a285c0058d6116a23c5c5358b23164232fc65986f91b0e34148018a631e120674597916d1c922e848d29187097244da597ce0b165e47848788e731846025c04e8e989c8b315c7224b6da2da39245d08b6d187e407c0058d6119ad407e816910b0786067489b901f18ae1c3465d9267166a31e4783516d9b1245b45b08cab1c9e394472f85cd15e6361c6829055195636247278e511cbe300c56a8e489807300c7248c531456453c6c98075000e3a7c75087d71b1e442c00586f91ac2489282aca7d0d42415471e91411f0e068c83891e09c9f334461a8cab1ac2002c7164caba00245b45b08ac1199636246558abb15e6392472f8e331c9e34542e68de319a23f4c8008c5f1b1245b45b08cab15e6397c72785cd1b0e34146658de315e22b0468d900122da2d846558af31c9e17346c38c8f1b12397c6688d051996378c7198e4915762b3c5658c35242247cc637897f1c1634d45568d23212e31fc6b14d1b9c7a2f1c90c8dcf220a34f40928c1f2066346c26184eb118a35ac6284d1b9a36382c276826320de42448f08bf51ffd3f4e53e86a1023638946108c35220a31ac386839f19b63f4c6d982831d4d32ae800916d199636246558e5f1c66393c2e68de31b0e29a46828a7d19a23d748008a6914fa361c6688d0522da2d8490c910519b644548f98e0b196241ac87c86870b36424450b8d3504c629cc8e950f994d229f466891151ac21c2c88890f89ebb38f461a91f31c162ab484b86871ac543e687c8c531d3d47ce26191f294d345b45b086a116ed32ae6558ad51c9132ae8008cab22da2d846658d8914d240047248ccb1b12314c5158f5d1bc6394450b8ddf23a21c2c7624a6994fa1a8408d90552282378c71e81a31ca23bec53491e1163a4682655d16d16c22b046c48cab1ca2282485d8ea314fa382c2759020a0ab45b45b086a124c241546e7502199a2130c8104d939b2633a488c8caba002332c6f18f5d15aa392282ad16d23be2d828b6cd8922da397c82a8cab062e33a461a4caba2da39246c48e5f20aa2e645aa516da2da40047248ccb1b1232ac7248ad51eb932ae6f18e5120aa32ac61a4be9892e41aa650d20b170641ac8485077a0ee3dac9058ca099572e6467483171be13d767ae8e4919562fa472491531c920ddc5b08af3173d454e8a98b611732335c67483171be12fa653e8a2b17d22d8466b8fcb1c161f645048ea297d328ac5f48cd6a2a72bcc5cf4cab9eba) (ReplayFast.packedGroup 6 0x35847b0800b033a2f4a8ebd1d71ded3a665f98e9897330ddc5cc85fb1d152bce5798ac10ed626ec73e4cb39692495c2e68d87209e32cc6828f0920e235846b390ab14e633348f08a17157e2f348388ef722c634e46dd91ed184639ca8ebc9bb23ad29ce50b8a7317ee2b245ff8ef71e523a6469f8ffd157e3bac6028ece9a7f41c48f08d3f1b763daa74ccc231d3132ce50b8b19162e495c2e68d871692413c6828e2d1e1241c42fd86f9072632cc6b08f611ace48348128a91033a10cc8558b231e1e2a5c7198c6f072a3f445a18c5921fd2a5e54b8ccd1af247b254bca97152a3c72739ce7323da47845f990dc9d9f3b3c92c87f31e693a662128e98a0fb34f483e52518bf6285c906925120be42aa59bd159166e48328acd22522b24782643ca75142d3bde5698ef7190e31ec6ca8cbb002209848d04c7b9dee31ec6c48ef71b6a38cc58b8b19190e335c3868f610866444450b92570b9a469c9094c7b9b122d2476491b71a1e321c50b8c7b1d9246dc6878c87142e35245d08e03174236245a48d0f16322c5c92b85cd186a190c386839f19d2401c7b08d511b660c5c6228b4d236a01a469d8a7d220a336c1ee8e409c0742ac8018e03123e408c6f84c7b9c6631ec5aa85fb16322c5c2758c350e1a0e7c6b08f61108a10cc2718da721c12d5690690ab19d2400c18b8b5498f7413c6c48b4918f648048f04e03a09e36245a48c7b244a47826dacb171632321c66b870d1ec235843858ce9142e495c2e68d491b6a380c5a48eaf1e2936d68558db518aa2d0c5fd8395163629cc78e4db596922af492b85cd1b0e413c6da8d05244a46dc8f08dd51ed639cc5398e23154a373a801c9eb1a753bde77b90031936421c83f843322222b5488d5003a0062b4c78290bf24ae36242e68acf1b1235242718433142e495c2e68b49209e17ec48f920d21c23a943868d6119d242ac4228c6323c2360482b8a1717ee29cc9068ce9062e3584385839f1f3a1c345bf8c53174228ac74f91bd23aa31fc02c831f18de2d0c5b88cf722ae474c55e8d29177232748188e45190240ba8e9d1d31fe1415e8db8f01062e3c5482b80bd1772423490c87eb0e4a2aca567d1a71c653c1650b8d8924ae17347828a171b122b3c6a48a1724ae17345a4904f1d4a42ac91291e11ed636045f8898f15c52b3e9098e32a22317ec8888acf159a46dc6298a2b19ae0e7c6b0870b1d423a7c64687d718fe396468f8ef918c231c40bb8fa709d642aa83ec20720f93bde65f8cbb00223bda801cd0f20062b5488d50038bf62c5c58c9003241a1c347b08d4d0866325467483171ac221141cf891f1b122d246878ec9236e46546d390ab213234ec9148b54a32b3b248db8d8916922af42fd9003241a1c346748d0f1c6646545d090ab240e0ddc69d8a0919e641f46688d84a40f0c5c687920721563b248db8abd1a1e2824679907d1b0a3bc462b8b291e21481e7978d3a96ab2e645aa4da798e2138c50b8da7240e1fec788908d1cb244cc45388f90af23604740880523c1400e687900315aa446a801d2570b9a361c6829003142e36245a48c7b23c22f2c55e85fb24ae17346c38d052006285c6c48d49232a48925e5d2011c65417e72e905f179531ee55e92570b9a361c68290031baa3dac7398aa514e6388c83e51959d9246dc68784eb0c8600ac66f870d19d2354422f83171b0a376c8da908d1a761aec67951a789c62d2448f920d1ac221143859147234e285c855853516362fec3ca9133232a43a463f831f19b640bc63d9104a34f2d0c0ab91a6a28f1a1c4629146a3a7098c8e94c63a156318c5368ffd202e2d0c7ec81571d713c167828d0722462de46b091e10bf649449009224a42729d45ff92571b12484c5a4904f157a48048f08d811baa3dac7118c1f154a263c7a38f4515c64554832900d1829480653a92011796307c2ec916aa44b47ec5369017179536d66298ba123aa401c5a18c6f16362fec5398f1c9d4b17ec46292510e1a33a47528f151d5f17ec9288ce908be23143868ea5073e13ac219830b23de3abc1ee84c319b6479c6da4d899b1241fc7848e2d1ac2489437c504f9a2a413a6c0cd151b0239ca80bcd15202e400258dcd151636378468c85cd1b0e34145a391eb219633e48f09095240a34ba53ed0011b0a29f41038b589cb337b472c4b79a00234545bc4b499a2a2d248004a6394c643c2832ca6320c92d0e5a18e349c67345471952579a2a346284dcd152135421e68a9086a11b2d0c84650ab9a2a42aa66dccdb200143265a190c898ab315492b4d899b12321c56c8d89190e067466b8d610016374a6edc4eb027a376a56ccf051ac2335a6c4cd891a2a2b647194f09801638b256ccad91e1232cc7164d89a0e235245698d89216a2ecc8db50b595ae2b4c6c491b7216a34ec7388dbb217d39c668a8d891ce22b4c8db8c6d1a3217348498ad7216a2e84219819d0bf640b400586f90726332c6b09145204a3c4459191a5230e12e47d65093a126361c6824e71958228245598e7115762bc468a8d190b9a377c0ce8ad3236e345481586f919964a1c83e8d851a1e33448554ddf9e0a341c6ef91e106ca42aa56ccd150bf6285c68c85cd033a36ec816800b1ac2361c9288d052156400c72e8ad9179542fe85f8f04a16b2c6458b8d0f18a6332c51590b5205a442c730819d1ec1)) (q (ReplayFast.packedGroup 5 0x44148218cda972f312c6598b4911962af492b85cd1e22337c8f382dd1d66336c895850d06da1a8c8ab8b96a47741bc8f08cb3241a38cc3868ce9142e48ec6598a1714da117c65c8f5b1c662cf46de88f516862fec78e8c6f15ae3c545d0802b11da376c5b9523ba1563ff491d8b42961732cc5a488cb157a30dc92b85cd161630648218cda96172d2458591e9151535466a88c211832343c7348cda9aa32d246598b0b1b5e3ab46874cdf96923c4469d87d9196136e66dc856f19be1c341cf8ce91e2a0c5c6a88f1f1f59448e50b92570b9a448c6c38d04a2472a3c5a492570b9a448c8fd8f6b212249e48f051fb96922a3c8fd8aa896932d246b390ab24ae17346c38d0515ae2b4c7b38f71214639727b8ccb3142e3dc47198cd723e2427437c8cb318962cf4816910b0a1a4aa266bccb318962e8459e8c3f19ae1c346b08f63001614348164f679ece1be47164ad395a6446a72eca8f142e397453a92570b9a448c5a8920d14c6424455f828119a547c66598d0f190226345a18493072a47c2569ccb315a60f647b88bb31a762b0484d909914122acc78887c32146335c84e86f91c59428e6b090a295a732cc7b88ad31d9246dc5d98d3b20062b0484d909914122cf45d08ab31e22428c3e18d6122ba2e2c66b4ab38a0e45145594d679692359c6b0800b1bb92a3e5478cb29897312c6594db98ade24dc7218db899672b4c77b8cb29b5f009c0d88dae9def3bdc5e78cbb0236125c0138b991b5e373c69d8f11236e48a46aa4cbb99761f942fd8a1717fe2af46128b3b14ea098458c8b171dee2f3c64792570b9a389488292551be631ac09b8cdb21562d8c84c8f35197e2b5c57b870d073e36bc7b08db31a063e9469d83dd1f5631a46d18fa710b6411259dc2611c6617ec3f28b3b1be532ee65d90ab1dee308492b85cd142e2cdc6438535209e3bdc65d90ab166e417c08d8af2a0bf2f3c24b80271b5e373c69d8f11236e48a46aa504fa20a361c8278cdb1a0a417c64881a7181a2d0c61c9043108a35849044b37942e32ec77b8bcf1c662cdc50b90ab1dee31b492b85cd0236475c88291e11a0e361c66d904f21d234148ac4b37966e009c6d78d3b1be2483482790ab18da3bdc91291e1199a3dac4c78e989be32e743868ce9062e37c47978ef317223d9a59bca1718da495c2e691051b0e336c8278d05166d32ee77b8bcf24aa2e6608d80271b5e373c69d8b99236d49562fd84eb16322c5c55e8ef7191e495c2e68e25220a31ac66d92550e1a0e7c65d8f611b663e9421983dd18d247bc7d38f0d175e1fec8224cb395a632ca6d7cfe91b5d32ce5a48cb3209e2c6458b92510e1a) (q (ReplayFast.packedGroup 4 0x1c346b08ce9108a3ff48f0906f1616480c8728b2b20862d0c4f68c7f063e336c91f8bfb1cb2489c60c9105182e365c640917916d241f469d8bd7248534ee5a48c19062e34ec6088d850f1635a26c2cd8518ae3c52585cb4911963584385884519d21c3450b90ab0a6a29d492b85cd1b0e34146068abd16163c445a488cb157a32c416e856b06e644ac6e78f0118fa31548db8c3316853c467888ff11a1e3584385870d1e0231548644d0f9a1e409c712507d9692046c83e4ffd969248346b08845142e14d453a8d05181a3ff45a18e7724062cac68a8b0ea2c32a3c6599123030638cc92b85cd1b0e34149068d61108a1c2c8b08cb3169248346b088450306495c2e68a891692495c2e691e709da336c8c186a31f2e4232544ca8919b64414756908b102636bc7885161a3c241bc8b08b49157a35447888b491196060c55e92570b9a479c16e8cdb22561a8c8a34d5199662d240c18c3724ae17346a84daf9b5e343a544ccb3241a35844228c37151139de5a4884f09da39da719ca8f1c66448c92b85cd1b0e341491d8c4b19662d249068ce9062e35844228c3f0e1a0e7c2fd9217123e30dc92b85cd172e32cc5a4920d1ac221142fd9217123e2af461b92570b9a36e46a88cde972f2e5c5858b9d1d661b548ab8b491b5e3bb47808d0ea2af) (ReplayFast.packedGroup 1 0xa8f196609842fd87e5167237ca547ca8f189632cc5a48e33142e45848558535157a29d46a49123186e495c2e68d871a0a303461f85fb241a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000050182010000008000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000050182010000008000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have b92 : plus l z d 92 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 92 = true ↔ _s 27 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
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
  exact peel_all [8,34,47,58,66,103,106,114,135,160,169,175,176,184,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b67,b80,b84,b87,b88,b92,b93,b104,b117,b121,b128]) rfl
