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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 47832447000599)) (leaf 250)) (.fork (leaf 117111747322053) (leaf 30239992635415))) (.fork (.fork (leaf 55450203) (leaf 18144022454295)) (.fork (leaf 4309317) (leaf 4325753)))) (.fork (.fork (.fork (leaf 96211495673895) (leaf 1064700371882249584611865968782)) (.fork (leaf 655) (leaf 441898509007))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4342033)) (.fork (leaf 1143928535060736335292688089166) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 470758843163)) (.fork (leaf 136904298930329) (leaf 4342045))) (.fork (.fork (leaf 58384741) (leaf 136904835899593)) (.fork (leaf 99509627953173) (leaf 1109271653573455062323789299776)))) (.fork (.fork (.fork (leaf 673) (leaf 742796666782183246296282071052)) (.fork (leaf 70926889525345) (leaf 4440477))) (.fork (.fork (leaf 70927023349823) (leaf 476665144109)) (.fork (leaf 53330676293649) (leaf 89619258433539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 85218258313243)) (.fork (leaf 45636067449) (leaf 62127843434569))) (.fork (.fork (leaf 476933612333) (leaf 80823165411331)) (.fork (leaf 5014110) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 54860307) (leaf 55827081)) (.fork (leaf 130) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 84122371432583)) (.fork (leaf 45631544647683) (leaf 4374849))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4309293)) (.fork (leaf 68727597867061) (leaf 4374811))) (.fork (.fork (leaf 57056031) (leaf 451160662759)) (.fork (leaf 57731273482279) (leaf 5021876)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 698225385127853240133640929290)) (.fork (leaf 4342093) (leaf 66528037642341))) (.fork (.fork (leaf 4530727) (leaf 1134023806189564056888371396682)) (.fork (leaf 85214231765019) (leaf 85218258296859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 17 8 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4358453)) (.fork (leaf 4374789) (leaf 48933972287513))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 66528037642343)) (.fork (leaf 35736342732817) (leaf 92919001325703)))) (.fork (.fork (.fork (leaf 472101184289) (leaf 4506063)) (.fork (leaf 56908557) (leaf 466060649233))) (.fork (.fork (leaf 130307497500845) (leaf 886434585716887172541300916262)) (.fork (leaf 35737953542169) (leaf 57629541))))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 463241732871)) (.fork (leaf 58384693) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 55531042021381) (leaf 39192829977)) (.fork (leaf 54876693) (leaf 72018481422339)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 139103053717709)) (.fork (leaf 1059748007188411278803332268172) (leaf 45099130993))) (.fork (.fork (leaf 457201197817) (leaf 29140078338053)) (.fork (leaf 2431034422976244434814670925645829369170640906) (leaf 4260113))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4473301)) (.fork (leaf 693292364427837485998026178580) (leaf 455858856691))) (.fork (.fork (leaf 52228882915343) (leaf 54483429)) (.fork (leaf 54494462076) (leaf 649)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 52228882915351)) (.fork (leaf 101716973494325) (leaf 4588003))) (.fork (.fork (leaf 53330676293661) (leaf 1010224359954776731096469012504)) (.fork (leaf 4358525) (leaf 633))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 24740957888517)) (.fork (leaf 931005867408065628105368862776) (leaf 48934106603545))) (.fork (.fork (leaf 35738356211743) (leaf 4571551)) (.fork (leaf 4309253) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 54696447) (leaf 4211015)) (.fork (leaf 4309265) (leaf 4489713))) (.fork (.fork (leaf 137997233119323) (leaf 70926889607277)) (.fork (leaf 861672762837928402911926845468) (leaf 473711993635))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 140204577906811)) (leaf 61029942616163)) (.fork (leaf 139103322218653) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 53330676293657) (leaf 4358465)) (.fork (leaf 615) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 4243821)) (.fork (leaf 473577759523) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 123709622493337) (leaf 95119232573485)) (.fork (leaf 4440573) (leaf 140202699514015))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1129071441495734758279361364040)) (.fork (leaf 464449839883) (leaf 127008962797667))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 35738221977645)) (.fork (leaf 132507192058031) (leaf 55040553)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 452771472107)) (.fork (leaf 871577492225609516479488393248) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 58203051) (leaf 132506789404873)) (.fork (leaf 4342043) (leaf 4309321))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 871577492225609516479488393296)) (.fork (leaf 58022805) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 128108608430249) (leaf 4227345)) (.fork (leaf 53331750395977) (leaf 4342041)))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 827006209390692394298373619726)) (.fork (leaf 4243835) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 453979579121) (leaf 822053845287203942044074016780)) (.fork (leaf 4391289) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4211047)) (.fork (leaf 18143888236565) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 57729796874309) (leaf 58384765)) (.fork (leaf 35736342749201) (leaf 53332287234073)))) (.fork (.fork (.fork (leaf 4243787) (leaf 62128917192783)) (.fork (leaf 51129237069845) (leaf 66524279136309))) (.fork (.fork (leaf 464852542219) (leaf 4211027)) (.fork (leaf 653) (leaf 871577492225609516479219892256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4227333)) (.fork (leaf 4407767) (leaf 679))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 66528306044981)) (.fork (leaf 68726792233005) (leaf 128107668906181)))) (.fork (.fork (.fork (leaf 56728311) (leaf 70927023808625)) (.fork (leaf 64327403610181) (leaf 451026428647))) (.fork (.fork (leaf 4489697) (leaf 24740957921293)) (.fork (leaf 4530727) (leaf 4506057))))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 54680061)) (.fork (leaf 128108608643271) (leaf 42280214599))) (.fork (.fork (leaf 4342109) (leaf 4243813)) (.fork (leaf 4227413) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4227441)) (.fork (leaf 635) (leaf 57990033))) (.fork (.fork (leaf 136905641205941) (leaf 472235418401)) (.fork (leaf 58383297) (leaf 931005867666333557036501762104))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 53582199)) (.fork (leaf 69827109511271) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 55530505183301) (leaf 478410187567)) (.fork (leaf 4506061) (leaf 34636696870927)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 990414902064898750246649135120)) (.fork (leaf 4342047) (leaf 139103322218709))) (.fork (.fork (leaf 4210971) (leaf 4456911)) (.fork (leaf 454248047345) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 35736342700049)) (.fork (leaf 70927023611969) (leaf 55974555))) (.fork (.fork (leaf 118208171532423) (leaf 62129856700463)) (.fork (leaf 56171187) (leaf 53331750412305)))) (.fork (.fork (.fork (leaf 4325757) (leaf 4424141)) (.fork (leaf 72019286728707) (leaf 4243741))) (.fork (.fork (leaf 140204578660475) (leaf 128108474425541)) (.fork (leaf 30238650343447) (leaf 138003542139035))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4456849)) (leaf 95115071070253)) (.fork (leaf 99516339658901) (leaf 4407687))) (.fork (.fork (leaf 42145980485) (leaf 56711925)) (.fork (leaf 24740152582149) (leaf 4292989)))) (.fork (.fork (.fork (leaf 55794309) (leaf 119311441764553)) (.fork (leaf 53959077) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 4424177) (leaf 4260217)) (.fork (leaf 58006419) (leaf 643))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4358451)) (.fork (leaf 4374813) (leaf 29139004497941))) (.fork (.fork (leaf 4571561) (leaf 106115288703145)) (.fork (leaf 52229017165851) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 54139323) (leaf 18144022437911)) (.fork (leaf 458812007165) (leaf 4243717))) (.fork (.fork (leaf 4489679) (leaf 4260121)) (.fork (leaf 851768033450251791294591041608) (leaf 1129071441495734758279226654792))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 56138415)) (.fork (leaf 443643552467) (leaf 4465183))) (.fork (.fork (leaf 70927023808577) (leaf 4571545)) (.fork (leaf 54303183) (leaf 96211495673871)))) (.fork (.fork (.fork (leaf 154) (leaf 85221614641283)) (.fork (leaf 841863304062539150880236142612) (leaf 119311441764563))) (.fork (.fork (leaf 51407077454) (leaf 53328528777233)) (.fork (leaf 4260161) (leaf 54843921))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4325655)) (.fork (leaf 4407711) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4522489)) (.fork (leaf 139103322218701) (leaf 35736342732825)))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 460288582399)) (.fork (leaf 4243763) (leaf 807196750615330164414538596358))) (.fork (.fork (leaf 140203907735727) (leaf 47782756376)) (.fork (leaf 55958169) (leaf 458677773053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(incC true 18 37 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 18144022437905)) (.fork (leaf 66526426865689) (leaf 62129722662957))) (.fork (.fork (leaf 4309357) (leaf 42414448713)) (.fork (leaf 822053845287203943693542785036) (leaf 822053844696854088489839919116)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 96218610196615)) (.fork (leaf 55073325) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 56548065) (leaf 4440549)) (.fork (leaf 439079592649) (leaf 4465183))))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 792339655980340863884071403552)) (.fork (leaf 70927023825015) (leaf 4358503))) (.fork (.fork (leaf 4538769) (leaf 4587979)) (.fork (leaf 58384717) (leaf 68727732084829)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 53002939)) (.fork (leaf 52883652708) (leaf 443375084243))) (.fork (.fork (leaf 55528894341157) (leaf 827006209981051255601953849358)) (.fork (leaf 931005867666333555936184696888) (leaf 1188490447982663666200514658400))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 31339772813337)) (.fork (leaf 53823291506) (leaf 66524816023605))) (.fork (.fork (leaf 59930162520133) (leaf 62128917192721)) (.fork (leaf 645) (leaf 577)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 57731139264581)) (.fork (leaf 4276533) (leaf 40266702889))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 5014111)) (.fork (leaf 51944013910) (leaf 66528305913909))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 110510650499207)) (.fork (leaf 100617059360903) (leaf 85214097530899))) (.fork (.fork (leaf 96210421899303) (leaf 4276531)) (.fork (leaf 70926620958785) (leaf 69823216607263)))) (.fork (.fork (.fork (leaf 4489723) (leaf 43085619283)) (.fork (leaf 4424161) (leaf 4374835))) (.fork (.fork (leaf 58384725) (leaf 65428391780451)) (.fork (leaf 4596271) (leaf 4243805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4473257)) (leaf 4571537)) (.fork (leaf 911196409186092210184164016208) (leaf 4342021))) (.fork (.fork (leaf 57285435) (leaf 1158778375661147563935220793428)) (.fork (leaf 139103053652125) (leaf 625)))) (.fork (.fork (.fork (leaf 4489677) (leaf 5218911)) (.fork (leaf 583) (leaf 51132727140421))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4227453)) (.fork (leaf 53332690018385) (leaf 4440525))))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 44535523156043)) (.fork (leaf 4325697) (leaf 137997233135739))) (.fork (.fork (leaf 4391269) (leaf 442032743119)) (.fork (leaf 464718308107) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 4538837) (leaf 5021748)) (.fork (leaf 35738356211759) (leaf 57730333745221))) (.fork (.fork (leaf 4276505) (leaf 43354087511)) (.fork (leaf 4473241) (leaf 87421711769627))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 473980461859)) (.fork (leaf 4489725) (leaf 118210990497927))) (.fork (.fork (leaf 53926305) (leaf 70922862583841)) (.fork (leaf 58186665) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 601) (leaf 68725718491165)) (.fork (leaf 55530505150469) (leaf 65427989127267))) (.fork (.fork (leaf 623) (leaf 120406925860891)) (.fork (leaf 58384685) (leaf 1158785629363652716749034913876))))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4506085)) (.fork (leaf 4260169) (leaf 53331750363153))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1138976170883411369896294056012)) (.fork (leaf 4522397) (leaf 86322064891931)))) (.fork (.fork (.fork (leaf 4227393) (leaf 4235779)) (.fork (leaf 132507057627309) (leaf 438945358537))) (.fork (.fork (leaf 48051224604) (leaf 226)) (.fork (leaf 53942691) (leaf 33538661785629))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4210991)) (.fork (leaf 56187573) (leaf 54155709))) (.fork (.fork (leaf 4587983) (leaf 1228113899115955196763739390064)) (.fork (leaf 139100905971885) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 4399639) (leaf 44535120453701)) (.fork (leaf 4424105) (leaf 58384753))) (.fork (.fork (leaf 4276601) (leaf 41743278143)) (.fork (leaf 4325661) (leaf 29139004465157))))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 58384669)) (.fork (leaf 631) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 112706183635021) (leaf 1193447346517305449837751713954)) (.fork (leaf 70926889607285) (leaf 4243781)))) (.fork (.fork (.fork (leaf 4506097) (leaf 66526963769417)) (.fork (leaf 123710025162959) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 68725718556701) (leaf 38521659407)) (.fork (leaf 96214716899343) (leaf 7129))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 1138976170883411369896696709196)) (.fork (leaf 57613155) (leaf 68725987057749))) (.fork (.fork (leaf 450892194535) (leaf 66526963769431)) (.fork (leaf 57645927) (leaf 4522395)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 172)) (.fork (leaf 48934106505241) (leaf 35736342749209))) (.fork (.fork (leaf 461496689413) (leaf 1242968575345848894931856703606)) (.fork (leaf 4210999) (leaf 4276569))))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 122606218076311)) (.fork (leaf 458543538941) (leaf 43891023967))) (.fork (.fork (leaf 140202833862871) (leaf 139104127590573)) (.fork (leaf 87420906365063) (leaf 4268551)))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 99513654485043)) (.fork (leaf 940910596906454227163330347068) (leaf 14844950634499))) (.fork (.fork (leaf 4522451) (leaf 452637237995)) (.fork (leaf 55056939) (leaf 62129722695761))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4407779)) (leaf 841863303177095435342177665044)) (.fork (leaf 50601672770) (leaf 123709890863261))) (.fork (.fork (leaf 42334217805837) (leaf 4473289)) (.fork (leaf 55401045) (leaf 4358445)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 35737416605713)) (.fork (leaf 112711552868493) (leaf 39058595863))) (.fork (.fork (leaf 52232238784587) (leaf 4456929)) (.fork (leaf 53331750412361) (leaf 118211393151111))))) (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 67626341195803)) (.fork (leaf 4432411) (leaf 56695539))) (.fork (.fork (leaf 122) (leaf 55990941)) (.fork (leaf 4497955) (leaf 64328745918563)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4538835)) (.fork (leaf 48933703852101) (leaf 57072417))) (.fork (.fork (leaf 113811198697607) (leaf 96210421866511)) (.fork (leaf 822024830477183337389646970892) (leaf 51129505521691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 132506789159081)) (.fork (leaf 69823216672815) (leaf 475188568873))) (.fork (.fork (leaf 96214717030447) (leaf 62129856897103)) (.fork (leaf 96217938911367) (leaf 58219437)))) (.fork (.fork (.fork (leaf 58384713) (leaf 43488321625)) (.fork (leaf 4555177) (leaf 139105067032699))) (.fork (.fork (leaf 4243837) (leaf 53188935)) (.fork (leaf 46843117578) (leaf 125909316690019))))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4268551)) (.fork (leaf 1228113899115946189564484649072) (leaf 4522393))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 139105066262651)) (.fork (leaf 40669405231) (leaf 121510330736797)))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 62129722466349)) (.fork (leaf 1228113899115955198964373258352) (leaf 53286355050))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4407707)) (.fork (leaf 136905372803301) (leaf 136904835899561))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 123709890928845)) (.fork (leaf 131403384741935) (leaf 70926084087873))) (.fork (.fork (leaf 62125695672337) (leaf 128108608643239)) (.fork (leaf 4309361) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 62128917192781)) (.fork (leaf 46734143692805) (leaf 47830836387863))) (.fork (.fork (leaf 120407060602907) (leaf 51272843340)) (.fork (leaf 140202833862815) (leaf 53332555702301))))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 125909315919971)) (.fork (leaf 1158785629363652716749034520660) (leaf 4391293))) (.fork (.fork (leaf 4506083) (leaf 134702322065461)) (.fork (leaf 48934106603603) (leaf 4342101)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4473223)) (.fork (leaf 66527500755017) (leaf 35738356146207))) (.fork (.fork (leaf 647) (leaf 4538829)) (.fork (leaf 1188499817268446144018875940960) (leaf 1105924))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 455590388467)) (.fork (leaf 127007083520135) (leaf 43433863553039))) (.fork (.fork (leaf 4440523) (leaf 931005867666333557036501631032)) (.fork (leaf 457066963705) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 132507191861423)) (.fork (leaf 4325725) (leaf 85222151577731))) (.fork (.fork (leaf 4358513) (leaf 56335047)) (.fork (leaf 4309351) (leaf 437468783299))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 41877512257)) (.fork (leaf 62127843385361) (leaf 70927023743041))) (.fork (.fork (leaf 44535523156041) (leaf 470624609051)) (.fork (leaf 66526426865737) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4358521) (leaf 55777923)) (.fork (leaf 792339658304644129070137081888) (leaf 67626072694811))) (.fork (.fork (leaf 4243795) (leaf 124808731320451)) (.fork (leaf 99513654485013) (leaf 103916265447477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 841863304062557166928214392852)) (leaf 4555235)) (.fork (leaf 53330676293663) (leaf 467671458581))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 58384695)) (.fork (leaf 767577834835439090877182820374) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 56351433)) (.fork (leaf 861672762837928402911926845516) (leaf 4506059))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243757)) (.fork (leaf 693292364427837485998026178568) (leaf 53762445))))) (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 69826438291503)) (.fork (leaf 29138736029701) (leaf 54712833))) (.fork (.fork (leaf 4292987) (leaf 112711552966797)) (.fork (leaf 1015176725534081272640691126410) (leaf 4325715)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 69825498701855)) (.fork (leaf 665) (leaf 70926621089889))) (.fork (.fork (leaf 4391295) (leaf 55810695)) (.fork (leaf 4358509) (leaf 132507057823917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 671)) (.fork (leaf 4235779) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 43756789853) (leaf 133)) (.fork (leaf 99517413531813) (leaf 48933166964805)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 472369652513)) (.fork (leaf 4555201) (leaf 124807791796355))) (.fork (.fork (leaf 42334217707533) (leaf 57252663)) (.fork (leaf 4260177) (leaf 58384705))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 56630151028807)) (.fork (leaf 69826572574823) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 136901614280873) (leaf 70925010083873)) (.fork (leaf 911196408632676376074215096368) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 475322802985)) (.fork (leaf 69826572574767) (leaf 140202833862863))) (.fork (.fork (leaf 99515801968661) (leaf 58384719)) (.fork (leaf 111610833232003) (leaf 657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 53332287332425)) (.fork (leaf 68727060930605) (leaf 96216999387271))) (.fork (.fork (leaf 54352341) (leaf 4243789)) (.fork (leaf 812149115899509316028228730888) (leaf 4292973)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 4325657)) (.fork (leaf 4497955) (leaf 51133264076869))) (.fork (.fork (leaf 54663675) (leaf 69825364353055)) (.fork (leaf 136904298930377) (leaf 464584073995))))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4301323)) (.fork (leaf 95117218521101) (leaf 53332555735117))) (.fork (.fork (leaf 138003407790235) (leaf 55530236715013)) (.fork (leaf 4440531) (leaf 65427854876743)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 467805692693)) (.fork (leaf 35737953558581) (leaf 4489645))) (.fork (.fork (leaf 57662313) (leaf 51132995575837)) (.fork (leaf 105015105904687) (leaf 127005338427527))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4260129)) (.fork (leaf 4588017) (leaf 4555249))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 131403384971311)) (.fork (leaf 66528440279095) (leaf 4407755)))) (.fork (.fork (.fork (leaf 4276485) (leaf 55024167)) (.fork (leaf 37934560485379) (leaf 109411541508227))) (.fork (.fork (leaf 4227437) (leaf 62127843418185)) (.fork (leaf 629) (leaf 4489631))))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4391281)) (.fork (leaf 132506789388457) (leaf 101717107974297))) (.fork (.fork (leaf 42682916941) (leaf 817101480593356630685620125706)) (.fork (leaf 45501833335) (leaf 58039191)))) (.fork (.fork (.fork (leaf 51809779796) (leaf 68725987057741)) (.fork (leaf 4227373) (leaf 4211019))) (.fork (.fork (leaf 95115071037453) (leaf 116008879808643)) (.fork (leaf 42336097181701) (leaf 109410601984131))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 95115071037483)) (leaf 4596271)) (.fork (leaf 53332689936415) (leaf 53328528793617))) (.fork (.fork (leaf 110511187370119) (leaf 47245819920)) (.fork (leaf 69825364418591) (leaf 4555237)))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 4243739)) (.fork (leaf 4211023) (leaf 78624276406403))) (.fork (.fork (leaf 67626206978075) (leaf 58384657)) (.fork (leaf 4555181) (leaf 66524279119897))))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4227357)) (.fork (leaf 4456905) (leaf 4292929))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 44025258081)) (.fork (leaf 4587977) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 125907840344261)) (.fork (leaf 101716973658265) (leaf 66526963769429))) (.fork (.fork (leaf 44535388905489) (leaf 54628696190)) (.fork (leaf 123709622509769) (leaf 62129856897071))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 136901614280857)) (.fork (leaf 44535523123217) (leaf 96210421899279))) (.fork (.fork (leaf 4374809) (leaf 56498907)) (.fork (leaf 4407759) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 4407763) (leaf 440690401997)) (.fork (leaf 140204713140347) (leaf 4358523))) (.fork (.fork (leaf 4473317) (leaf 4334095)) (.fork (leaf 4588001) (leaf 137997098901595))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 1119161876109595754168954421316)) (.fork (leaf 76425118900227) (leaf 140200686117023))) (.fork (.fork (leaf 70926889525313) (leaf 4456873)) (.fork (leaf 965653078595662189055595044870) (leaf 4260209)))) (.fork (.fork (.fork (leaf 4292893) (leaf 681)) (.fork (leaf 123709622493385) (leaf 55630449))) (.fork (.fork (leaf 4440475) (leaf 54893079)) (.fork (leaf 101717107974313) (leaf 106115288703129))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 911196409186092209084383756336)) (.fork (leaf 35737416622125) (leaf 460154348287))) (.fork (.fork (leaf 56367819) (leaf 110512261177481)) (.fork (leaf 66526426767385) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 476799378221)) (.fork (leaf 935920755438411884356153589818) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 55417431)) (.fork (leaf 1138976170883411369896697167948) (leaf 18144022454287))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4522465)) (.fork (leaf 52212482138) (leaf 135805324288227))) (.fork (.fork (leaf 134702591025205) (leaf 466194883345)) (.fork (leaf 98) (leaf 48934106112023)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 18143888220177)) (.fork (leaf 455456154355) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 4587981) (leaf 139104933028021)) (.fork (leaf 62128917192777) (leaf 54499815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 123710025162911)) (.fork (leaf 122609976598687) (leaf 140202699579599))) (.fork (.fork (leaf 48453926946) (leaf 4522487)) (.fork (leaf 53778831) (leaf 4563499)))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 48185458718)) (.fork (leaf 138003407855771) (leaf 4374837))) (.fork (.fork (leaf 123709622509781) (leaf 54319569)) (.fork (leaf 87421443301511) (leaf 4292941))))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 435857973953)) (.fork (leaf 58399683) (leaf 132506789388489))) (.fork (.fork (leaf 4440533) (leaf 1129071441200555326253214793800)) (.fork (leaf 128106595147973) (leaf 443777786579)))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 53746059)) (.fork (leaf 54532587) (leaf 119311307448473))) (.fork (.fork (leaf 44) (leaf 50467438656)) (.fork (leaf 56892171) (leaf 585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 58384767)) (leaf 452368769771)) (.fork (leaf 57105189) (leaf 131404458745903))) (.fork (.fork (leaf 4407727) (leaf 4440517)) (.fork (leaf 4571527) (leaf 767577834835439091427274276902)))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 54335955)) (.fork (leaf 101716972740661) (leaf 140203773255855))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4260119)) (.fork (leaf 639) (leaf 69827109511223))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 139104127393965)) (.fork (leaf 4309329) (leaf 4555259))) (.fork (.fork (leaf 49796268086) (leaf 4227421)) (.fork (leaf 46732801122309) (leaf 58384737)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 65424633258007)) (.fork (leaf 473846227747) (leaf 56154801))) (.fork (.fork (leaf 132506789404841) (leaf 440556167885)) (.fork (leaf 461765157637) (leaf 56515293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 74225826193411)) (.fork (leaf 96214716899371) (leaf 53689057392))) (.fork (.fork (leaf 139104664330421) (leaf 1188499817268455153417690808416)) (.fork (leaf 127008023044231) (leaf 44535522664463)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 38655893521)) (.fork (leaf 4506001) (leaf 50064736314))) (.fork (.fork (leaf 92918464454791) (leaf 901291679798411096616602468428)) (.fork (leaf 1158785629363639204299945443412) (leaf 62129454243913))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 55433817)) (.fork (leaf 1188499817268455153417153937504) (leaf 478275953455))) (.fork (.fork (leaf 44964896879) (leaf 4391245)) (.fork (leaf 57088803) (leaf 812149115899509319876720754696)))) (.fork (.fork (.fork (leaf 4563499) (leaf 693292364427729395758477246472)) (.fork (leaf 56531679) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4243797)) (.fork (leaf 134705544077493) (leaf 53975463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 70926889394241)) (.fork (leaf 4325729) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 62127843418129) (leaf 757673105447744466510940487698)) (.fork (leaf 124801482793059) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 136904835915977)) (.fork (leaf 58384761) (leaf 26))) (.fork (.fork (leaf 58384665) (leaf 767577834835439091427274178582)) (.fork (leaf 120407194820635) (leaf 47380054034))))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4407803)) (.fork (leaf 437334549187) (leaf 70926620958809))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4424081)) (.fork (leaf 124808194449539) (leaf 117110136348821)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 26941189365777)) (.fork (leaf 68727329169461) (leaf 4522453))) (.fork (.fork (leaf 575) (leaf 99513654517813)) (.fork (leaf 70927023743073) (leaf 70926889590881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4456945)) (.fork (leaf 53332555767837) (leaf 123709622395033))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 70926889590897)) (.fork (leaf 68725718556749) (leaf 56875785)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4325717)) (.fork (leaf 4432411) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 125906229502117)) (.fork (leaf 110512261111943) (leaf 99517815234611))))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 57269049)) (.fork (leaf 136901614297269) (leaf 95118293082253))) (.fork (.fork (leaf 53565813) (leaf 463107498759)) (.fork (leaf 443509318355) (leaf 4555261)))) (.fork (.fork (.fork (leaf 4588005) (leaf 136903761928345)) (.fork (leaf 4210967) (leaf 127008827564131))) (.fork (.fork (leaf 70926889607261) (leaf 134702322327605)) (.fork (leaf 58384743) (leaf 56924943))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(endC h 50 true (by decide)),(monoC true 23 9 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28a607d80590e3a0ccc3678678944f0fd40a24a258c4a091a511c39901b9288601888d90275287e462813a943b260c09f4a1b8d5e053c2fe86989433227417e4a178d7e215c1064849823221240df4a158f160fb41bf8a138b6e1abc3eb80ab08b21d240504a11915a0e8a507c4390b9e07b2506c0ab0d5d281e30d81af092a23144c2827b140e04fa4f9c9f31019281e1518a070275282e50286f09413276c25987b8940f1cdc0aa4a0585362032501c6250f1928060af86c10f2a160c1e949ff857e0c9a4fec737055527ee3c68625100927e61fa840c93ef091c4fac62502ed27ce14d800c93e31e2c21c4929924e0fb41bf88b1026d27be4f786d5025a24a24f7c8b1026d24c623f893093db0cc411a891113d708a416749e993c6171a4f3c1c904520b3c19e84410dc527961c284970661278e3ee8538922324440904913922601f24f0c6811251249e0458926924b1bb449249df89ce08824eec61906f5276e06086d093b310ac0b749d78596007a4eac7eb0a8d274e140867c93a30fa409549cf8e62128a4e6c1d30b99272e19a808893931e1427a49c7871e035a4e2c2d90055270e3d885149383097432c49bf877604124dec70d08e526ee0d6859c93730c2402f49b7815a1ad24dac7f70aa126ce146868293631cd425749af83be17724d6c3ef123526ae097891a93531ccc48d49a783b2246a4d2c5d71235268e29584669343246c18e84bc933f246c03b84bc91bb237448d499d884e246a4cdc16b12352666163891a932f1f9c48d49958a8a246a4c9c27f1235264633d891a931f0f9c48d498d923617fc48e498b9236055c48e498992360ac448e498792361fcc48e4985923616fc25e498392360cac25e49818ebe246a4bfc205123525f616f891c92f71ed448e49798a3224724bbc261123925d648e802103ed21ae435891c92e724742a481f692e31e1c48e496f8c6a24724b6c391123925ae374891c92d310d448e496785b624724b2c91b0aa624724b1c91b051e24724b0c6851239257e48e83f31235257648e85df1235256e48d83411239256648e80951235255e48e84fd1235255648e87bf1235254e48e81d503ed254648e85d103ed253e48e81eb123525361a7891c9297026c48e49498f3a24724a3c24b12392516322891c928714ac0b1494189e60f9421285b3037a1b3c07d86790dee0ccc02c493f8c62080a49ec00d12770a6c1e64915922a10b411a49378c2624744358867123d24e6371850507ee24d4220833d12722454477892d04ae0d3411a8291085a076c06f810d126d24e611482cf046924de26d892e926b23bc23f8930926711fc47889318c1624be43a82d4925b24443ee8899112e07240908539122d24ae39a84af03dd24a627b892782fe2496492892710261f4a493c8ad115e0e8c3cf84d504be168a492c8150fa5248e11482cf0679248625b883103d9247e0d8804492371d8448d491d899a246e2da832092330cc444a85c6922f0cc448485c6922b1dec489c72312231f7413b490f83421002486c40103f2050a485c4010d46050a484c401054e050a483c44f097924160c884bc920715f425e490185da12f247fc03d097923f63e584bc91f7144c2f648f984b217b247bc6570bd923d62fc85ec91e715742f648f18bda027c1ab48ef8bda1e8c1ab48ed8bda19241ab48eb8802056c05248e988020adc05248e78802004405248e588021fe405248e38bda17cc15048e18bda0d7c15048df8bda1aac15048dd8ee212f246dc2d10979236625e802703ed235e25e858903ed235623e80a491a70d2c05248d1814a0e7c34f48cf814a064c34f48cd814a1f3434f48cb814a17ec15048c9814a1acc15048c78a9612f2462c2830979230e33f84bc91830a841f580a4917f0a8425280a4917b02c415048bb8d760a8245cc7fb054122de34382a0916b0a84072800091670a8401c800091630a843e08000915f0a842908000915b0a841338000915709540a148a980aa050a453c755028522960ff8142914717c40a148a186ba050a44fc1431012100244ec1430ac6100244dc297028522660a181f10801225e0a187a7080122560a1864d0801224e18c81f6912301c40fb488f89c607da446c21b03ed222e30a81f691131d6c1ab48878bea0d5a442c36106ad220e3568356910310241ab487f826a0d5a43ec74306ad21ee25a835690f30d5c37f85ec90ef0d5c22985ec90eb0d5c18f85ec90e7050c070869e90e3050c379869e90df050c221869e90db050c0c3869e90d71fb40fb4869822607da433c71703ed219624181f690c71dac0fb486189be07da42fc21703ed21760fb80530979216e26081f690b307dc0fd84bc90af07dc20284bc90ab07dc40384bc90a704c434f48518e721a7a427c4b10d3d21361a2869e9097025c34f48498f2e1a7a423c5010d3d2116174869e90871f0c34f484184d21a7a41fc69f0b5a029241ec69f00de029241dc69f0eda029241cc4e10d3d20de34f8421014920d634f87e1014920ce34f8675014920c634f83e1014920be34f83a1000120b634f80eb000120ae34f86fd000120a60fb825b0979209e08181f6904b1c2c0fb482388e207da410c1ab03ed207e2cc81f6903b0c140fb481b8576000240cc0170001205e000842f0541205600082f90541204e000804f0541204600087510541) (ReplayFast.packedGroup 6 0x27543f44b4d936a033a5a5c9b504612d264ea816c968f27542144b4593aa0b225a1c9cb028d2d064ef8270967f277c2994b3d938601ca59dc9c306352ce64e1876e966f276c05a4b3593b6105a599c9b1037d2cc64ed8608965f21dc34a4b2d93621c7a595c83d0d112ca64d88118964f227c3144b25938e12a2591c9c70ba92c864c2805c963f270c2bb4b1d93b600c258dc9b102752c364b98b0c924326f44904ae990d62ba2496c9cb12592a4e1358a92926f26f449b498d93962632564c9df15912c664da8ae6928725444a14a1992ea286248cc9df12312b5e4da8ad6962f272c350895f0805285e4ed8a16962b272c4368871052625342014b1393b6098a588c0fb0e3a1b3a587c39909212c364de804503821152585c8c512552bce51a859708662bca584c2c503a12c1e369885f15812c161da86cf0afe16ca581c9c7018d284626a8a1110261f4a526c5e70c960bdc5264b01803a2be610e8911822e29ee0ca8a5394a602641488a7b045224441b78af908fd28ae51586ae95ff0a441a64a358d5e28d44944afd8a4e2bee03a893f884a0f94566c4f315eb2bd41818acc926b040457bcaf7126a24bc49f4af9925e095a57bca3912692bd616b88b304052bce459820295e3204c3e949b99372088c3874aef92f608541ea4a6993b626c4259807900622bac25c49e39362003437884b9042600c256ec4c9052924be44c8897125d27864dc870e924f249c0f6492192e6030c42f81969107277c1ea88830a65285645982030866165c4da88b1142a04da494c8b1026e2344467837f12522784490493385d60daa498c85f12e619cc1758609032e2ade55b831291e322d410188f101a6225c44c85cb126224cc56e85c713c629a2498c9310a8527be05589ee95db277c4af895b0fb1238e4e486a511c52bae522815495d320ec0c54ac78f5e2b1a573c9890b612b96439886d111e0fec1e14ae38f6611da569cad30b2a18942638ae1848e22e256fc77d0b16216a56ecabb12652b6e32187ce95b316cc3674913922608d256bc38b12b613ba49ac47f06de0a4404c8195022e087400e84a10dce18c42e582030a8624d4498c37907ee122c28282ee925f279c55d89e891e322d4478892f04060a4406985cb0a860de424582ef0a0a0d341fb8257147224c256ac5a705e1245e21981a8925b0e144368871112e2264496891709d607d4041897b028d28f651e848e9173270c3e288b908912b4e4c284c700b92b4644682c1016927ae49689eb0469237646e89bd0e812466024895d0cd52446486890b039224444f18918959f26c406a86070cc928d60558a34959b28ac3574acb87320aba48fc86b137a217c4b78375123d2b264c5874c958326f44b98ac0958f16ec1b54ac58c5613140674ac393b624040f287b895831af44b6845494bb29740bb4abf8e1217da55ec1c909d524e6121880311e5293608d8776927f095c5298195022e087400e84a10dce24fc2e5893914992aee48489238662248c11a4ab985e22ade2d3824c956b0dfc4f084b69567006c26387c4952304a45484a398dc6110451c833c9563172c0694a39921a28e444a85c7046a278c557c2cf039208a2556c97d10152aae1c2832d092e19bc48c4aa9938a063a553c22b000e226a552c6c307ed2a8e543833d08821b8a550c9cb054928962638a24925f23c4517892e953f272c4054a9d8fe2024254dc3b90bed2a4e4ed8511152527764ee85bc9533122c30b81a494af295c3714a978d5e17f41fe4a9581060cc448884ea944b269c2a08a249527126450b4a4389160de42a181d100b202143f285930cf21b3c38e8a4301f610c41008343011a2362548c23300752a3e218829b01192a3649983f695170e142e38a898cde0cb2543c3d9039208a4167823494f70dbc53d847e94f3279c23f836f052214141a683f704ae1b0c53c85aa91b30e5c46c80da9457103c51549ef827a27ba528ca510029245648a84aa94a7294c0f44a2f945e136a542c5030536066248bc3d9122d29d653a86d895071e443f882349503080c219859694ff0a6c2184a7d8732000a53dc2350dc60b3c52b4a7992160cc411a86e3092e15cc1c287f10f2129de33c833294eb171c33785c094e727244714a7186c612340bd4a6f8536140a536c385122f0cb424b866f122d28964c28a2494d727142bd4a5f8eb2297a4f3c9e7046929a64f3823494cf17643174a65844a1532531c0fb00b20f3c0e883790a8528e651c823494c30f3c1bc4a5f930a26b433b8a2494bb18942c14a478a86291a50aca15124a26642f24a5b83c21e6252cc5730b55295e19e8440941b28343a449a193421b7252ac2bf043124764dc891c92371e6c3e7491d8616167c48e80e31235294e3ff8a51841e28be0868a2f122a076a521c0850cf2290c3674a4f8a86172a51fca3f091d29362a182ef1497122c1bc4a4992621a440144a4783a20162489c2cf1226020a522c7370c75290e245871d06f203ec2a1898d03a2080402c4a4187ea14924c6c7ad131a143251fc0470d5e03c42fe83fd06a128f61a880f1008d28ee15f810e9473242c19889238dc62444491844091c7232c47188e9029128de05c873e946b1d24519c5b7014211643eb4a318c160fda517c0df0dc5289602e87c5144a1652516c9db06d528ae25d89ef8f4a066c298832513dd)) (q (ReplayFast.packedGroup 6 0x21b46438c40969321b44378b490ad62d1a64bcae3124a23345324c95906e325441a88cd124e22c46274c9591622ad2649c8b31501324645988b117a923c647889ec991f20d44938837116622c45278a6508de28fa625c83715c629944598a3d149e312a646c899112e322e55e8a9511e324244f44b9195ee2a5c51e8837106a27c45c88a33141a2afc4788c85990a2992508c8af142132266248924940f23c4625c46f152d2e464f88837106a2e445038c4a990f042c42c8714990b3144503c8cd141d2ae644c889707b229b2500c83b133e2802560c479136221945608ab90cc92b4e482887715a5297e43b88fd14bd26de4d889b7140d320e4b989bd059a1152563c9db111e2b1a548c3bf13862a42504c8ff141125564aa845b0aea147a4d0c89d01de1dfc4d04c8192aa027437a851e98ff25543b984450a3d2cbe4aa84ed006e147a4a9c95308c615645974c7d92aa118c172851e98f72274312838913412dae41d86250d822daa63cc953029a2cba63bc95302822cba63ac89d045a2682639c89d00fe2682638c83b06da2daa573c9b50b420edc5734aef92e22bba572c5bb104a2b92637c9c10dc931b64df80a894d721cc5354aa990e62aa2635c86d13a20fc2634c86d13a20a2a415c9b310561aa2633c973137a0112632c973137a0bca4d1c973137a065a4e2c973137a115250ec9b71439287e4d88a1e91c323844e288eb0bc120be47089c511d6078a4e4c9c9105e1ea246fc9bf11be268a631c85d0b4e04542d74c6190ba1dcc1e585ae98bf217423184890b5d317642e871b0b5d316e42e81bb0b5d2c8643b80ef0e0e2c8262cc877073211b45904c5790ee0a6c0d38b2098ab21dc31285951641314e43b80ff164124d6357814f126a13242b049ef8d5e27bc0a74add8d5e24d456e4a65826e299425b4ab5956a04da526ca4d026d314609b82250509313e09b837f07d931360f685e5094e0e52492c1ed0bca173c4924a9d846a2a743174aaf955e08d257fc235051208f2517c2d504ae28bc57f4a2b85aa00a45178556946328c416a4a37946e0b5257dc257076a2bec3cd803e94a3095c0148a5106992ac612b836f15fd246e48d825695fb2bf41248256927f24fc0de80fa94c303ec53d8a609223244427281a495f3080c2c98af9058a2ac2580c20300b22c0439680d2922f080c2fb89171455293e1018a4f01a5312e25b80c50a99312601184b6988f0cc404184970c4529d653a83309513020c2e38a890c452af655e808294a7294c22883b4988b15fc1da4b098b26016457c8b089887164c02c8af50fca0cca620c5930fca0212566cacd04fa164a53bc05914ee2bd248ac6e30c5e24542204a5994b21b8a61fc6e3006a01a261ec02906de155a54dc0290d861a4257bcaf71535216e2d3846110b5250e2d38371128530ee2d3824e9873169c1804c378b4e0c4a61ac5a7005d30ce2d387c892c3116c15a89609863116c05d8942985f116c0ce4c2d88b61ef2615c45b00b530a622d81cc921f03bc327890e91e703bc20588f291b703bc1c388da984f0e640a988f2984b0e643454c2387320ce25aac29b09a62d52610c09d0d6e258241cc09d0cc220e2574c09d048a2ba260fc09d0422250a60ec09d0f41306e04e812691371dcc353889a98331dcc32a8b50982f1dcc2088960982b1dcc381885a94331dcc1d88a1898271dcc0d94c118ee603ca607c7730a112dd6203857116e93036203830f16a9302e15f845f121d302615f826516e9234e15f85e311a5301e15f860516a9301615f80a698070afc39d4c0189da11a45a84bff89da06e441c4bfd89da0a1a5fdc4ed0df52fe627684f097ef13b417f4bf589da17a25f9c4ed07792fc6276841c97df118c154889a97db118c007896097d7118c243883897d3118c0d18a1897cf118c37c8ae897cb118c362894297c7118c3fa4be188c617ba5efc46303e52f76231851a97b7118c0744bd988c61d725ebc5e5066e0e52571c5e50f162492508c79f0a0e2b8c5084bd58c4a002c4794bd38c4a079c4694bd18c4a0d6a5e7c62502652f36312850e964f072c5934bcb901e2c9a5e4c65314312f1e3828a18978b03e450c4bc38b1a28625e0c56914312efe0a5889a977b0ffc5a84bbb84a225825dcc2fb10b52ede1d6885a96570ae45954bb581ce2ba25d9c39d15d12ec63208ae8975f111c5744bad88ba2ba25d5c3c910712ea63068942974f10644a14ba5809a250a5d1c0f5121d2e8635888f2973f1b6c46d4b9d8f762dd25cdc03316e92e6639e88d2972f018c5aa4b9582c21cfa5c9c67901092e46062828493cf27a44f349e393b6278a510c9b113b612cc03c8a209567270c5594a25938621dc4828a24958b26d45624aef93be2bba424c9b110912b464ed8ad0955b27543ea49cb93962ab25c7c9cb00092e364ed87b89717276c28e4b8993b60b8a5c3c9d504dd271e4e38380970b271c30f4b83938e1b5a5c0c9b50f012dfe4d8874696fb26c425c4b7b93621a5a5bcc9cf07892dde4e7811096eb20f432e4b73936219925b8c9b50c552dbe4ef83d496db272c1d74b6b933e057a5b4c9cb0ca12d9e4e580f696cb272c1294b6393aa14ba5b0c9d50cd12d7e4ea83d296bb27543ea49cd939a1b225adc9cd01792d664e1818c96af270c01d4b55902e0d9a5a9c9df0fb12d4643c8590969f) (ReplayFast.packedGroup 6 0x217c0d78495118a263c4f782cd19c626cc4008b5496f3226c5bc876919861ca424d85c5181e250c5f38937138a156c0498c5f114d2de66bb898f13dd229e0658ade9aef251442f876512da208c4a8886b059a3584671824d074a191c4a18be317ce35946bb8c2918d208bc0ba8b4d114e1cac3668b790b4e0ecc5a84b79899e2fb263ec82312a220cc4358be317ce31a44538c7d17d9350e41186ef087a26fc4e88d429abb1f6c6ae4d9192c61f4c43084d710462544408894510d6265448b8cc91b3e2dcc59987250c4e34d412683a510b6250c5f3887f11523642608ca2718a5367e2c08d9f181e35825ecc9510d3630b45f18bd9182231a445388a51152258456f84cf0c0208bc5bc86cd0e5630625bccc6d16f221ec5a94d9f928a20c4294804117ee30a46cb4d9d950222c46ce4d2d8c0624ac69688049b3b36744668927189e353c5194d9d9b0a36743e9894710be263c4f782cd1b122ad45068a329b3b265448b4d9b96e22cec4d989c1180d28a61738a289a53104c21b8b1b1a522d726ccc495118a11d458d800d02aa28146ca8a1c9b2f2d345c0875710553656094801b11e5364e05f89a29b23004c62f4d8f96ce1a945b64d8d92d20fe45c04ac181aa1b4c5604d8b918e26043b18b6a96ab2d5457d4d898d7a0fe46714b558c5a2c6c5aa800c99c325b45838ce11589338e4b68ce31389361e6708cc29b0b26646154d83916235ca6c0c8c5125535fe4f28019157935f648284c7164135ee45d8b5698572a044588d6b9ad62b8a62ec87f115208fc29a8c6d185631726bcc81f10c22dcc59986270cda35de4a4895110d62f8c5f38d6515be35d64548c689ae720c45408d689ae325346b24d3f920234fa6b7c0d10386301a656ccad1ab135b64f88d6b995a313a6b4ca131569359e1498ba49acb0a4c5f24d4d8c6635326b1c125151535864b38c829abf2a1c0fa8a9f12f6244a6aec233180d356e4588c969ab3249c4588c4e9aaf27146aac56b134528465408cb713e2283451988b1189d32de65b8a109aa7284c64a4d518a0a0bbc5258acd18822b64579891b192a28cc5408a0c9a9f2a045064d4d844e2ca2657c009195d352e3198b2895a30f645688a1713ca0f7c4848a8a9a9330bc5b74d4789f625dc3ef8be89a8b01ac5a64d4392862eca6a0c3df05822a9a69fc423162534f61ef82eb166d34ee4368873036925664ac80c301962b7c4548aa6964718cc2bc8b2295d3209c42f8c6718ca25744ad80c315d22ebc5538bc991262f2269bc5810fa2303c69b8be696172c2c575caeb162534e66078bb09a6f256c6334cb1895a209c4ae895b19622ec269ac96d1389252e2ed894b17cd34ce1038579010e2c8a536c3d902ce19cc5364d3182ce19cc5534d2f912632aa478caaf04f2107c4784a018c06231c5004d2d93122daa4d2c8ff134a31ea596c633165934ae27d88930fbe25dc5e04d25911e12b44bb8d249a5327e41d34d278eea0c1c5e54d258a7e2f02691c9c51a431c945b94d1f9042071c5994d1d90c2346e06a8b729a33024c4468bc093f727ec58d4d1787be0b046794d1590be25b46334d139202333a688c94519f5343e4a3882519cd2a3e547898c9a1b19cc685c16719e534261ef82c10d96322a516c88f1459341e2568945104e2eb267cc7ab121a242c67a8cf89a0b24344858aaf19fe27b2681ca6510623302680ca95157a33fe44a89e899fb1fbc6268bd71062312267dc8270f262eb267cccf910be319267cccf50f56217c0618c6713d225744ad89e501262eb442c8bc099ef217c3698c6499eb107c13c8cf393d227924fbc9f716b133c61ec841f04f229b2677c009195d33b64a38ce699d7314454b8a3c99d3218406a8b2c99cf0fec5d24ca796d620145bd48ef91de329a672c8751461338e5c08ce19852191a66fcabb08fd3376497847e958f218c5634cdb906a20dc532892699b30b344d14cd795ee2a5a66ac8b1189e2ad457188cd0eca249a669c50510ea28bc5188a3908fd33462598b1c999f12cc5c64ccd835e1c445eb8a10913729dc56c850512360bbc5798a4b148d332e53289269453104c1008b59131a18b45394a63989e2ad4466892694f729ec0a8855b14c52bd657a800907f628a24a0c94115e9332654089170fa622c46648a0d14653326627881d1992313c64a881d12a225cc1888949199616043e88c0f17ce319406180cb182a22a444d4ccb92920c4440e895112e62dcc59987250c4e319412683a50c8e250c42d8be317ce30a443f88a918c614d4634869b198626645714cc9924e233455a83690da60354632824d15aa2dca64bcc51192d33166148b4d12c20a646624cc795062962662c2c318d92e3e4be8b8e968b132c5a24cc392da2d32660cc51141d32fe5258b93188232f46578b10997b292c5c98c4100122c4265dcc49141d32d66288cb499732ad46278831124d32d64928cb515c532de40a87d2996b20c45324afd95b62bf456c8b9315e531de3708c7699671f1c2888b30996312b450c4caf904a25345d24aab87b22aaa515c87514552e3e5c789cb06a62722656ca0d1465329e52c8ca699571eac1ec8c1d13ca2af400c8977179132a643a8a30994f21d451b4ca598260b82651ca5919432ae45414c9f98822b1e3e38ac6993b22c46288837106a325a64dc9ad00ae104c5b34c9990e6))) (q (q (ReplayFast.packedGroup 6 0x288c504890e9643251c4128b9315b22b6c5ca8a4b0fa22a8c5f28b11137e0fec1568981148e28dc4d68c3f15fe006c53a806112062c8426180cd16d92c5613c841f154d326e31f8b5c9ad71f4c4cc8d6a9abf289c4a0c34716ae2a44683c01b1741265e2948581181e2c345534aa3904a00244a68be49a9721840648d4a9a370da468d49e790c21b4c1b489c49ad72a046b58a89196e279c5198a811419279e47b8825156a2b044ca891694e70fec4a14b6d96ce2db42428a7295132a046b6492f925e28e448d8ad917262a244668a81141a28cc6278d5913e21f4c4f38aa3132e32dc68388f7104e2a8c52b85a1064625244978a391236339c44d894115ce198c5658b7c9a0f24bc51c891b15b22e4c47b8ae315462a045068a33107a265468349e793322a8c3d5892f1472246c56c8b9315022834519883d15c6265448b896d10be335458689e695132a8c4cc8a88928325244e7894109fe176c0048d5e932f1f4c47b8c4515c6252447b882715b22e4c4308ba51b320c444cb89169b33161c4138d98988b161c4a4882709ae21845d28d99975a1a345994a898f5624bc51c891b15b22e4c6158a81141a28cc55a8b07132a245a424c821038e212255dca45163921465b988511389238e00c8cf2980b20144fa855f180a2db44718b669a0f245c66a8d07157523de4cc88f698fb10fc5894a0192fe280253fc1b10416332a609cc130f5e285a648c3690622332a5fbc587103a346c532892711b225244df8ba49b0b12cc5814d4d90c23532606c8eb11ce26bc3198a9901a2303408e8b8491ef22c43e9850505de292c47b8d85149e233c4688bf69acb02cc0328cba989331243b28a0e9a8725c4521cb4d0eae2e025fbc46f147e32d26c2cd8517262b6428288f712360bbc5258a4f08de2a5c51e8999193935561668d5519053546527846e91ef14141778a4b149e36145c98ad91b2223dc6a88765132a2afa6a8c5051aa236145c98ad91b222fdc47b88351236290c17788eb11ca350c44d896311d623a44728823118a251c56c8adb169a067c24d85c5128635944df855b1622324451b8905135a06040468a7f13122db26bbca6f11b2287438c8b509abb27c45ad883510622a5c48d8a3d11a22992648c90b121a2aac5418a589a87186c41188c5128e11d458d855f100a280c6a188d9120a26fc6488be51aba17144d98ad694870bbc5258a4f11d623a447388e5148618443b48d770eca265455f4d77928e265455f896d1aee251463e85c491ef35445fb88c50a0a0bbc5258a4f08de251c6c28b9315b2364456d88f715120bbc5258a4f08de233c4688927152e28f453286bd132a2afa544c91b125e325451988ad0c36265455f896d02122a2430d82ef1496293c2378a97147a23145c98ad915b6273c6cc82bd062e18446228b11092a06bc5bd89891336157c4028c8d13ea362c66d8179180e0cbc5418bd514b2326c54d4d9985de292c6cc8a46951336645238495035e2dec4c7899b0abe20140068a1b1806280c50282cd143a275c544894705262c5425f80511866306c6cd4a8996222a240cf80a316e226cc4008c07188a27043c18b3b11c226fc46c86ef082624145244a8993ae2e5461f8a0310be2ae46518a9b15fe104c5448c47192228dc0e7855b12f22a7405f888b18f123de6a88bf70a0a0bbc5258a4f08de251c6c28b9315b236444ca8abf12da217c47b8c1910be251c46788d11252249c5198a97147a29943698d89131e286a60cc91b192a28cc60c8a97147a186c64a8a3310be231456c8adb05de273c15e86110ed2311458881af1a5206bc30d88c513021d8c6534d2999b6263c50d8d610f56328c6948a9a9833330c3948c0f1906263c50d48f78a0a0bbc5258d8517ee35446cc8a4698f3268c60e8c78988f241402b856c95130f6444c8897151224246234b5b96b6246c41b8a97147a32125adc8cf147e33026ccc61b1b31295647488e513ea2f5402b898c9487273c30d88c517262b641778a4b148e11d458d8a430abe2014006867114aa280c5378c45087a18b44828b5b16ae23dc6484bf78a0a0bbc5258a4f08de251c4088d8517262b646c88d5117ee20d44188823152e246c51e88d111ca239c47488eb14ca27c465b84d710c2265455f896d1b3e30645b98b4d17021c9431989cf13661d5c69a8a99188a09343c189cd17f2308c0364b558936171456a8d7897f3250c4df88d897ef14141778a4b149e11bc4a38951102236145c98ad91b22265455f897312da217c5fb88cf11a2249c54b8a3d1982299465b881d15812fde48d8837112e2a5c51e8c85196e11e440e8c19169a2e043ab8da116662dcc39283dd0b86189c69a863301da09341d2864717ee2fe461c894310b62d544158c6f10fe317c66287fd099e30026d0c85f0a5216045fb8c0f190620aa43dc85f1a47161c3d58d229833217c394849b181e2b546914b51877e2acc5488c90990b32144f84b2380f62c8a453c179086e30225aac81d16660b0c5f24d919aa6246c50989289b3b218440e80d5082a2dca68dc861103a346a6c2cd851b3a22c46c8494590221d944b689451062330c5c087570c221da44158c7d0b1d2de62c3819f174a360e59982c3169936466a88a81141a28cc62789f11b2232dc6c183230fa6208c4a8894510d620d45798995122e25b43b2885f16f2) (ReplayFast.packedGroup 6 0x293c42d8b9315b236445ab885f132a2afa5abcb570a0a0bbc5258a4f08de216c5c98ad911a2246c54b8a3d106a20f46ad88f714e22d5c28282ef1496293c237885b17262b646ae8b49196e234448d887310da2b6c5ca8825128e06bc60f850505de292c42d8a4f08de2e4c56c8d5d169232dc0d78495141200340aa8a051b2a287260fca4707f633b460f8ab9194615bc61f8ae5193216a454e817310ba224454c8ca5146d356e4cc8d5a994b29a464a8a33141a324c6208b9315b22b6c5ca8c3f003609ec5238a9d15ca329464f4b4990c22d5c5a4885a94eb26a462a4aff8e4220461e08b32969314141778a4b149e11bc4688b9315b2246c54b8a3d106a364441e88f7132a2afc5a484951132225c5c98ad915b62e5441288111496251c4b684791a3e291c1df8d23157230fc57f8a751b42352c5998b731532047c3928a9d19c6108c47f8b13136635bc0c24b499332356a592c0c90c66352c5928bfd0a5136864b680411852290c6d08b809b2f20445718cd512da365a69ccd391389216e42d885f132a245a49ec90f127a282242dc85b11ee2d5c5408b49141a28cc6278d91125e265448b8a1512922b646a98825102220f44b6876517622ebc0d7849506fa354c57e8a090abe00344fc8a05074e28744c789891316006c4f78a4919060e944a58be7127e274460282e706ee2d7446a8c06975f365c53b4a15942a2b8a6cbca7308ca126c1268d969763252441281b10f262ec45d78c0f162a319a5a4cb57150223346ac8a0d1465331e5098c4e98f3251c5d2485b96ae284442d8999132d216e5ab8a81119a35645068a32932f2a045068a33189e2524435886111ee20944a888cd1a622b8c4ca891712da265c5b987250c4e34d412683a510b6250c05b8be69a3f209468f4d31989e356426b8ae296af2d5c3e94ba19126229418a4bb5904a2ed26b0c85f1ac124a620d8a9e991f03440e18b8491c734044b78c67161a238a51fc927147e29925abc99916ad303650d8a3296af2d5c6c8850505de292c6068b67191e14141778a4b16ae364460688cf149e11bc54b8a3d196a1eac4948995174124a628282ef1496293c2378a97125230345ab8d91119e28cc51e8cb50f56265455f896d10be320c4c78a1a991f246c6478c4b1ad714141778a4b150223dc6878a47118635aa5d0cabf0eca2c1c6654b679b222a045c9850505de292c527846f1aba161c65b8b671742364428282ef1496293c47b8825119e246c62588610f56161c4ca8abf08f2348469a4ba1924e2a5c51e8cb51b3a29926b4c6d31ad12d5e56c8b9316ae26646154bb5838e2cca596c86101922cb25abcad917262a0460687ab132a245c5838ab5141a28ca6b5c4750c362dec0068155140a12546ca8a1c981b1f4c4cc8c0d0a0a0bbc5258a4f08de20ec6b58b571ae62a5c51e8cb50a0a0bbc52588f7106a2bf448d8a4f035e2e5461f8aff12162aac6c88949104a254440a8995157e1d945da80ed049a125461b8a73148e34c45d04b57981a2b645c98d72974328244f98a1c976b217c4b6886b161a34546b08a75095a22845da895512c12c6627f8a2516322e8445d849f16ad30364cc8c0c9b0b23ac4738d8491bf237c62a4c0d981a2e4c56c850505de292c527846f1b2223dc6b58c79181a2e4c56c850505de292c56d8b951ad6225c44c8ab9191e312c61f8aff14ea331c5c98ad91b2214141778a4b149e23dc4ca8abf169211d4461861b18312d265238a730ed20ca410f8b48998f331c10481af1a5131e648d88cf124e2a5c51e8a65196a06bc4ca8abf160e09345398a4711ee2b6456d8b951236242c5558b07049a30dc0768d31092a28745028c789a53186c4618989194d306624a89399636341e00689f9140a28740948d0694e7251c4128a729a63217c61f89d708462a744478d310f8e2cc26cdc495035e186c46289b7143e366c2af8a1d039e24e2663ccc7153530364cc8c0c98f300345044bab981e2eaa6cdca05001a30ce30d8b1a981b30ac6068a81132a245c35e8cd5141a28ca504c61b16f9303654089471aa620544098995122e367c0768647185230346c68bfe981b263c4f74d9f960e284c55a4d6b8fa635ac6cf8b9313322d9a6cfcd731ad5265e4a48827106a1f444cb84ad17cd2d9e56c850505de292c527846f1aba32dc4308a97147a252447b8827107620d465a84d716ce23dc56c850505de292c527846f1aba32dc54b8a3d107632d443084d7106a246c24a8d911292204441383bf132a2afc4b68d9f16e61c9460689b319c52d9e44d8d1f87f6347c590cc310081243e083863f163135ae3e98d6b17262b6428282ef1496293c2378d5d196e243c41b850505de292c527846f152e28f45328c8f16422664571490f9ad614141778a4b149e23dc4cc8b9315b2246c467892708de2a5c51e8a65196a2e4c56c846f1aba32dc4128d911582265455f4b21928e2e4c28282ef1496328c55c8899112e20dc41f88f7104a2c84487850505de2b645258a4f1b222d9c23c8995157d2d9e28282ef11ee20946a58a9910c2251c56c8a4b149e20446c88adb16661c8408f8a9b16ce2f941d285c50b1e265455f896d1b2d243e52381c707f630c43db8a711931304600d8c109b2f35846cb4b6795b22b6c5ca89bf00120ab45888a3713020b9c05789ad16ce30fc36f80cd153a)) (q (ReplayFast.packedGroup 6 0x23625bfcb7f116e24aa47bcd0f1969309e43a8adb184e28e442d8a831a0a2b743d588b508fe28d4486890b11a2233c51888f7187a2a3c68b8a6711fa265457e8d0107c620a45568a7f08de2afc54b8cf5192628f44ce8cb494ff293c580838312212bf656d8a8315ba0a7c486890b13be2bf45808af905a6137469589e513d208e4393891895fb28e445a8a3511a2233c2378abf15fa2a5c51e8a7e955b334403c818513fe361268bcaf31a2e124c1eb8b08951f23a44728057120a2a3c556482995b628e442d8a83184e11fc47b8c3d15ba0d5445a8a35121a242c46888cf105233d44ca8abf19ae2c0457c8a3d0fa6343c1fd8825196a2e844f289e90e4e26746804829932a2b6c51c885b1506309c23f88f7187a1f4c4148999140e2b743d58a39116a23444678cb5147a335c5ec8cf919ee32225ecca0711a2233c0d88bd890532b743d58a3519262afc5808d0f15f1324e0848d1497b3082c6444d17921a242c68b8bd891ef239c47288f710b628e423f8a31192626fc4d68acb0fa6186c56e88e911ce23945ae8b7f0b0620a44fa8ba5129e2d9247bc45716b92f6643187c715ba1a745798a17166e1ebc4478b089b0722344f24afd95ba1eac486890b15f930560d784951439324e47488e711ca26344fa858316b92bf642f88e2955b23ac47288c50c71309e42d8a3908fe23a447388e5184e21d45188759131a27d42c18aac984f2b7423a885b147211fc61e8c270eb221d45184ad993e228e445a88d1119e340a56ecadb121a242c5558a8298ef222c4bc8c76984f2b6c14f869d138628e445a8af31726243448588e911ca26344fb86df01a208cc3168a5b184e22e452f89d70a8234145418d0114ce1b2c56e8a9914a614f4047891895bb13a42918a1693ef23a447289f713192a96431853f196529664f88d631466313a477cab114ae11fa656c8c5118631046b9cd73150232b256dcadb11de216c52c8aa4949b1fbc503c61d147a281c56e8a4c95b72b6c56c8b9315fa354e6498d52976720543e94a8d94ae22d645a8a8d10b5249e48288c7140615b2532c969149e11bc55a8a33103a251c4a88861141a2a5c5408a3d148e2994493886b09ae2d545a687690c22290c5f28ba912861f441598bb316e631a431388a91829290e4a3896909ae2d545a6876914862e04435881d10c2360c2c087d100822f645f34c61915231826c1c81d128e360a6c8cbff0a5130e64fe8a4b156a28cc4ca8d6298db31b461c82b293fb1f4c65b84151496251c6ce8a4f008230a46c68995157e263c4f7481798ae02326b1ca0d149e2afa6a8cd5114ca2a5c51e485b9162216a6c9c85f192a28cc4c7899b143632341668d9299cf209c4a48ce69937239c4728c9a9977082c0d88cba9aff0f646bf8abd1212358a5adcabd12f627946bf833f1791246e4628b7e96af23144954d0b90ce2c346858c669a5b230c6964cd992ce33626ccc865104a25241888d9890a321941b488509b3336645d2485b8a0a0bbc525885b121a2d5c48d87d3149e11bc54b8a3d106a2d6c40b8cb7133232744a381af13fa217c6c88a81172623dc4128adb172a30fc439886d11ba33b442d890d16ae246c28282ef1496293c237883516b6125451f8817196e06bc1be8d0716f933b652383fb19da30c455c8ca30f6e2b9464c85a9153a05cc42e88911532329451b48dd94e223da4fecb5710b614141778a4b121a246c41a8a4f08de2d6c40b8cb71b222afc51f866706fa06bc5be815513fa237240bc861147e216c4868b57123614141778a4b0fa6293c2378a97147a36445408b9311ee2094439883710de205c1918043132a2afc4cc8c9d128e347c23c8da1148e2dcc6a58b250e4a2a6467187890d1e2e0c4d98b0f173535ae0f28b1d0cee17245ea4d5592ce35525b3c61b092a341c5bd4a3f96ae14141778a4b10b6243448d8a4f08de20dc41a8a3f16ce35ac4cc8c4a9ad714141778a4b11ee216c5ab8d91121a246c3e98a81035e251c5c9882515b62e5461f887310da29c46b58ab9194629a430d81af11862dec24a8d0694d3291c1fd8c310f6e2b9464c85a9153a05cc42e8891153228dc13d8a6896cf216c5ab850505de292c486891b16ce26646254b678a0a0bbc525885b121a2d5c48d87d3128e26d441a8a4f08de2d6c65b88371b222a045c988f7104a2b6c5ca8c3f10e621bc40b8b6710c22ae46518995157e347c23c8a471b4212541df8b251a962bfc5998b7315322a6c08f89af0dd61a3c54e8b83084604745138a1c96af1f4c4cc8ad917262a245ab8997196e0df45408d5311ee20f46638947132a245c42f8a0d1466313c6cb889b08ea12546838b7c932f266456c8b9316ae23344cb8d591a9e28ca5cec93b1739331e6638ae296af2b645c987d315022a245ab8cb7132a245c4cc8c2b12da354c47b8d9f0fa62a046b98995122e35a442f8495035e186c6a98815102626646158947142603b43238c2910f22bec35e8bfe95f7216c4868ce3148626cc57d862d180e2e5c14e88f3003628726cfc89b15b22e4c5408995122e29cc1268d9e94272a044ca8917160e284c55a4d5d867e2e3a6adc8c30b42329a68fc94708f2347a5abcad917262d5c4cc8c2a96af2a045ab87d311ee20945608995122d2d5e55a8a0d1465216e42d87d2964b27040688b251531216e28282ef1496) (q (ReplayFast.packedGroup 6 0xf8c43a8a30981b30346274ce594ae3392498c90915162a0a505ca0b143934ae44b8d2b150e2f02679c897113233ca619c47518652db636f81fd16d932364898c8d17812de640e8b7893b726f44ed89309abb225c6ae493d8b4224f2500c9d514013176336868d18b92e3e44b8b8e9267218c4ed89329aab217c6aa482d905a2552597c82d165d2306460882e91c3230447049c990e2272248ac91508fd295e52b847e9a47217c6914ca79186329a66ec7af19b9356e4bf8d5a9b1305c46c44d3389d234ca69ec8631a7932ce4318cb2959f21845674a5f9386297a68bc5111a2d21a64348bb490f711e443d48219042352a658c893196134661608d1899b3217c66c4c79903a31e265cc8b1197129362d28bac9a07340c4f849239562248c23f4aa5911a2a9242dc8b310b52b6e4b7812512413376310846b167923be4b789a2961724045854bc1978223ba528cbc10a0a294466e8c3c945f2f045174a6794ce2b6a650cca115b52e665e08b9891a72f044694ba397822e8a605cbc118152f4e5e08bd295632f045584c4d949a3132541ca8315b5281e1e88bc191662f0243dc81d12da21ea5e0cbc1140e11bc54b8a3d15b232dc51a8995157e219446888cf147222d464887d3103a2b744cc8cb512da348a4f1c4c718a9281e5038bc113c61f4c6548cb715ba23444678c4915b6281c486890b1472216c541899b1a02293c56e8ca91782278c3e98caf14c232dc525819f08fe23444678d0d05ce1bdc2428c3d19fa294c6b289471a8534365038bc113c61f4c56e8ca9104a32dc46888cf1a1a2b6c486890b1472216c541899b1a02293c56e8ca90fa632bc5308a4b05de341423f88e911ca26fc156898d14621b7c00d89ad18b227ec42e88b714cd34365d28947133233f2624cb011a1e266467e4ca995b6281c6548b011782278c3e98cb715b228f45418add0f56067c486890b11a2233c4cc899b12c6265467e8d0119ae251c18b8b0718922d32685c46b05a62cf2654cadb092a28e457c8a4f14960bbc42d8d05077e32a45e089e3196e2b6451e8d0b15b62f044f183bf14722be465b8ad9147a293c42d8a8308fe24344858d0d140e2f0465b8ad9147a23444678cbb132a335a686cc3d1a1a266c68085111566281c56e829f11ce239446888cf19362d7467e82e715de2982685cadb15062b743d5890d1216258c4ca8d0b19ad32a65338ca9143a159c501883f11d6239446c84c719a5278e43089e2976b20741398b3293c72b6c4f18bb5147a2a0c56e87ab121a242c4ca8cd71336238a644c9011625278e5da8a3d1332278c50388d1119e32224f1c99519ad322623c836906223222559cadb150624344858ab3139e0e6c680851113c52ace51c88b508ae296c2c18ab315222f52686cadb150634344ca8cd6976b28e445a88d1119e2ed4665899919692ed656d8bb51a0a29ec5338a4f19de1f4c63b8861103a2b742c38a39116a23ac47288d1119e2fdc5b984f9135e1cbc4ff8d85122133be51c8cef10b611fc3e98c27187a1c8440e8add0b0e21845994cef94721f4c56e88b511a2233c6778adb144e08ec2b38a3910b6341453d8a67176a240465487d3149e2b7445a8b1d195e29841a48a5499df33bc4cc83bf11ed33be56d8a3910b6341453d8a6719521f4c40e8a4f15ba22d446888cf1332287465a88bd1a1e31e46778b01137e27dc5304bb595b628e442d8d0514f6299c65487d3103a293c56e8587116a11fc57c849510c22ed451c88b511a2233c665899919692ed663b8bb5165a1c845808911187a0efc0688c271abe287253dc7d3147222d446888cf14f6293c47588e711ca2bf44678a39116a2344665899919692bf657e8273023e01ec5808911077e1254647811d0b7207145138a031aed2bf643487d3103a2b742c38b3294f72be408f8c771996266465a4ccb947222d446888cf082a135c66549fb93f629ea6a2c9710e2635124fdc83f0cee334a53dc8fd18b123de47b8b0098ef218440e8add0b0e2cca613ca4f15ba309c56e8a39116a23444678d0f195e32d40c48a60984f2c041738cef14c12f0656d8a3910b634145e08a67184e32a623f827b1951309e56d8a3910b634145e08a6708fe309c47e88751461309e56d8d051782299c60a8a2704762c4a5e0cadb1782309c4e78a8315ba0a7c486890b18ee22344f289e91a2e266c6804c7795b62a0c486890b116e266c68048df91be159a5e0cadb150624344858511133634024f1cadd053e243448589e313ca27a468bc499179b08e448c49e38d3a22345524c27984e28e442d847f10ea28c413d88fd182a06bc50289e291bf2f3446f4af39a1e291a512c47514493436486890b1a19309e4cd8adb147234145338c2715062b7414f88b515e6243448588d1119e340468b8adb118a24344858a3910b62a0c6808d0514ce309c56e829f0d3a11fc47588e517821f4c4628add15e623ac4728c77137e0ab44fd8a7a978328c428889051782075c4fc8b7e978318e421e84c7111e2f04447851115ba1a7451a8a93093209ac2dd8b311602219c4ca8abe978327a44f2853f12ee2f040ae8a17110e258c5a94d178a2222dc447888d15f231044f2846f14c227a454b8499147a2bbc4cc8cb4951f12641758b30916f144456e869d121a242c3e38863154a2cc44f2849913d127ee23a861b13f6) (ReplayFast.packedGroup 6 0x2a3446689fd1332331a4fec8b30fa62a1c5468d6d196e20745068a33156a2ed41778ac113f924e645983bf150e2a3430d89389a731f4c5da82ef150e2a344a3894d198e2c443b18d5a93c722cc5438a8d176a0bbc5258a4f13c634e44c7899911a22a1c54183d912d222cc4f18d2112b212541df8a1d140a0034513823b053a28ec42f8323176a0bbc5258a8314fa22cc4b38959092a0efc50e8567107a2ed41778a4b150e2a0c54683d9113e23fc67289a918aa29d43ac8c41159a2c445408cc713362af46bf8a3912f608543238c2f110529f6545804314fa207c0f28c410902332446b8c33142125a6533851113362af269cc9171ac62afc52c8d39131e27ba69ccbb505de292c6208b931a72291c4cc8a87151a331c6728969107a2a1c5468a3314c6261c42d8a4311ea24144c289690fa620f45438a8d1466298c4a48a5715060f643f18b55157a299c18b87c7180630f403283d71a122d346098728948728cc4b4883d150e2a34531832316aa299c5218cb7118a30540d78a05001a2c6a4c3ccb714862d5453349f3835e073c50f89f31829300e46283231236157c4028155180627fc50189870dde236c47083db0a76036460488bb1705290e43187d31292208c5438a8d04e634c45218b2116652d563e98949150e2a0c54683d9133626dc55e8cb7062e34c45aa8b4c9a732a1c5418d3912b2303445989991a72131c3e9883d150e2a345198a631292208c5da82ef15060f6424a83bf1a0e266c50e8ad9157a159c5138cb714ea314c69889e516222a940ee8be70ecd30365338495077e28742b38a2714ea08ec40f8aaa9a732a1c67249a7877e287256cc47516ad233e3ac8c5491a3278c6908959092a0efc50e8a270476159c54388d1119e29d467248cf919e20f45438a8307b22aac4f2881f14ce223468a8ad9134e339256cc85f15060f6455e8ad911dd234645989e31a42256424a83bf143a289c11d885f107a2a1c5468bb505de292c52b8a8307b231045408a89141a28cc531893d12c623444598a871262030c3e9883d151a2ed41778a4b18822a045068a3314c625244118a57151224f44ac8495077e28742b3885f150634e44e88c0d1afe29b44d28a66981b22cc5da82ef1496310442f8959092a0efc50e8a05001a33245048a1091a32aac4f28a7d18ce234453381e51715259e4598bb505de292c527846f150e2a344b68967181a2b8a53ac907098e29d240fc90103ca2c7253eca87150629b453381e5171534864f1883d1a42266c45983d9150e2a0c55e8d7f0fa620545da82ef1496293c2378a8d15e232844c78999147203b43238bff185230bc5f98a1b13de28cc5408c4f148e25145714a3991660f645418abd12de35fc42f8bb505de292c527846f19b2319c50d8a3319a92b661ec8a83157a27944bb896f1afe25cc56c4bed97da2d4c3c78b2e9a2b217c4b987d30196048c68a8b3095b31f4c4a8881515e2328407683a50c8e2ffc617894917e62b6268ac951102a2bc465084d90ece2ffc4118ade9a4322cc5da82ef14962a0c1ec8d21146628345408a4705a6266c55e4d2193ae278c41e8bb505de292c5438a83151a313c53189f11a42310452387af14ce2404589823b144e266460a899b15c6335465b8d7f14723452690c8b313c6275c6908a7d13c620f45438a8d14c6313c40f896d13322b8a53eca11182a06bc502800d141134864598a87151a313c4f8885f176a0bbc5258a83188634841918c15035e2314502800d16f5348665b8cc9133635fa6c3c7691b0e324a40fc7d31046217c1888a39103e27143e88d2097330edc487493d90b620f418881b119aa32dc61e83b71279278e4598bb505de292c65c8a331ac622cc4f188ad115e2a1c5cc8a7d197228cc3e98bb505de292c527846f152e28f45468495182a263c50e89991a06286c1df8cb5103a2b0453249e3916622b44578a87176a0bbc5258a8d1ae6293c2378a97147a1f4c40a8a8315e232841ec89e30c8e30a4648895913322af45238cb512de0c5c4a38cc3158a1d9450349e391662a1c5da82ef1496293c2378cb914662a346b98c41115a22bc5cc8a23119e33644c78a1a988f241402b89ad102e311a5e6ca8715060f645e689e3157a255453382eb11162b725e6c85b150e295c54183d91462112c5e68bb505de292c5438a8312aa15045688a66979b2af43938bcc95bb0f7c59849e380d61c9c4bc8b6e979b01ac5e64ad1948e0f5c56849a7920a269c4f14c91950e1f8c6724bf397e625ac650802506762d4c4ab897713722a9a45acc230ad9314e48289ad18a534de4598155148a20145438a83151a24046b58ce51a6e2aaa6bec959150e262c6be8ce49a6f26a46be4959950e006c6724d7984f6339240fc9490622207c5418be31ae235e45f38959114a33c463449598fa214a442f89731942319c63289591a6d28e61268ad5074a35e43e948cf950e2a0c6bf8a6d14ce24044aa8b1291a3093461b8a8314da217c44687c7166128d61058cf695b32cbc5f64b9f92021bc45438b1d0a7633944c28b9e9343231c18689a10ba615b26a5c62718ba2eda67dc949036233ea5daca8719422f024bfc475141128ae515885a945f27ac43a8a2e9a0732dc4588d02905f299c48a89eb1561271e2aa811d1182271a672cce510b5227e44f8aab1505255642d8a8714ae))))) (q (q (q (ReplayFast.packedGroup 6 0x22cc439886d190e2be2540c8b31501245e459891693c728345198a629afb26544598a831afa245c42f89e31992266c6bf49e3916635f43e989e3128e266461549e391662a1c5468d7d1512278c65b4ca7930202bc65349e39166216c5438bb505de292c54689e3119a32b430d8d8714ae06bc62188b31afa26646158a8307b22564035899b157925664598d7d122e2a1c54689e3119a2a045068a33156a26646158b070c8e30a435e896d16960fe44c789ee988730f46968b7b188600344ac8a051829361e42d88b3150e2a344f188cd1afa2a045068a33156a245c3e98a571506361c45989e3119a35f454087d3122e217c5438a8d141a28cc55a8bb505de2b045668839015e2c444a689991856263c6c489ee907322cc5608acd13c623346be8a81122e2a1c5468a0d14662ad45448bb505de20e43e98947160e3384126861115aa2c446ce8981196e186c0d78ca6907326646154d87987a33c410589991b0e30aa560c8b313c623346be8a8113322b046c8c1af1a5935f6459885b13c62ed41778a4b149e2a1c52b8a83172631046be8abf1b2222cc42f8bb505de292c62088cd150e2a0c54683d919e220e449d8d51041633dc1268c37120e22cc5438a8319e22ed41778a4b119a2a3449d8d51041633dc3238c2f107231044638b9307b224046ad885b1202231c4cf87d3150e2ed41778a5715060f64186876313ca2c444a68b8f137e05445188677173e262c62b4d5b9ab62ed41778a4b188224044638b930fa62a1c52b8a83113a2aac0f28b6d10b624044a68b8f137e05442b68a310ba619dc55d4b6d9622260410088b516da26b46724d5b93ca356c588881712022a0c67883d90ba629144b189550d8e25ec4414955957a255458948178ada131c672490794ce241c44687c7166214444cd8abc920f2a0c46383d913ca0c344ac8907150e205c6724d91987a364442d8a8714ae30f44ac8a029b23291c4cd8d7f11660f645438a8313362af416988c70c0636446c18a6714022a0c1ec896f13362af2500cbb505de292c527846f140228cc13d8c471622263c1b98a1b18723362500c2d310be23345438a8d189e2ad436989a31872273c18b8a0115c5360e3d78d831b221f1c5418a6d0f5e241442f87d3176a0bbc1ec824d074a30dc5988859111a27944d489a100ae35c45884d8392c62a0c536885f07b2268c49086d31262360c68a4d91950e3392445ca870cee3392501c603118e2a1c501860310be231c466883b0fa62a1c5418a8d07b229b44458d91189e2ad44f886d30f8e2adc55e839b1772093456a899d15c6367465b8a2519c9280e5338901162610fc501856d098e33925dcc6d310be258c4d14d91911636444598a33150e217c4b987d312a220545da82ef1496293c2378a97147a2a345788ca101960b343698a1b17fe321413a8bb9103a24e465b4d918f8e2a0c42f83d9156e266c55e488b90b62a1c52b8a8307b22174446888b13ca205c5184ab7950629b44b7851113462adc5984817898e26a440b856c9ab7231c4c08201135622d45b6493b916620e45438a8319e22ed41778a4b1882231c5c9883b151a0f644f8893b1076356c6c88a8319e21f4c40a8af1194236745d58c929ab72664571493b996e186c23a8c33100a00340aa89f9127629bc5228d5b001a29bc2af89ff176a0bbc5258c4108ea186c5438a8319e2217c5c987d3102a2bc4650896d0212324c076824d0c8e303c5fd8bfd17fe30dc6178aa90da634cc4598155148a20145da82ef149631045438a83151a240469b8d6b13ae2f345454d3394ce34cc54c80d112fa2e4c5da82ef15e22fec5548bfd1a662a645418ca113ae2f345458aa70d1e22345c18b3113a618dc1ee89fd165525f658f84c719c9356e6ad8ae313a20c343b18aab13ca2c444be8b19157a25bc3638d4914ce24046b54d49911a14446a48bc693fb1a4c5824839916620ec6c88a87150633c442f8bb505de292c6208b93119a1f4c40a8a8d15e232845238839150633c41058cf715060f644fe892909ba34e2494ca8319e20f6461c899b157920e66a88beb10720e940288c931252234440e866d1021361e4a38d8691a327c465b861b1ab527f654183d905a634e64cd8abc9873191c61780ed194225bc48c8b6f12ee08e45534d5b93e22b8c6ad8cb6971f0e945f080ed17ea18f45c74929976a0bbc54183d913a20c343b189e5162225f4149894d125136465418cf10fa620545788ca10b0236446078a349afb23346be8999158322cc3e98a87151a35b465b881d141a28cc55a8bb505de331c5608c389afb216c5da82ef14962a1c62088c714ae35f45c98bb505de292c620861b1a7227f45238a87151a23345068a33156a23445c98bb505de292c620861b1a7227f45238a87151a23345068a33156a1f4c54183d913a20c343b189e516220a4c20d89cb00a2306c4cc8cc712c602cc5a648d19ab6331c46887d301661da41498aa10fa60a4c54183d9186e250c42c8a1911662a1c54689311b36299c3d783d7126528664f2897d116621645438a8d194218f44e583590ea6366c50c8d4114cd2a8624d874b097e2d3456b895d0d26272455048d19622234402b8ce491a3260430d81af118e262c6028b1a9afb30f43018b7f100a26245b549fd976a0bbc5258c41118e27f430d8475163635f40aa49fd950e) (ReplayFast.packedGroup 6 0x2fca678c863111e08bc5984bef95060f645f7849913362af25f7cca117de0f64541853f13362af25f8c99b15062fc46788cb1176635f45788ca107b22af44208c1d104e2fac3698d2f09f62fbc2658b269a5f2fc45418cf107b22af45d988410da630746588d2f09962c9e2258239164d34be5418d7d194224c46978bee904f2fc46588d7d104e1e4c0d88be712921f4a5f8cbf11506266c6bf4bf19766266c5f84c29801225346ae4bf187b22a0c55e8cb11afa328442080ed049a191c60e8bf1185230b46178b5f11262fbc061844b04722c9c5438d7d1126295c6588ca110aa216c5748a6715e222446588ca117de08e422580c3199225bc42f8307109e214c4268165110a361c5a98aed12f62e045bb489197d61f4c1ec8a87150635f444989e514ae224451889a910b232c44a48bed016e2f925f6c949107632c45438bb505de295c5468d7d17da2f9c1b286b9128632f457a8a81151235cc5068a3312792d7e4208c1d07b22a1c5418abd14ae216c5748a67196235f45af8a8b106232c45f1889517ba31ac3e98cb1154635f25eeccc90da630741268ae919622f745ed8d7d15e2112c11c8b270b3621345358b2f0fa6209461d8ad5036a34740254a8b92622a2c6558b5b13a21f4c53b82d312a630e451889cf11fa07944554a7793a22ed41778a77176a0bbc5258b93148e2c4417389d894ef29dc5438a8d150228345198c4f107a35cc544824d15aa222c0f28b8b047627e44958d9d13322b8a495ccb7118611d44954a7794ee2c445438a8d107a35cc544824d15aa346c65b861b035e329a5afc84107b22a1c5418abd14ae216c6588d7d15e232845f58b5f113e21144d48a310fa6209c4a482ad17c921164228a8715d2299c44f8d7d104e30745f68365150e2ba4533889f018632c44bc843f19ca227c47f8bdd17b635f4578827b089608e462a8b27137e0c542d4818314d52d7e5418d7d194224c45f784ad19552b8662a8ae093b3222c4ec8a2308ae2d7a4ecc1e517152cbe5388d7c94170efc5058b1292f323fc5b7897897db23fc63d843f16de25e65438ce4908b2a1c5748a67113e23fc52b89d1108a25944bc8c7b146210fc5b74845950e2ba4533889f11fe27443e98951108a030c3238c2f183a03b44b78cb112e625845f68b2f13ae1e3c59f89cf13b22a1c4d48ce493b331ec2c1843f1712276459389d316c521061ec8a83157a25bc658885f1afa2bc4650884115b6319c3698bef17d6224c4bb884317d12ba6658885f150635f45788ca107b2223c574847b186e30744cd8abd10822b6c3698bef12ee2f142568bb317d52ba654183d915d214444cd8abc95d335f4447885f0f8e2cc2658ccb1150e2ed41778a4b149e11bc57483a5151a20cc5838a631466263c50d483390662ba41d2885f196a1b4c4b189c4996b2a1c5da82ef1496293c2378a97147a2a344cc8c9690672ba41d28a87176a0bbc5258a4f08de2a5c51e8a5715062a344198ae9196a10ec1d2885f13aa00b4369899b108120ce42d8cf1146a266464b484195060f6455e8d7f11dd32d65438bb505de292c527846f152e28f454683691332325a658ca83074a33644cd8d7e95d32a0c574899b1afd2ba641d83a510be2a1c5da82ef1496293c2378a97147a295c5418a8d07b23364574885b19621d944b189a3124226ec4988a8b13ca32d44b18841108620cc4b98a831afa0f645738abd12ee2f246408c2112a21f4a65ac99919692e765e48c8118412b9e1c9831110622ed41778a4b149e11bc5738a331326286a573ca87151a313c66a89f1048232dc1db837d173a2b9a658c85f150635f41ec8c6718ca32c4061893113c92ba66be8ca10f2606c457448ab971a288c22b8b5e96df09ec5894cc9950e332444f8a87176a0bbc5258a4f151a2dbc45583170752307456d89951332277a664ccc914cd277e55f8cc6951f218c54748ab950e2a0c455831705a6277c5da82ef1496293c2378a8d132a26645718cc7189e2afc5198adb1afe03b45f9898f1435332644f82d31afa223c4318cc912de25ac61548ab913e2a1c68b8a6716df24c41698b6f1afa1f4c1fd882505a61c042c289531156256c4a14b6f92c62dbc4bc88aa92a722444a948ab85a62a1c52b8a310fa62a1c4988d871afa2ed41778a4b149e2a3413d8995122e2afc5c988ab12be1c045398999198d332654389db14ce33244988d87132a2a1c52b8d7d126232b4518827b0fa62ed41778a4b149e2a3448b8abf172622ac4af870114e626646634d8793be2a0c56d8d7f1871257e6be83fb104a24c45b7895f17c922ae4988239176a0bbc2c28b6f123225ec58888ff150e24c452b8727115532b64bc89530b0a2dba455c85b135610fc5894b6f96de22ac5a04cc9950e276c5338a8714ae137442d8373062e23fc5468bb505de26646638a8117262c4435c89ab0b062a1c52b84dd10b6273c5af49ab93561ae463d49db926235f454183d9111e276c4cd8abd199230ae5da82ef1496293c4ca8abf131e27ba4a9c9790272254a664cd7d111e0bac24c8b3100ce30bc5f984d8987b2bc465080b300ca2ffa4edc0c313b5341e4598d069ae722cc6b94a59916629626b1c8b31ac52a264598a88928322cc4a04af991662be242dcc3d10b5293e4598a4e97ab22cc5ea48f3916623ca518ca3110b52c064598b00990f)) (q (ReplayFast.packedGroup 6 0x2d325a3cc3d168d2d0e4b08b4296832fbc5a04b3d97862cf259bcb4b166d2cd65a58b3496672ecc5994a179696285a598cb4b16612ca65d98b28960f240c5174d53919a224a5d1c1e5174531364a38949189923fe0d78a08917b006c45e82471316315267dca0514de22f24f9c61b13e522f61df88bc90e72fbc4bd837305a62d026cccd9917e12d4631f8b5097272e4c48b4a8191e2184c5334917922e2a044398a81122e33ec4cc88b11ac2331c6058cd5141a28ca52bc8ff14ad33ee3e98a8119f6245c6a98b07178e217c3698a0d1466278c633899919a92c1e5e388b1122e2a044f78a0d14662c1c5e38a81141a28cc48b885f138a20c44cc8cd4960f298c5838991198d278e5f880cb10be25444b989e310462edc4a489ef018614b44518bad154e2efc4168bbb18d202dc5d24c698a9e228c634897b1326322a67dcbc717e21f4c5408951122e25cc6a9885f1aaa21cc6ab80c30196278c4a4882319f606c449b8bb7175a319c4548b15177e316c416887d177521ce458896d1332331a6abcbc71aad245e4ca891693c722c436989e296472dbc6724c6d93be2fc44308c45128e20744a8897116f22d3410a8c6d18b9352e5d98bf11292208c5d2895110d616945d688611666352c5b94b9d973a292c48882ef156221bc4398b229557244c52b4be1916220d441b8c8492ef2fbc4bb8be0917b287445e8b1e98e309ec11d8a27092a28726a2c9df128e3512526cbf1103a1e4c4a48a4c90cb2f1c1e08864918f231c4c08c7095e72fc45798c4099cf339c5f848ff93d22aba563cb4b158d2ce65f887c70f5e2ef24f4c92d13d1336e4588ab1152e28f466d4ae191622fc46b68cc718f232da58dc8c50c362c6a5f7c29f17e12d2e34e8bf0987b1d3c5f8496183ea2fc25cec5eb17e12cfe1aa8bf09787028c5f84bc78f562fc2543c50b17e1277e0cf8bf09767161c5f84d75918a30ca4d3c495134d36364a380b31b19318e4548c6298bb21ac430858716662dcc5d68627176e31746ba49759162105426b8a629acf253440e8d6696770b4c14f80a30e8a25ec1b98b3a938f12cc4e34893916225445f885871ab2313c435882313e232dc6988861176e189c5b94c7b9206082463d4d7d81fa2cf24f2ca5710b52a4e1778a4b1ac52bae5758a0899bf2fc43d58aaf12262b6c4f44b4f949e11ba496c90913d92a0e4968a829b272a0c4b18d929a1334245414a95952a2a0a645cc8b150534460328d1090cb25bc4328c66968b132c5a2865b169d23e65f885870fa622c46278ab513e223e4571488b8c362dea638c76318e1212e633884b134523e66ce8cb691f723ec47c8c0698172fc43d58b06948b24142af880502aa2914561888b181529e65588a7919be2a4c4f4493191fa3392452cbf10f56217c4b68765175a22946334abd928e024c03288231759232611c829f0a1600944b589b912ae2d4a646cc8d15052da633b8b129197232c4648b6897c325bc00c888298fb240c4458c7c925b24b44a687d2962f26fc02b8a6106e62c5a445c9a906ca31ea67fc3d707be285a679ca8319e62f044918cff155d28be5178ce49ac32fc43d58d6097e3266c5f8888b17c217142c287d312a20f645418abd126227944bb8d7d112625d45d989df12e2251c54384fb0fbe01ac5e38bc3167e2e744b08c3d099e2d2a543ca8717de299c1ec8a83157a24c44f28be104da277c4b8858512ee295c42d8ae1167223fc1698b3a91ff2f845438bef14ce0f645418abd126227943e989df14ae216c570894712e22ce447f8aab075635f4412897711262ed41778a4b148e012c22683bf14be0cfc54f84bf186a2a342d4488b932a245a59cca8717de299c1ec8a83157a277c5da82ef1496085418b8a5f077e291a555ca8717de299c1ec8a83157a277c5708bb505de292c5558215062e297c1df8a4695572a1c5418bef14ce0f6455e893113ca2f8413689df12e22e4c2e2897715562ed41778a4b1672291c44587d3128e35f44128951112625d45d98bb505de2bc46508ba7175230c44a18ac516e22fd460b8c7f0f6e12fc5ff88011aba12b45828b11062a0f1c0be820116c22a1445c4ae197261f4c5da82ef14962a1c52b8d7d137e0fec00482ad148e2c44518888b05ce23f44d68ae0951b2a1c5f78a6711162fc45da82ef14962a345858cb7132a296252fcbb505de292c5238a8717262c441738a5f19c92ce61698b3893bf2fc45da82ef1496293c5438a8d133226544ef4be1950e2fc45da82ef1496293c546899917c235f43e98be51afa0f645438a83157a24c44f287d317be2fbc5338a571a8e216c5da82ef149630a45c98b11148e0efc1738a5f19c930a65f88995122d2f866638995157d2f964a3882507f62f925efcbdf17c230a252fca4b1726291c52f8b1096772d044448b3a9a8f224c6a348ff9afa20942e287d117662bc46508d9d174e2d3426b8bfe9993315c378493197e224c44ca8916926324c46648bb505de292c5238a8717de299c44588ff092a282a5f7ca831afa0f644478bef0ece2b7c498899b157a14445474adf95060f644f28adf0a7e14444ed4adf93362af24edcbef0ece218c6be888f0f8e2cc25f7c99507b22a0c4cd8abd0a2235f45f887d3104a25445da82ef1496293c55f8bef10c6223c4b1898f13b627bc4f2897515be33c426c8067185e) (ReplayFast.packedGroup 6 0x300c4d9890511f623ca434c99915c5359e3e98d0f128e26d44a88c4f13e232dc47c8ae1103a36744ba8d6710d223342ad8a63175a31744498c6102b136366208c4f13e2363424a87d3189e06bc504899915c6341c5794d8d996e31144cc8ae2945b218c3e38a2c988b1f4c6ce8c4514c5302e6058d8d188233a46c68c4f13e2302c6208a4d196e186c43f83bf092a35644618d0716f533a66278d1113322b8a526c7d3104a29343908ce890ff1f4c6278af313322b8a674cce914c52e8e5d18b889b1b302c6c68999119a356462789f10fa62b8c43f8d751a9632da43fc8cd1ab201943e98949148e1da44b18b4c9b1b302c52787d3189e2ad44cc8ae311c22afc6c6898f13dd35d60d784951a0e35d2605ca4f18162afc43f88f1133223e2478ccb9156a1f4c627899915c6251c478861b092a230c0d78d0716f523c6523899b12c623c4555487f989e21fc4a28cd5119a35645288a2b1a6a279448188fd120a27b448a8d25188134d63e98495035e0bbc69a801b1a0e28745ab8567180e32fa69aca47062e22844c789ee99ab266c555494593322b8a43fc8cd1ab2313c4f887d3196e26645718d3115c2224c43f8c6d13362aaa605c99911c3313c57188e118162ad241ecc4f15c623346ac883d0fa6251442f8cd5059a34d2470cc4f15c61f4c4668d591292208c41e896d19aa217c4528b0d14ad2e0e5c188e099ff2ac44178cff14a12d16540885b168a2452450c2d3123325ac19d802512322d0445089571372295a684cd09191933fe3d783d71a7a223452b844b19fd34f64318d3d166a2d1e1608a5695db2ac43d78aa514ae29e45478d17093208e442c82c315da2e943e94d0987ae13746848b4691e30c5c5624837906e2f044788a3499f7266c5288c8d19f6323452888650cda1c843bc89c714a21f4c40e89eb14a21f4c40e8acf117a24046638a4f1222334411d8a27134d27ae5808acf198d271e5848c41117a244406881c3138e289c4d348658fa63234528881d19d2219432f87270fbe331c52b8a4f156221c443689eb16522c0445e8b4314c22c8c57c8d3b10ba28bc41089ad1222233c21f8cce90cb1f4c5288c8d10ca35145b94cfb905e14d468487c70a22285a591c8bd120208045918cfb0de12d0e4a6897b16852ca65278a4b0fa620744308d6714c22ca46a689af1222321c45788ad05a635f468984b3167a294c21f81851382362c4ff8bd3046e2e0a643caf907f6321a603c9ad119d22f633b8a2e96e7352c40e8ce9132a335c51e8999192d331e2378a97147a1f4c6a28d4b1332325a633c27b145d33a63038ce893cf32745e08c8d10c225bc58b89e718ce0c4464b49b1803628ba418c83b1062292c3e98a4f103a0efc24a88611362358c55f8a33156a0c8c4cc8cc715c2224c69889bf10ba21fc5b98c6d0c662a6406888bd053a289c603834713662d644e78ad6917b22f44cd8aab146121ae3e9881d12922eb4435895110c22dcc3138bb7115221fc42e83dd0b862ccc4df8835156228bc40c892314ae26a4636823915b620540b4849d177920564ca8815182222f240acb01157e26646634c6392922e94435886112a2291c6b1855b1ace0c4462e8bad16e621a4159862718c62eda40cc99b1919206e3e9895b103620641df8b0108de291c52582ef152e28f462881af102a333465b8d6d17c22afc558885f12da302c64288a50eca2c3452b495b8fa60efc580846f152e28f46288711035e20545708995157e256c40e8823199a214665b8c0b1909256e3e98c510e2220545d2895b128e25246668851192d2c5e6468cdf003224b25a2c1670ce6295a5a5cc9d17c231e465b4bc3990a32da4efcabf15ee358c57c8b011436015c19d887314c1231e4638a60922f335c66c89349aa708ec5138999182a354c47c4af395e6245a6c6c9df1b19317662e8bf09acf359c5f84b3b96762fc26becbc31af928b65a58a2c987b30f45a2496192c22c5a55ecabd17e12f1e5e3884a91df2f1c4774d119a222fc267fcb4b19fd23264648bf0951f2d2c5474a79969629e266ccbc719b133765e18cdc94c722c45314adb978e2b6a51acbc71469341e4588d0699272f1c64948b3916222cc5b34d1797de345a675c8b119d5364e5e38d929a172f0c6854aa596962a92428cbc717662142434cbb310d121ee43d8bf0998f22c46634d6d916235b26aacbc71aa925164ef89449a6322c469849e7978e279a68dcbb31a3536765d98d9c90932ecc4244d4d97663532410cbb310412506458894098f331e45f84c45988a2fc2642c8b119092de65bc8bf09a47348c5f84d35978e34d269dcb3f1a75343e6878bf09a7b2d2c69e4d259a4a2fc268ccd1917e133a65d98ce8974b2e945f84bad975a2fc2490cbc712412c365e38b0c9883310448b4b099612245a55ac8b115692f564588bd491e722c44794bbd977a2fc25e5cbcb17e1327e5a58c9f122d26e654389b895332a645c94a47948e245a627c8b1189d31464588c50998322c46604c979162325a659cb4b19652b164ef8ac4990f2cfc6434bb7976e2fc265fc917197e2fc2567cbb3159d220e5f7888295db2fbc576491f978e247a48eca87123924de5e3893698cf2f1c6334c65978e31925b9cbb316e52dc64ef8b7093472f1c4d149e1950e278248ccbef12312d4e5f78b5295af277c56b4b4d93be))) (q (q (ReplayFast.packedGroup 6 0xcec4b28b409ac32be42378abf152e286c51e833b1ac233641668025162e278448e8bc112ae211c41a8b4113320c5c64b49779aaa25dc1ba89351246324c51e8999193931f65178cff04f631f45178cff04f623f46798ac3087e21bc4348cff19e607944ca899b191a25ac51789c3141a277c4df8999136e28bc3e988f515c22e2c11d8a271336269c6468adb0032295c558887110da2d2c51e8a9708de293c57c896116012b8613d8b8b0476289c60a89990fa623f421f898b18aa26fc5708963133632344ca89a71446263c4a88917147a354c62887d310ae21645d2894d128e25245718c4f1466325c4928bc7157e358c4638af89aa7354c51989df12e6217c4778bc701962edc40e88231785354e3e988fd04f6354c5c6486f931631524b5c86912de25ac57b8a1a99ff21a44ca8a0d105e33fc417886f118a2bb4527846f1336323456d8a571b262ac267fcaf908de2afc67f8869017e33644c78a1a99ff266c6464aed95da292c417886f118a33fc3e388630f5e28bc4b78adb017e268c52b8a1713760204558862110e221b448889611106298452989ad082624140db82dd16ba115c2c182f5116a27d449388bf1196234c0e188a694a7294c07e808f16712bb64cd8c8c910725ec1b9888290df20bc4378aed13363232437c99519ae28f44378869145e26546b1887110da1f4c41787af19fe266c6468b4314c226b42098961112e226452b8b9114962bdc4828985128e0c5c4b88cdd16e224444d981c3180a260466d8c0301b232dc1398d7d167a294c4e081b7184530162098c0516fe32dc1398d7d14a60b746c78a5d170d21be4cc8c9c96870dcc5a14cff905e294467f886f10da266c68448c590be1ebc3e38c9496ff23145bf49218ce6248264ac167111a2cc2443c0c314ad2e8e11d8ba2969f2d3c6284b0d92da1d945864b4f969e28f2434ca3310d12d3e5a78a9690d326544344b4787be2d1a5a9c88716a521a64348a4b05de325455888e113362aaa470c86914960bbc5178c9510d2292c1778ab11332238465c8ac516022afc6278ae313e21f4c6888d9d192a2ac45bc89150a222a9452b8499119227ba6ceccb71b3a25d44358a629a2332544348a4b05de2ac44cc88e119722b145808abf1a2229443e98c4f15c6251c5708ba512b620944118b091a5a35624f7c98f13dd2de60d788fd18ce2baa562c86914960bbc6888a51192a2ac44cc88e10fa6313c571894713e2343c4cd8aab062e25c45768a2f158a2de448a88a1156a32dc1be8819157e2be4522891a9033263c4f74b798fa6251c4ba886116f1344664a886914960bbc558899911c2313c5718cb91a222afc580876912c62062688cd11189e27c44348a4b05de275467d8cb713322b8c65c8c95156228845848d0b001a281460a899b131e275c55589ef00d62462685c8c5035e2dea40cc7d3128e2d34562806514c528864348a4b05de313c4f889d519f632dc0d7899915c632543b48cff18ce30545138a050476003451089110706342c40c4d11992a21a452582ef1562313c4cc8ae31a22298c0598d2b13362aaa5bdc61b16f5308e5ae8457074e308c6128b0f16ea23643078b82997321a452582ef197228ba695cd2b00d6295c3938c3c997332e44348a4b05de25fc64a8ab1119a266c55548cd9076298c4668c9514960bbc5588c4f13e22b2c41d8a63192a292c1778ab10f8e2a9452b892314f21dd411c84991a2e26a45e589d31a4e2fc24e9c9cf13a60e342cd8a5314a22444316820915a6070c5ae8457184a2c3c4608b849597245447e8acb113a33cc0f28b1d04761bc452089f914de30cc65b88f919f6041c487863f1af52b2e5588a5712461dd42258239159626a447e8c7b087e2da2565ca5109961c9c5e54c33918630ca4bfc869149626c41774cb9992a21a452582ef1562313c4f88cb912fe2b2c5be8cb714b633ec4cc88b896fb11d41be8b7c92ff198c65c8d5910ee32544348a4b05de2ac462789f10fa625fc5cc8ae311da2aac698886914960bbc4d88c45182934c665b8d3118da31e245ccc4f15c61f4c6ac887713e232dc6988c79137e31b45558541073622e2476c5650a6e115c476854107362b244c98b61072610dc4ee497f8fa635644a48823192a21a452582ef189e27c45288cfb196e25fc4fc899915c6019455e8bad1246274458389a918e531164348d5914960bbc62789f10fa631141df8a05001a2822622ccb713322b8c698886b18f1302e67d8cb690d3313c4f888691882302c52383bf13322b8c6228cb71412216e1df84951a0d302e62787d31a1e2664571486990d21f4c6278c0b10b6266457189471b1a313c4cc8ae31aea20c446688f89b1b291c3b48d8d0fa61da44a3883b14c6258c5624d8d9ab201944b18b4c9817313c60587d31b1a291c6c88d591292208c65c88691306293c4da8d0f107a2e9455f89bf0ab6359c60189051461302e4cc8ae29b2323344cc8d9111f136366ba8d8d119a266447c4d8d989e20c44cc8ae29063356462789f11aea32dc64a886915620bbc3e9887b106121a662788691b1a302c4c18a4f0fa626d44a38b1b136a363462789f10fa635d447088f9196e23344ba8c791ab221ac17788309637291c68788e1157e359c0d78b1b0c3634b42af800d02aa32e46ac8963133628144118aab182a2e9418b89bf16e2) (ReplayFast.packedGroup 6 0x645058aaf14ae299c4f28a311af223f460a8ba31316237a672cc9f15b6310452380bf00322abc53389b719c9291e527846f19b2263c50d49e993d2291c40e87d313322d3c687481d8fa627a44cc8b4f148e26f464f881d196e283c5eb8765128d27a664f8adb13d2282e05f8019155e295c5338a0b146127a6527846f19b2263c50d4aaf93d22aba5eacbd51009251e4a38970941709ec47e849514152d364ca8d6292e325c418b8b4c924324846454c9f90ea327c4eb8c4d182a281400681af1411313664f899b0fa631345558a311226275c3e98a71120a314448289a7098e159c4c58c5498a3291c62888770e2231c45b74c4d988226645a789951ac631344128cb690ef2d3c4ca8d63189a207465b4c518f5e299a64fcc9f13363142645c1671915327e4cd8913193e21dc6724c9f932a358c42f81af1226327c5558a31132a358c42f8913136e299c3e38c951916258c4904c9f993e06bc24a8d0711fd327e5238c9f14ce35e44988aea98a326644898c5110ee3392628ca4f08de2a5c51e8c510fa626546b18c4d196e339c42f8495149e11bc54b8a3d18a21f4c4ca8a71143a2072673c8251881343e6878ce71249313642f8a4f08de2a5c51e8c51189a2f5c6608b0d104622946454a1d955628c448983bf098e006c50e8567144e29d41a3823b152a2c7c69f8a9914ce148c64a4825904a3664492896d08f2348a40ec87b103a318c4924b4f94962d3a631ca4b18c621a2506ca4b15e5358e5258d6310d131065258c40949f292c5274c9f9496327a54cca0d1531291e5258a469437286c4344b1f877e034458f4a4b949628361778869132a283456389b116022afc4b7882f08de266c66f8d93178125be434896f18ce322411d8a27158e26c4580846f152e28f44ca8a0d157e1f4c24a89991336287440d887b13cd26c64d889a71362159c513823b12ba20bc55888691b02289c1a385671aaa26544b78b511b02289c11d895d105e355444b899517222f8448b8a3c912f32dc4cd889712dd2d465278d630fa611bc54b8a3d17c22d4464e4ab1956222344cd8c8d0a222a3c5528a5699bf32342888cde993b32dc43d8c9c922f289c11d895d105e26544cd8c8d017e263c48b4d81940a00344b785171b0135564ca8d5519ae28f46ba8ab1158e28d45808a4f196629444b789a7077e159c5138347047625744178863111a2d1c274891101a22c7c2638a2e911b25bc446892314ea28ba5a3cb471a7a220459b4d5594a2355441b8a3d131e24d241bca51106e2b1c51a8b0112de302c513823b150225744178d75156224dc6428cfb123d302e5638a35160232cc4d34d75958e28d4580896f1aea302a4aecd3f12dd2a0669f8a80946b28d44cd8c8c926f217c49b81b112ba319468c8886946b21a42378a97147a29444ca8a0d157e0dd451a4cb390d229444ca8a0d158e275c63389b1196620bc5808c8d08de2afc6498cdf152e2f0451e89991939302e5f08c0a99671f8c517496f932a21a44b7882f141a32cc4478af908de2afc4cd8c8d0a22337c6c98bc0996721a45068cb315f22afc4d1899b1919268e4b7882f0a22268a659c869196625bc4178a0d158e266c6468511017e2c245168abf1562047c5808b91103632dc42d8a08996725bc4178cb313363232584c96f105e14445478a5712de2a94417496f958e25bc58488bd162608ec51389a6962725bc5178ac7161222f447e8b1292df26544348a2f141a2b1c4b78abf160222f449689a699270dd4649492d91fa289c11d8b6e92df25bc517892d135a2b1c5ce8a2f04f620bc4478bd0973b2e7441788fd14c20dd45288899092a2e8c50e895b103626fc4108c55122210fc6674a6191fa12544348cd9158e263c50d846f14162c024b7c99b19192e764478bd0925b24b45178ac7173a275c3f1801b04f63234523882f017e25bc530888f166225ec5a94b9d973a20bc4478bd1133632325e8c0bf19652e763e98a2f158e23f424a889914c200244ad8a1d144e08ec5b7489991fa2b1c52389a7144e08ec5b7492d90d228bc431882f125a09ec5068ac710be2afc4d38b00925b23f4513823b16dd337e66f89a3111a24b244bc8971132295c5ce80d113620efc24a8a1d0ace289c5e889f5068e250451489cf1506298248fcd75196d28d64348a0d08de2afc51a8c931aaa247c64b899114352b1e5178ac7152e11bc527896b1336323443383290b7605cc528882f1222319c47e8b6f087e06145e789ff132a335c4b78b3b14c233244d588c119e612cc37581c31605219e4ca899b191a0b4c4338c67158e2a5c2378a4f12d6335c4b78b3b14c22cd466481250032295c5588c870fa5219e563896b132a20bc4338cd6966b263c48b4cc991fa26b402b8cc919112e8e2b38a27140a26ac5d14867911e219c05f8b34958f28f43e9896b1a1e28bc6288ac713322f5c5bc8cb719ce325c4308848958f25ac563882e9347218c4b780bf1346048c598496b931e21a44ca899b191a25ac1698a0d1ac221a44cd8c8d18fa294426e899512d60b4c5178cff04f623f44e18a0d171231f4528899b191a24244d48d5506ea337c49a8c93178228f44cc8c9c935321a451789a9132a266c646896b19fe09ec47e89c3141a358c57b89df1436315c19d8c7510e613445304b8999e607945c4843f12ee2bdc4ef8a1b18aa)) (q (ReplayFast.packedGroup 3 0x258e6b1896313362abc5e34d0794e221d441d87d3149e11bc54b8a3d035e12544618d071ac6217c36989e51ac621d44de885f035e230c4458805001a26244b1899b16d628145e38209182a24846bc886914ce27b4489882f00322a4a4f2c9e512c6355a683cc97141a341c52587d315e611d45bd49219ac602fc4904aaf955e244a675c99919d52d165a28d6299d71f4c527846f19d62a5c51e4ceb9076358c527846f19d621445eb8c971a3632da428cd63107621ec42849bd937a358e4ca8d62907720ec43ac87513d22d32557c019024a2aba4f9c1af13e626dc5ea8a1e93d327a46728c9f15b629c452380bf06ea) (q (ReplayFast.packedGroup 1 0x6bc527846f0c3629c46208d2d13e62d1466c898f143529c653888751076341c3e98a4f08de2a5c51e81af1186325c6b1885f12c5325e64b88b31419) (ReplayFast.packedGroup 0 0x33ac4cc88751ac6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10004040000010000060182010000008000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10004040000010000060182010000008000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b92 : plus l z d 92 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 92 = true ↔ _s 27 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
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
  exact peel_all [8,34,47,58,66,103,106,114,135,160,169,175,176,185,186,208,234,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b67,b80,b84,b87,b88,b92,b93,b104,b117,b121,b128]) rfl
